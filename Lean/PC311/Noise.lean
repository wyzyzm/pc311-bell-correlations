import PC311.Lottery

/-! A finite classical noise experiment. Its definition uses scalar records only.
Each column is played once with each polarity. Dot products below are integrated
cross energies, or covariances after multiplication by the common RMS scale. -/
noncomputable section
open PC311.Walsh PC311.Bell PC311.Kernel PC311.Lottery
open scoped InnerProductSpace
namespace PC311.Noise

variable {G X Y A B : Type} [Group G] [CommGroup A] [CommGroup B] [Fintype A] [Fintype B]

def cross {n : ℕ} (v w : Fin n → ℝ) := ∑ i, v i * w i

def voltage {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (b : Bool) :=
  if b then Real.sqrt n * v i else -(Real.sqrt n * v i)

theorem centered {n : ℕ} (v : Fin n → ℝ) :
    ∑ i, ∑ b : Bool, voltage v i b = 0 := by simp [voltage,Fintype.sum_bool]

theorem covariance {n : ℕ} (hn : 0 < n) (v w : Fin n → ℝ) :
    (∑ i, ∑ b : Bool, voltage v i b * voltage w i b) / (2 * n) = cross v w := by
  have h : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_eq_iff (by positivity : (2:ℝ) * n ≠ 0),cross,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,voltage,if_true,Bool.false_eq_true,if_false,neg_mul_neg]
  calc
    _ = (v i * w i) * (2 * Real.sqrt n ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt h.le]

/-- This condition is entirely finite for any fixed set of labels. Only the
relative word, not the absolute setting history, may affect covariance. -/
structure Calibrated (C : Code A) (D : Code B) (p : Bell.Table X Y A B)
    (S : Finset (GroupAB X Y A B)) (n : ℕ) (v : S → Fin n → ℝ) : Prop where
  energy : ∀ g, cross (v g) (v g) = 1
  stationary : ∀ g h k l : S, g.val⁻¹*h.val = k.val⁻¹*l.val →
    cross (v g) (v h) = cross (v k) (v l)
  readout : ∀ (g h : S) (x : X) (y : Y) (u : A) (w : B),
    g.val⁻¹*h.val = (letter x u,letter y w) →
    cross (v g) (v h) = mask C D (p x y) u w

def principle (C : Code A) (D : Code B) (p : Bell.Table X Y A B) :=
  ∀ S : Finset (GroupAB X Y A B), ∃ n : ℕ, 0 < n ∧ n ≤ S.card + 1 ∧
    ∃ v : S → Fin n → ℝ, Calibrated C D p S n v

theorem finite_coordinates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type} [Fintype I] (v : I → E) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card I + 1 ∧
      ∃ t : I → Fin n → ℝ, ∀ i j, cross (t i) (t j) = ⟪v i,v j⟫_ℝ := by
  classical
  let W := Submodule.span ℝ (Set.range v)
  let w (i : I) : W := ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
  letI : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  let b := stdOrthonormalBasis ℝ W
  let t (i : I) (j : Fin (Module.finrank ℝ W)) := ⟪w i,b j⟫_ℝ
  have hd : Module.finrank ℝ W ≤ Fintype.card I :=
    finrank_range_le_card v
  refine ⟨Module.finrank ℝ W + 1, Nat.succ_pos _,Nat.succ_le_succ hd,
    fun i => Fin.cons 0 (t i),?_⟩
  intro i j
  rw [cross,Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ,zero_mul,zero_add]
  refine Eq.trans ?_ (b.sum_inner_mul_inner (w i) (w j))
  exact Finset.sum_congr rfl fun k _ => congrArg (fun a => t i k * a)
    (real_inner_comm (b k) (w j))

variable (C : Code A) (D : Code B) (p : Bell.Table X Y A B)

theorem of_tests (ht : passes (allowed C D p)) : principle C D p := by
  obtain ⟨m,hm⟩ := getModel C D p ht
  intro S
  obtain ⟨n,hn,hcard,v,hv⟩ := finite_coordinates (fun g : S => m.U g.val m.ψ)
  refine ⟨n,hn,by simpa using hcard,v,?_,?_,?_⟩
  · intro g
    rw [hv,real_inner_self_eq_norm_sq,(m.U g.val).norm_map,m.unit,one_pow]
  · intro g h k l he
    rw [hv,hv,m.gram,m.gram,he]
  · intro g h x y u w he
    rw [hv,m.gram,he,hm x y u w]

theorem cross_bound {n : ℕ} (a b : Fin n → ℝ)
    (ha : cross a a = 1) (hb : cross b b = 1) : |cross a b| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b).trans ?_
  simp only [cross] at ha hb
  simp only [pow_two, ha,hb, le_refl]

variable [Nonempty X] [Nonempty Y]

theorem extend_finite (hp : Behaviour p) {S : Finset (GroupAB X Y A B)}
    {n : ℕ} {v : S → Fin n → ℝ} (hv : Calibrated C D p S n v) :
    ∃ z ∈ allowed C D p, ∀ g h : S, z (g.val⁻¹*h.val) = cross (v g) (v h) := by
  classical
  let r (w : GroupAB X Y A B) := if h : ∃ i : S × S, i.1.val⁻¹*i.2.val = w then
    cross (v h.choose.1) (v h.choose.2) else 0
  have hr : ∀ w, |r w| ≤ 1 := by
    intro w
    unfold r
    split
    · exact cross_bound _ _ (hv.energy _) (hv.energy _)
    · simp
  refine ⟨_,fill_allowed C D p hp r hr,?_⟩
  intro g h
  unfold fill
  split
  · rename_i e
    exact (hv.readout g h _ _ _ _ e.choose_spec.symm).symm
  · unfold r
    split
    · rename_i e
      exact hv.stationary _ _ g h e.choose_spec
    · rename_i e
      exact (e ⟨(g,h),rfl⟩).elim

/-- The quadratic form is integrated power in a passive linear combination. -/
theorem power {m n : ℕ} (a : Fin m → ℝ) (v : Fin m → Fin n → ℝ) :
    (∑ i, ∑ j, a i * a j * cross (v i) (v j)) = ∑ k, (∑ i, a i * v i k)^2 := by
  simp only [cross,Finset.mul_sum,pow_two,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem to_tests (hp : Behaviour p) (h : principle C D p) : passes (allowed C D p) := by
  classical
  intro s q hq
  let S := s.biUnion fun d => Finset.univ.image d.g
  obtain ⟨n,_,_,v,hv⟩ := h S
  obtain ⟨z,hz,hv'⟩ := extend_finite C D p hp hv
  refine ⟨z,hz,Finset.sum_nonneg fun d _ => mul_nonneg (Rat.cast_nonneg.mpr (hq d)) ?_⟩
  let i (j : Fin d.val.n) : S := ⟨d.val.g j, Finset.mem_biUnion.mpr
    ⟨d.val,d.property,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩
  have he (j k) : z ((d.val.g j)⁻¹ * d.val.g k) = cross (v (i j)) (v (i k)) := hv' (i j) (i k)
  simp only [payoff,quadratic,he]
  rw [power (fun j => (d.val.c j : ℝ)) (fun j => v (i j))]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Three-way equivalence using only finite scalar noise tables on the physical side. -/
theorem physical_iff_half (hp : Behaviour p) :
    principle C D p ↔ allHalf C D p := by
  rw [half_iff_tests C D p hp]
  exact ⟨to_tests C D p hp, of_tests C D p⟩

theorem physical_iff_commuting (hp : Behaviour p) :
    principle C D p ↔ Nonempty (Realization p) :=
  (physical_iff_half C D p hp).trans (half_iff_commuting C D p hp)

end PC311.Noise