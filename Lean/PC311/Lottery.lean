import PC311.Bell
import PC311.Deck

/-! Observable half tests. Unnormalized signed rational cards are converted to
a probability by division by their total absolute pair mass. -/
noncomputable section
open scoped BigOperators
open PC311.Kernel PC311.Bell PC311.Walsh

namespace PC311.Lottery
variable {X Y A B G : Type} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B] [Group G]

structure Behaviour (p : Bell.Table X Y A B) : Prop where
  nonneg : ∀ x y a b, 0 ≤ p x y a b
  total : ∀ x y, ∑ a, ∑ b, p x y a b = 1
  alice : ∀ x y y' a, ∑ b, p x y a b = ∑ b, p x y' a b
  bob : ∀ x x' y b, ∑ a, p x y a b = ∑ a, p x' y a b

variable (C : Code A) (D : Code B) (p : Bell.Table X Y A B)

omit [Fintype A] in
theorem letter_unique {x x' : X} {u v : A} (h : letter x u = letter x' v) :
    u = v ∧ (x = x' ∨ u = 1) := by
  classical
  let F (f : X → A →* A) := Monoid.CoprodI.lift (M := fun _ : X => A) f
  have app (f : X → A →* A) : f x u = f x' v := by
    simpa only [F,letter,Monoid.CoprodI.lift_of] using congrArg (F f) h
  refine ⟨app (fun _ => MonoidHom.id A),?_⟩
  by_cases hx : x = x'
  · exact Or.inl hx
  exact Or.inr (by simpa [Ne.symm hx] using app (fun i => if i = x then MonoidHom.id A else 1))

theorem mask_unit (hp : Behaviour p) (x : X) (y : Y) :
    mask C D (p x y) 1 1 = 1 := by
  simpa only [mask,transform,C.one,D.one,one_mul] using hp.total x y

theorem mask_bound (hp : Behaviour p) (x : X) (y : Y) (u : A) (v : B) :
    |mask C D (p x y) u v| ≤ 1 := by
  have ab {I : Type} [CommGroup I] (T : Code I) (a i : I) : |T.χ a i| = 1 := by
    have ht := T.sq a i
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [sq_abs,pow_two,ht,one_pow])
  simp only [mask,transform,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← hp.total x y]
  refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun b _ => by
    simp only [abs_mul,ab,one_mul,abs_of_nonneg (hp.nonneg x y a b),le_refl]

theorem consistent (hp : Behaviour p) {x x' : X} {y y' : Y} {u u' : A} {v v' : B}
    (h : (letter x u,letter y v) = (letter x' u',letter y' v')) :
    mask C D (p x y) u v = mask C D (p x' y') u' v' := by
  obtain ⟨rfl,hx⟩ := letter_unique (congrArg Prod.fst h)
  obtain ⟨rfl,hy⟩ := letter_unique (congrArg Prod.snd h)
  trans mask C D (p x' y) u v
  · rcases hx with rfl|rfl
    · rfl
    · simp only [mask,transform,C.one,one_mul]
      rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset A))]
      simp_rw [← Finset.mul_sum,hp.bob x x' y]
  · rcases hy with rfl|rfl
    · rfl
    · simp only [mask,transform,D.one,one_mul,hp.alice x' y y']

/-- Every long word may be chosen independently, including at a tie. -/
def fill (r : GroupAB X Y A B → ℝ) (w : GroupAB X Y A B) : ℝ := by
  classical
  exact if h : ∃ t : X × Y × A × B, (letter t.1 t.2.2.1,letter t.2.1 t.2.2.2) = w then
    mask C D (p h.choose.1 h.choose.2.1) h.choose.2.2.1 h.choose.2.2.2
  else r w

theorem fill_short (hp : Behaviour p) (r : GroupAB X Y A B → ℝ) :
    fits C D p (fill C D p r) := by
  intro x y u v
  unfold fill
  split
  · rename_i h
    exact consistent C D p hp h.choose_spec
  · rename_i h
    exact (h ⟨(x,y,u,v),rfl⟩).elim

variable [Nonempty X] [Nonempty Y]

theorem fill_allowed (hp : Behaviour p) (r : GroupAB X Y A B → ℝ) (hr : ∀ w, |r w| ≤ 1) :
    fill C D p r ∈ Bell.allowed C D p := by
  refine ⟨?_,?_,fill_short C D p hp r⟩
  · intro w
    apply abs_le.mp
    unfold fill
    split
    · exact mask_bound C D p hp _ _ _ _
    · exact hr _
  · let x := Classical.arbitrary X
    let y := Classical.arbitrary Y
    simpa only [map_one,mask_unit C D p hp] using fill_short C D p hp r x y 1 1

section
open Classical
variable (s : Finset (CardList G)) (q : s → ℚ)

abbrev Pair (s : Finset (CardList G)) :=
  (d : s) × Fin d.val.n × Fin d.val.n

def rel (i : Pair s) := (i.1.val.g i.2.1)⁻¹ * i.1.val.g i.2.2

def signed (i : Pair s) : ℝ :=
  (q i.1 : ℝ) * ((i.1.val.c i.2.1 : ℝ) * (i.1.val.c i.2.2 : ℝ))

def mass : ℝ := ∑ i : Pair s, |signed s q i|

def support : Finset G := Finset.univ.image (rel s)

def coefficient (w : G) : ℝ :=
  ∑ i : Pair s, if rel s i = w then signed s q i else 0

def biasNumerator (z : G → ℝ) := ∑ i : Pair s, signed s q i * z (rel s i)

theorem numerator_eq (z : G → ℝ) :
    biasNumerator s q z = ∑ d : s, (q d : ℝ) * payoff d.val z := by
  simp only [biasNumerator,Pair,Fintype.sum_sigma,Fintype.sum_prod_type,signed,rel,
    payoff,quadratic,Finset.mul_sum,mul_assoc]

theorem grouped (z : G → ℝ) :
    biasNumerator s q z = ∑ w ∈ support s, coefficient s q w * z w := by
  simp only [biasNumerator,coefficient,Finset.sum_mul]
  rw [Finset.sum_comm (s := support s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : rel s i ∈ support s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  simp [ite_mul,hm]

theorem range_bound (z : G → ℝ) (hz : ∀ w, |z w| ≤ 1) :
    |biasNumerator s q z| ≤ mass s q := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz _)
end

variable (s : Finset (CardList (GroupAB X Y A B))) (q : s → ℚ)

def choice := fill C D p (fun w => Deck.majority (coefficient s q w))

theorem choice_allowed (hp : Behaviour p) :
    choice C D p s q ∈ Bell.allowed C D p := by
  apply fill_allowed C D p hp
  intro w
  unfold Deck.majority
  split <;> simp

omit [Nonempty X] [Nonempty Y] in
theorem optimal (z : GroupAB X Y A B → ℝ) (hz : z ∈ Bell.allowed C D p) :
    biasNumerator s q z ≤ biasNumerator s q (choice C D p s q) := by
  rw [grouped,grouped]
  refine Finset.sum_le_sum fun w _ => ?_
  unfold choice fill
  split
  · rename_i h
    have he := hz.2.2 h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [h.choose_spec] at he
    rw [he]
  · exact Deck.majority_optimal _ _ (abs_le.mpr (hz.1 w))

def win := (1 + biasNumerator s q (choice C D p s q) / mass s q) / 2

/-- Zero total mass is omitted, as it gives no distribution. -/
def allHalf := ∀ (t : Finset (CardList (GroupAB X Y A B))) (r : t → ℚ),
    (∀ d, 0 ≤ r d) → 0 < mass t r → 1/2 ≤ win C D p t r

theorem half_iff_tests (hp : Behaviour p) :
    allHalf C D p ↔ Kernel.passes (Bell.allowed C D p) := by
  constructor
  · intro h t r hr
    have hz := choice_allowed C D p t r hp
    refine ⟨_,hz,?_⟩
    rw [← numerator_eq]
    by_cases hm : 0 < mass t r
    · have h' := h t r hr hm
      unfold win at h'
      have hf : 0 ≤ biasNumerator t r (choice C D p t r) / mass t r := by linarith only [h']
      simpa only [zero_mul] using (le_div_iff₀ hm).mp hf
    · have hb := range_bound t r _ (fun i => abs_le.mpr (hz.1 i))
      exact (neg_nonneg.mpr (le_of_not_gt hm)).trans (abs_le.mp hb).1
  · intro h t r hr hm
    obtain ⟨z,hz,hs⟩ := h t r hr
    rw [← numerator_eq] at hs
    have h' := div_nonneg (hs.trans (optimal C D p t r z hz)) hm.le
    unfold win
    linarith

/-- Full finite signed-card rule with a hidden deck label and conditional majority. -/
theorem half_iff_commuting (hp : Behaviour p) :
    allHalf C D p ↔ Nonempty (Realization p) :=
  (half_iff_tests C D p hp).trans (tests_iff_commuting C D p)

end PC311.Lottery