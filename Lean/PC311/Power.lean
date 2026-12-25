import PC311.Noise

/-! Exact power balance for the very same rational lottery as in the main theorem. -/
noncomputable section
open PC311.Walsh PC311.Bell PC311.Kernel PC311.Lottery PC311.Noise
namespace PC311.Power
open Classical
variable {G X Y A B : Type} [Group G] [CommGroup A] [CommGroup B] [Fintype A] [Fintype B]

def labels (s : Finset (CardList G)) := s.biUnion fun d => Finset.univ.image d.g

def row {s : Finset (CardList G)} (d : s) (j : Fin d.val.n) : labels s :=
  ⟨d.val.g j,Finset.mem_biUnion.mpr
    ⟨d.val,d.property,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩

def main (s : Finset (CardList G)) (q : s → ℚ) {n : ℕ} (v : labels s → Fin n → ℝ) :=
  ∑ d : s, (q d : ℝ) * ∑ k, (∑ i, (d.val.c i : ℝ) * v (row d i) k)^2

theorem main_eq (s : Finset (CardList G)) (q : s → ℚ)
    {n : ℕ} (v : labels s → Fin n → ℝ) (z : G → ℝ)
    (hz : ∀ i j : labels s, z (i.val⁻¹*j.val) = cross (v i) (v j)) :
    biasNumerator s q z = main s q v := by
  rw [numerator_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h (i j) : z ((d.val.g i)⁻¹ * d.val.g j) = cross (v (row d i)) (v (row d j)) :=
    hz (row d i) (row d j)
  simp only [payoff,quadratic,h]
  rw [power (fun j => (d.val.c j : ℝ)) (fun j => v (row d j))]

omit [Group G] in
theorem main_nonnegative (s : Finset (CardList G)) (q : s → ℚ)
    {n : ℕ} (v : labels s → Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) : 0 ≤ main s q v :=
  Finset.sum_nonneg fun d _ => mul_nonneg (Rat.cast_nonneg.mpr (hq d))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def short (g : GroupAB X Y A B) :=
  ∃ t : X × Y × A × B, (letter t.1 t.2.2.1,letter t.2.1 t.2.2.2) = g

def residual (s : Finset (CardList (GroupAB X Y A B))) (q : s → ℚ)
    (z : GroupAB X Y A B → ℝ) :=
  ∑ g ∈ support s, if short g then 0 else |coefficient s q g| - coefficient s q g * z g

omit [Fintype A] [Fintype B] in
theorem residual_nonnegative (s : Finset (CardList (GroupAB X Y A B))) (q : s → ℚ)
    (z : GroupAB X Y A B → ℝ) (h : ∀ g, |z g| ≤ 1) : 0 ≤ residual s q z := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_rfl
  · apply sub_nonneg.mpr
    rw [← Deck.mul_majority]
    exact Deck.majority_optimal _ _ (h _)

/-- The two-wave difference at a long residual word, with either sign on a tie. -/
theorem loss_square {n : ℕ} (a b : Fin n → ℝ) (ha : cross a a = 1) (hb : cross b b = 1)
    (c : ℝ) :
    |c| - c * cross a b = |c| / 2 * ∑ i, (a i - Deck.majority c * b i)^2 := by
  have eq : (∑ i, (a i - Deck.majority c * b i)^2) =
      cross a a + cross b b - 2 * Deck.majority c * cross a b := by
    simp only [cross,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Deck.majority
    split <;> ring
  rw [eq,ha,hb]
  unfold Deck.majority
  split
  · rename_i h
    rw [abs_of_nonneg h]; ring
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]; ring

variable (C : Code A) (D : Code B) (p : Bell.Table X Y A B)
variable (s : Finset (CardList (GroupAB X Y A B))) (q : s → ℚ)

theorem balance (z : GroupAB X Y A B → ℝ) (hz : fits C D p z)
    {n : ℕ} (v : labels s → Fin n → ℝ)
    (hv : ∀ i j : labels s, z (i.val⁻¹*j.val) = cross (v i) (v j)) :
    2 * win C D p s q - 1 = (main s q v + residual s q z) / mass s q := by
  have hh : biasNumerator s q (Lottery.choice C D p s q) = main s q v + residual s q z := by
    rw [← main_eq s q v z hv,grouped,grouped,residual,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold Lottery.choice fill short
    split
    · rename_i h
      have he := hz h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
      rw [h.choose_spec] at he
      simp [he]
    · rw [Deck.mul_majority]
      ring
  unfold win
  rw [hh]
  ring

/-- Direct certificate for each lottery with a scalar calibration. -/
theorem calibration_half [Nonempty X] [Nonempty Y] (hp : Behaviour p)
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < mass s q)
    {n : ℕ} {v : labels s → Fin n → ℝ} (hv : Calibrated C D p (labels s) n v) :
    1/2 ≤ win C D p s q := by
  obtain ⟨z,hz,he⟩ := extend_finite C D p hp hv
  have h := balance C D p s q z hz.2.2 v he
  have h0 := div_nonneg (add_nonneg (main_nonnegative s q v hq)
    (residual_nonnegative s q z (fun g => abs_le.mpr (hz.1 g)))) hm.le
  linarith

end PC311.Power