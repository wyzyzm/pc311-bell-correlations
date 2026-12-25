import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PC-311, §6.1, steps 1 and 2

The letters of a word are written in operator order (the rightmost acts first).
Every letter has its own finite number of periods. The audit uses the unsigned
projections, including when the same setting occurs several times.

We factor both errors through the part of the signed B refinement that fails
to return to the original A period. This permits one Cauchy–Schwarz estimate
for both bounds, without assuming any commutation between settings.
-/

noncomputable section

open scoped InnerProductSpace
open Finset

namespace PC311.Swaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthogonal resolution of the identity. Empty periods are allowed. -/
structure Setting (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  n : ℕ
  P : Fin n → E →ₗ[ℝ] E
  total : ∀ x, ∑ i, P i x = x
  orth : ∀ i j, i ≠ j → ∀ x y, ⟪P i x, P j y⟫_ℝ = 0

namespace Setting

variable (A : Setting E)

theorem inner_left (i : Fin A.n) (x y : E) :
    ⟪A.P i x, y⟫_ℝ = ⟪A.P i x, A.P i y⟫_ℝ := by
  calc
    _ = ⟪A.P i x, ∑ j, A.P j y⟫_ℝ := by rw [A.total]
    _ = _ := by
      rw [inner_sum, Finset.sum_eq_single i]
      · intro j _ hji
        exact A.orth i j (Ne.symm hji) x y
      · simp

theorem inner_right (i : Fin A.n) (x y : E) :
    ⟪x, A.P i y⟫_ℝ = ⟪A.P i x, A.P i y⟫_ℝ := by
  rw [real_inner_comm, A.inner_left, real_inner_comm]

theorem project (i j : Fin A.n) (x : E) :
    A.P i (A.P j x) = if i = j then A.P j x else 0 := by
  apply ext_inner_left ℝ
  intro y
  rw [A.inner_right, ← A.inner_left]
  split
  · subst i
    exact (A.inner_right j y x).symm
  · rename_i h
    rw [A.orth i j h, inner_zero_right]

theorem parseval (x : E) : ∑ i, ‖A.P i x‖ ^ 2 = ‖x‖ ^ 2 := by
  calc
    _ = ∑ i, ⟪x, A.P i x⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [A.inner_right, real_inner_self_eq_norm_sq]
    _ = _ := by rw [← inner_sum, A.total, real_inner_self_eq_norm_sq]

/-- The norm of everything outside one period is exactly the sum of the
squared norms there, after squaring. -/
theorem outside_sq (i : Fin A.n) (y : E) :
    ‖y - A.P i y‖ ^ 2 = ∑ k ∈ univ.erase i, ‖A.P k y‖ ^ 2 := by
  rw [← A.parseval, ← Finset.sum_erase_add _ _ (mem_univ i)]
  simp only [map_sub, A.project, if_true, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [if_neg (Finset.mem_erase.mp hk).1, sub_zero]

end Setting

/-- A mask is specified by its signs on the periods of one setting. -/
structure Gate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    extends Setting E where
  a : Fin n → ℝ
  sign : ∀ i, |a i| = 1

namespace Gate

variable (A : Gate E)

def R : E →ₗ[ℝ] E := ∑ i, A.a i • A.P i

theorem R_apply (x : E) : A.R x = ∑ i, A.a i • A.P i x := by
  simp only [R, LinearMap.sum_apply, LinearMap.smul_apply]

theorem proj_R (i : Fin A.n) (x : E) : A.P i (A.R x) = A.a i • A.P i x := by
  simp [R_apply, map_sum, A.project]

theorem R_proj (i : Fin A.n) (x : E) : A.R (A.P i x) = A.a i • A.P i x := by
  simp [R_apply, A.project]

theorem norm_signed (i : Fin A.n) (x : E) : ‖A.a i • x‖ = ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, A.sign, one_mul]

theorem norm_R (x : E) : ‖A.R x‖ = ‖x‖ := by
  have e : ‖A.R x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← A.parseval, ← A.parseval x]
    simp only [A.proj_R, A.norm_signed]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem selfadjoint (x y : E) : ⟪A.R x, y⟫_ℝ = ⟪x, A.R y⟫_ℝ := by
  rw [A.R_apply, A.R_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right, A.inner_left, A.inner_right i x y]

theorem involutive (x : E) : A.R (A.R x) = x := by
  calc
    _ = ∑ i, A.a i • (A.a i • A.P i x) := by
      rw [A.R_apply (A.R x)]
      simp only [A.proj_R]
    _ = ∑ i, A.P i x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, ← sq, ← sq_abs, A.sign, one_pow, one_smul]
    _ = x := A.total x

/-- An unused side of a short word uses any fixed setting, with positive signs. -/
def blank (S : Setting E) : Gate E := ⟨S, fun _ => 1, fun _ => abs_one⟩

theorem blank_apply (S : Setting E) (x : E) : (blank S).R x = x := by
  simp only [R_apply, blank, one_smul, S.total]

end Gate

/-- The directed wrong-period energy of §2.3. Use both orientations when
checking a pair of settings. -/
def energy (A B : Setting E) (x : E) : ℝ :=
  ∑ i, ∑ j, ∑ k ∈ univ.erase i, ‖A.P k (B.P j (A.P i x))‖ ^ 2

theorem energy_nonneg (A B : Setting E) (x : E) : 0 ≤ energy A B x := by
  unfold energy
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem energy_R (A : Gate E) (B : Setting E) (x : E) :
    energy A.toSetting B (A.R x) = energy A.toSetting B x := by
  simp only [energy, A.proj_R, map_smul, A.norm_signed]

omit [InnerProductSpace ℝ E] in
/-- Cauchy–Schwarz for a sum of at most M vectors. -/
private theorem norm_sum_sq {n M : ℕ} (hn : n ≤ M) (f : Fin n → E) :
    ‖∑ i, f i‖ ^ 2 ≤ (M : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (n : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ))
        (fun i => ‖f i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      (sum_nonneg fun _ _ => sq_nonneg _)

variable (A B : Gate E) {M : ℕ}

/-- Keep only the part of each signed refinement returning to its own period. -/
def diagonal (x : E) : E := ∑ i, A.P i (B.R (A.P i x))

/-- The complementary part controls both errors. -/
def gap (x : E) : E := B.R x - diagonal A B x

theorem gap_expand (x : E) :
    gap A B x = ∑ i, ∑ j, B.a j •
      (B.P j (A.P i x) - A.P i (B.P j (A.P i x))) := by
  have splitB : B.R x = ∑ i, B.R (A.P i x) := by rw [← map_sum, A.total]
  unfold gap diagonal
  rw [splitB, ← sum_sub_distrib]
  simp only [B.R_apply, map_sum, map_smul, smul_sub, sum_sub_distrib]

theorem gap_sq_le (hA : A.n ≤ M) (hB : B.n ≤ M) (x : E) :
    ‖gap A B x‖ ^ 2 ≤ (M : ℝ) ^ 2 * energy A.toSetting B.toSetting x := by
  rw [gap_expand, sq (M : ℝ), mul_assoc]
  refine (norm_sum_sq hA _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (norm_sum_sq hB _).trans ?_
  simp only [B.norm_signed, A.outside_sq, le_refl]

theorem gap_le (hA : A.n ≤ M) (hB : B.n ≤ M) (x : E) :
    ‖gap A B x‖ ≤ (M : ℝ) * Real.sqrt (energy A.toSetting B.toSetting x) := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (energy_nonneg _ _ _)]
  exact gap_sq_le A B hA hB x

/-- Same-period terms commute exactly with the A mask. -/
theorem diagonal_R (x : E) :
    diagonal A B (A.R x) = A.R (diagonal A B x) := by
  simp only [diagonal, A.proj_R, map_smul, map_sum, A.R_proj]

/-- The commutator contains only wrong-period terms. -/
theorem swap_eq (x : E) :
    A.R (B.R x) - B.R (A.R x) = A.R (gap A B x) - gap A B (A.R x) := by
  rw [gap, gap, map_sub, diagonal_R, sub_sub_sub_cancel_right]

/-- §6.1, step 1, on one vector. -/
theorem swap_le (hA : A.n ≤ M) (hB : B.n ≤ M) (x : E) :
    ‖A.R (B.R x) - B.R (A.R x)‖ ≤
      2 * (M : ℝ) * Real.sqrt (energy A.toSetting B.toSetting x) := by
  rw [swap_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [A.norm_R, two_mul, add_mul]
  have h := gap_le A B hA hB (A.R x)
  rw [energy_R] at h
  exact add_le_add (gap_le A B hA hB x) h

theorem swap_sq_le (hA : A.n ≤ M) (hB : B.n ≤ M) (x : E) :
    ‖A.R (B.R x) - B.R (A.R x)‖ ^ 2 ≤
      (2 * (M : ℝ)) ^ 2 * energy A.toSetting B.toSetting x := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (swap_le A B hA hB x) 2
  rwa [mul_pow, Real.sq_sqrt (energy_nonneg _ _ _)] at h

/-- Actual expectation for a short word. The scoring order is A first, then B. -/
def shortScore (z : E) : ℝ :=
  ∑ i, ∑ j, A.a i * B.a j * ‖B.P j (A.P i z)‖ ^ 2

theorem shortScore_eq (z : E) :
    shortScore A B z = ⟪z, A.R (diagonal A B z)⟫_ℝ := by
  unfold shortScore diagonal
  rw [map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [A.R_proj, real_inner_smul_right, A.inner_right, ← A.inner_left,
      B.R_apply, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right, B.inner_right, real_inner_self_eq_norm_sq, mul_assoc]

theorem short_error_eq (z : E) :
    ⟪z, A.R (B.R z)⟫_ℝ - shortScore A B z = ⟪z, A.R (gap A B z)⟫_ℝ := by
  rw [shortScore_eq, gap, map_sub, inner_sub_right]

theorem short_le (hA : A.n ≤ M) (hB : B.n ≤ M) (z : E) (hz : ‖z‖ = 1) :
    |⟪z, A.R (B.R z)⟫_ℝ - shortScore A B z| ≤
      (M : ℝ) * Real.sqrt (energy A.toSetting B.toSetting z) := by
  rw [short_error_eq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hz, one_mul, A.norm_R]
  exact gap_le A B hA hB z

/-- §6.1, step 2, with the empty-history check. This includes a blank side. -/
theorem short_error_le (hA : A.n ≤ M) (hB : B.n ≤ M) (z : E) (hz : ‖z‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (check : energy A.toSetting B.toSetting z ≤ ε ^ 2) :
    |⟪z, A.R (B.R z)⟫_ℝ - shortScore A B z| ≤ (M : ℝ) * ε := by
  exact (short_le A B hA hB z hz).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hε, check⟩) (Nat.cast_nonneg _))

/-! ## Finite histories -/

/-- Evaluate in operator order. -/
def word : List (Gate E) → E →ₗ[ℝ] E
  | [] => LinearMap.id
  | g :: w => g.R.comp (word w)

@[simp] theorem word_nil (x : E) : word [] x = x := rfl

@[simp] theorem word_cons (g : Gate E) (w : List (Gate E)) (x : E) :
    word (g :: w) x = g.R (word w x) := rfl

theorem word_append (u v : List (Gate E)) (x : E) :
    word (u ++ v) x = word u (word v x) := by
  induction u with
  | nil => rfl
  | cons g u ih => simp only [List.cons_append, word_cons, ih]

theorem word_norm (u : List (Gate E)) (x : E) : ‖word u x‖ = ‖x‖ := by
  induction u with
  | nil => rfl
  | cons g u ih => rw [word_cons, g.norm_R, ih]

theorem word_reverse (u : List (Gate E)) (x y : E) :
    ⟪word u x, y⟫_ℝ = ⟪x, word u.reverse y⟫_ℝ := by
  induction u generalizing y with
  | nil => rfl
  | cons g u ih => rw [word_cons, g.selfadjoint, ih, List.reverse_cons, word_append]; rfl

/-- Sum F over all leaves of the unsigned splitting tree, in operator order.
The rightmost setting splits the root. The leftmost splits each final parent. -/
def leafSum : List (Setting E) → (E → ℝ) → E → ℝ
  | [], F, z => F z
  | S :: w, F, z => leafSum w (fun x => ∑ i, F (S.P i x)) z

theorem leafSum_norm (w : List (Setting E)) (z : E) :
    leafSum w (fun x => ‖x‖ ^ 2) z = ‖z‖ ^ 2 := by
  induction w with
  | nil => rfl
  | cons S w ih => simp only [leafSum, S.parseval, ih]

/-- Push an estimate through a signed word. At each split Cauchy–Schwarz
costs at most M in the squared bound. No per-leaf audit is assumed. -/
theorem word_sq_le (w : List (Gate E)) (hw : ∀ g ∈ w, g.n ≤ M)
    (T : E →ₗ[ℝ] E) (F : E → ℝ) (C : ℝ)
    (bound : ∀ x, ‖T x‖ ^ 2 ≤ C * F x) (z : E) :
    ‖T (word w z)‖ ^ 2 ≤
      (M : ℝ) ^ w.length * C * leafSum (w.map Gate.toSetting) F z := by
  induction w generalizing T F C with
  | nil => simpa [leafSum] using bound z
  | cons g w ih =>
    have hg := hw g (List.mem_cons_self ..)
    have hs (x : E) :
        ‖(T.comp g.R) x‖ ^ 2 ≤ ((M : ℝ) * C) * ∑ i, F (g.P i x) := by
      rw [LinearMap.comp_apply, g.R_apply, map_sum, mul_assoc]
      refine (norm_sum_sq hg _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, g.norm_signed]
      exact bound _
    have h := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
      (T.comp g.R) (fun x => ∑ i, F (g.P i x)) ((M : ℝ) * C) hs
    rw [word_cons, List.length_cons, pow_succ (M : ℝ) w.length, mul_assoc _ (M : ℝ) C,
      List.map_cons, leafSum]
    exact h

/-- The check (2) for a single directed pair after one specified history. -/
def historyEnergy (A B : Setting E) (w : List (Gate E)) (z : E) : ℝ :=
  leafSum (w.map Gate.toSetting) (energy A B) z

theorem swap_history_sq_le (hA : A.n ≤ M) (hB : B.n ≤ M)
    (w : List (Gate E)) (hw : ∀ g ∈ w, g.n ≤ M) (z : E) :
    ‖A.R (B.R (word w z)) - B.R (A.R (word w z))‖ ^ 2 ≤
      (M : ℝ) ^ w.length * (2 * (M : ℝ)) ^ 2 *
        historyEnergy A.toSetting B.toSetting w z :=
  word_sq_le w hw (A.R.comp B.R - B.R.comp A.R) (energy A.toSetting B.toSetting)
    ((2 * (M : ℝ)) ^ 2) (swap_sq_le A B hA hB) z

/-- A single crossing with a suffix of length ℓ costs at most
2 M √(M^ℓ) ε. The prefix may have arbitrary length. -/
theorem swap_history_le (hA : A.n ≤ M) (hB : B.n ≤ M)
    (u w : List (Gate E)) (hw : ∀ g ∈ w, g.n ≤ M) (z : E)
    {ε : ℝ} (hε : 0 ≤ ε) (check : historyEnergy A.toSetting B.toSetting w z ≤ ε ^ 2) :
    ‖word (u ++ A :: B :: w) z - word (u ++ B :: A :: w) z‖ ≤
      2 * (M : ℝ) * Real.sqrt ((M : ℝ) ^ w.length) * ε := by
  rw [word_append, word_append, ← map_sub, word_norm]
  have hm : 0 ≤ (M : ℝ) ^ w.length := pow_nonneg (Nat.cast_nonneg _) _
  have ht : 0 ≤ 2 * (M : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)) hε)).mp
  refine (swap_history_sq_le A B hA hB w hw z).trans ?_
  rw [mul_pow _ ε, mul_pow _ (Real.sqrt _), Real.sq_sqrt hm, mul_comm ((M : ℝ) ^ w.length)]
  exact mul_le_mul_of_nonneg_left check (mul_nonneg (sq_nonneg _) hm)

/-- Uniform cost for the suffix lengths in §6.1. -/
def crossingCost (M J : ℕ) (ε : ℝ) : ℝ := 2 * (M : ℝ) * (M : ℝ) ^ (J - 1) * ε

theorem swap_uniform_le (hA : A.n ≤ M) (hB : B.n ≤ M) (hM : 1 ≤ M)
    (u w : List (Gate E)) (hw : ∀ g ∈ w, g.n ≤ M) (z : E)
    {J : ℕ} (hlen : w.length ≤ 2 * J - 2)
    {ε : ℝ} (hε : 0 ≤ ε) (check : historyEnergy A.toSetting B.toSetting w z ≤ ε ^ 2) :
    ‖word (u ++ A :: B :: w) z - word (u ++ B :: A :: w) z‖ ≤
      crossingCost M J ε := by
  refine (swap_history_le A B hA hB u w hw z hε check).trans ?_
  unfold crossingCost
  apply mul_le_mul_of_nonneg_right _ hε
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨pow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  rw [← pow_mul, Nat.mul_comm (J - 1), Nat.mul_sub, Nat.mul_one]
  exact pow_le_pow_right₀ (by exact_mod_cast hM) hlen

end PC311.Swaps
