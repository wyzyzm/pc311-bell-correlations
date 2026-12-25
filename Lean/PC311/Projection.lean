import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PC-311, finite supplement §§2–3

`Resolution` is a finite orthogonal resolution of the identity.  The first part
proves the audit bound for any such resolution.  The second constructs these
maps from the actual fibers of finite observations.  Euclidean coordinates
use sums, so the table formulas divide squared norms by the record count.
-/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace PC311.Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A single setting. There is no axiom relating two settings. -/
structure Resolution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Type*) [Fintype I] where
  P : I → E →ₗ[ℝ] E
  symmetric : ∀ i x y, ⟪P i x, y⟫_ℝ = ⟪x, P i y⟫_ℝ
  disjoint : ∀ {i k}, i ≠ k → ∀ x, P i (P k x) = 0
  total : ∀ x, ∑ i, P i x = x

namespace Resolution

variable (A : Resolution E I) (B : Resolution E J)

theorem idempotent (i : I) (x : E) : A.P i (A.P i x) = A.P i x := by
  calc
    _ = ∑ k, A.P k (A.P i x) :=
      (sum_eq_single_of_mem i (mem_univ _) fun k _ hk => A.disjoint hk x).symm
    _ = _ := A.total _

theorem orthogonal {i k : I} (hik : i ≠ k) (x y : E) :
    ⟪A.P i x, A.P k y⟫_ℝ = 0 := by
  rw [A.symmetric, A.disjoint hik, inner_zero_right]

theorem projected_inner (i : I) (x : E) :
    ⟪x, A.P i x⟫_ℝ = ‖A.P i x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, A.symmetric, A.idempotent]

theorem parseval (x : E) : ∑ i, ‖A.P i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [← A.projected_inner, ← inner_sum, A.total, real_inner_self_eq_norm_sq]

theorem contractive (i : I) (x : E) : ‖A.P i x‖ ≤ ‖x‖ := by
  have h : ‖A.P i x‖ ^ 2 ≤ ∑ k, ‖A.P k x‖ ^ 2 :=
    single_le_sum (f := fun k => ‖A.P k x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [A.parseval] at h
  nlinarith [norm_nonneg x]

/-- Splitting every leaf by one more setting preserves the total energy. -/
theorem split_energy {α : Type*} [Fintype α] (h : α → E) :
    ∑ a, ∑ i, ‖A.P i (h a)‖ ^ 2 = ∑ a, ‖h a‖ ^ 2 := by
  simp_rw [A.parseval]

theorem sequential_energy (x : E) :
    ∑ i, ∑ j, ‖B.P j (A.P i x)‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [B.parseval, A.parseval]

/-- In the commuting case the ordered cell is the usual projective correlation. -/
theorem cell_eq_inner (i : I) (j : J) (x : E)
    (h : A.P i (B.P j x) = B.P j (A.P i x)) :
    ‖B.P j (A.P i x)‖ ^ 2 = ⟪x, A.P i (B.P j x)⟫_ℝ := by
  rw [← B.projected_inner, A.symmetric, ← h, A.idempotent]

variable [DecidableEq I]

/-- Wrong-period energy for the specified outgoing period and reply. -/
def leakage (x : E) (i : I) (j : J) : ℝ :=
  ∑ k ∈ univ.erase i, ‖A.P k (B.P j (A.P i x))‖ ^ 2

/-- The audit in §2.3, including all outgoing periods and all replies. -/
def D (x : E) : ℝ := ∑ i, ∑ j, A.leakage B x i j

theorem leakage_nonneg (x : E) (i : I) (j : J) :
    0 ≤ A.leakage B x i j :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem D_nonneg (x : E) : 0 ≤ A.D B x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => A.leakage_nonneg B x i j

theorem leakage_add_return (x : E) (i : I) (j : J) :
    A.leakage B x i j + ‖A.P i (B.P j (A.P i x))‖ ^ 2 =
      ‖B.P j (A.P i x)‖ ^ 2 := by
  unfold leakage
  rw [sum_erase_add _ _ (mem_univ i), A.parseval]

theorem D_add_return (x : E) :
    A.D B x + (∑ i, ∑ j, ‖A.P i (B.P j (A.P i x))‖ ^ 2) = ‖x‖ ^ 2 := by
  unfold D
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, A.leakage_add_return, B.parseval, A.parseval]

theorem D_eq_zero_of_commute
    (h : ∀ i j x, A.P i (B.P j x) = B.P j (A.P i x)) (x : E) :
    A.D B x = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k hk => ?_
  rw [h, A.disjoint (mem_erase.mp hk).1, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- The two directions of a change of period. -/
def exchange (x : E) (i : I) (j : J) (k : I) : E :=
  A.P i (B.P j (A.P k x)) - A.P k (B.P j (A.P i x))

theorem commutator_expansion (x : E) (i : I) (j : J) :
    A.P i (B.P j x) - B.P j (A.P i x) =
      ∑ k ∈ univ.erase i, A.exchange B x i j k := by
  rw [sum_erase_eq_sub (mem_univ i)]
  unfold exchange
  rw [sub_self, sub_zero, sum_sub_distrib, ← map_sum, ← map_sum, A.total, A.total]

omit [DecidableEq I] in
theorem exchange_sq (x : E) (i : I) (j : J) {k : I} (hk : k ≠ i) :
    ‖A.exchange B x i j k‖ ^ 2 =
      ‖A.P i (B.P j (A.P k x))‖ ^ 2 + ‖A.P k (B.P j (A.P i x))‖ ^ 2 :=
  by
    simp only [exchange, sq]
    exact norm_sub_sq_eq_norm_sq_add_norm_sq_real (A.orthogonal hk.symm _ _)

/-- Each directed off-diagonal term is charged at most once. -/
theorem exchange_energy_le_D (x : E) (i : I) (j : J) :
    ∑ k ∈ univ.erase i, ‖A.exchange B x i j k‖ ^ 2 ≤ A.D B x := by
  calc
    _ ≤ ∑ k ∈ univ.erase i,
        (A.leakage B x k j + ‖A.P k (B.P j (A.P i x))‖ ^ 2) := by
      refine sum_le_sum fun k hk => ?_
      have hki := (mem_erase.mp hk).1
      rw [A.exchange_sq B x i j hki]
      exact add_le_add (single_le_sum
        (f := fun t => ‖A.P t (B.P j (A.P k x))‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hki.symm, mem_univ i⟩)) le_rfl
    _ = ∑ k, A.leakage B x k j := by
      rw [sum_add_distrib]
      exact sum_erase_add _ (fun k => A.leakage B x k j) (mem_univ i)
    _ ≤ A.D B x := by
      exact sum_le_sum fun k _ => single_le_sum
        (f := A.leakage B x k) (fun t _ => A.leakage_nonneg B x k t) (mem_univ j)

end Resolution

omit [InnerProductSpace ℝ E] in
private theorem norm_sum_sq_bound {ι : Type*} (s : Finset ι) (u : ι → E) :
    ‖∑ k ∈ s, u k‖ ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, ‖u k‖ ^ 2 := by
  calc
    _ ≤ (∑ k ∈ s, ‖u k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun k => ‖u k‖)

namespace Resolution

variable [DecidableEq I] (A : Resolution E I) (B : Resolution E J)

/-- Pair the two directions for each k ≠ i before Cauchy–Schwarz.
This even gives the factor m − 1, including zero for a single period. -/
theorem commutator_sq_sharp (x : E) (i : I) (j : J) :
    ‖A.P i (B.P j x) - B.P j (A.P i x)‖ ^ 2 ≤
      ((univ.erase i).card : ℝ) * A.D B x := by
  rw [A.commutator_expansion]
  exact (norm_sum_sq_bound _ _).trans (mul_le_mul_of_nonneg_left
    (A.exchange_energy_le_D B x i j) (Nat.cast_nonneg _))

theorem commutator_sq_le (x : E) (i : I) (j : J) :
    ‖A.P i (B.P j x) - B.P j (A.P i x)‖ ^ 2 ≤
      (Fintype.card I : ℝ) * A.D B x := by
  refine (A.commutator_sq_sharp B x i j).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ?_) (A.D_nonneg B x))
  rw [← card_univ]
  exact card_erase_le

/-- Eq. (2) bounds the total commutator energy on any one history. -/
theorem history_commutator_sq_le {α : Type*} [Fintype α] (h : α → E)
    {ε : ℝ} (audit : ∑ a, A.D B (h a) ≤ ε ^ 2) (i : I) (j : J) :
    ∑ a, ‖A.P i (B.P j (h a)) - B.P j (A.P i (h a))‖ ^ 2 ≤
      (Fintype.card I : ℝ) * ε ^ 2 := by
  refine (sum_le_sum fun a _ => A.commutator_sq_le B (h a) i j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left audit (Nat.cast_nonneg _)

theorem commutator_le {x : E} {ε : ℝ} (hε : 0 ≤ ε)
    (audit : A.D B x ≤ ε ^ 2) (i : I) (j : J) :
    ‖A.P i (B.P j x) - B.P j (A.P i x)‖ ≤ Real.sqrt (Fintype.card I) * ε := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hε)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (A.commutator_sq_le B x i j).trans
    (mul_le_mul_of_nonneg_left audit (Nat.cast_nonneg _))

theorem leaf_commutator_le {α : Type*} [Fintype α] (h : α → E)
    {ε : ℝ} (hε : 0 ≤ ε) (audit : ∑ a, A.D B (h a) ≤ ε ^ 2)
    (a : α) (i : I) (j : J) :
    ‖A.P i (B.P j (h a)) - B.P j (A.P i (h a))‖ ≤
      Real.sqrt (Fintype.card I) * ε :=
  A.commutator_le B hε ((single_le_sum (f := fun t => A.D B (h t))
    (fun _ _ => A.D_nonneg B _) (mem_univ a)).trans audit) i j

end Resolution

/-! ## Conditional means on the finite record space -/

abbrev Table (Ω : Type*) := EuclideanSpace ℝ Ω

variable {Ω : Type*} [Fintype Ω]

def meanSq (x : Table Ω) : ℝ := ‖x‖ ^ 2 / Fintype.card Ω

theorem table_inner (x y : Table Ω) : ⟪x, y⟫_ℝ = ∑ a, x a * y a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply, star_trivial]

theorem meanSq_eq (x : Table Ω) :
    meanSq x = (∑ a, (x a) ^ 2) / Fintype.card Ω := by
  rw [meanSq, ← real_inner_self_eq_norm_sq, table_inner]
  simp only [sq]

theorem meanSq_nonneg (x : Table Ω) : 0 ≤ meanSq x :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem meanSq_smul (c : ℝ) (x : Table Ω) : meanSq (c • x) = c ^ 2 * meanSq x := by
  rw [meanSq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, meanSq, mul_div_assoc]

/-- The records giving the same observation as a. For a message function g,
take the setoid `Setoid.ker g`. -/
def fiber (R : Setoid Ω) (a : Ω) : Finset Ω := by
  classical
  exact univ.filter (R a)

@[simp] theorem mem_fiber {R : Setoid Ω} {a b : Ω} : b ∈ fiber R a ↔ R a b := by
  classical
  simp [fiber]

theorem fiber_eq {R : Setoid Ω} {a b : Ω} (h : R a b) : fiber R a = fiber R b := by
  ext c
  rw [mem_fiber, mem_fiber]
  exact ⟨R.trans' (R.symm' h), R.trans' h⟩

theorem fiber_card_pos (R : Setoid Ω) (a : Ω) : 0 < ((fiber R a).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨a, mem_fiber.mpr (R.refl' a)⟩)

/-- Conditional prediction, computed by a finite sum on each nonempty fiber. -/
def avg (R : Setoid Ω) : Table Ω →ₗ[ℝ] Table Ω where
  toFun x := (WithLp.equiv 2 _).symm fun a =>
    (∑ b ∈ fiber R a, x b) / (fiber R a).card
  map_add' x y := by
    apply PiLp.ext
    intro a
    simp only [WithLp.equiv_symm_pi_apply, PiLp.add_apply, sum_add_distrib, add_div]
  map_smul' c x := by
    apply PiLp.ext
    intro a
    simp only [WithLp.equiv_symm_pi_apply, PiLp.smul_apply, RingHom.id_apply,
      smul_eq_mul, ← mul_sum, mul_div_assoc]

theorem avg_apply (R : Setoid Ω) (x : Table Ω) (a : Ω) :
    avg R x a = (∑ b ∈ fiber R a, x b) / (fiber R a).card := rfl

/-- A predictor using only the given observation. -/
def Observable (R : Setoid Ω) (x : Table Ω) : Prop := ∀ ⦃a b⦄, R a b → x a = x b

theorem avg_observable (R : Setoid Ω) (x : Table Ω) : Observable R (avg R x) := by
  intro a b h
  rw [avg_apply, avg_apply, fiber_eq h]

theorem avg_fix {R : Setoid Ω} {x : Table Ω} (h : Observable R x) : avg R x = x := by
  apply PiLp.ext
  intro a
  rw [avg_apply, div_eq_iff (fiber_card_pos R a).ne']
  calc
    _ = ∑ _b ∈ fiber R a, x a := sum_congr rfl fun _ hb => (h (mem_fiber.mp hb)).symm
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem avg_idempotent (R : Setoid Ω) (x : Table Ω) : avg R (avg R x) = avg R x :=
  avg_fix (avg_observable R x)

/-- The averaging kernel is symmetric, since records in a common fiber
have identical denominators. -/
theorem avg_symmetric (R : Setoid Ω) (x y : Table Ω) :
    ⟪avg R x, y⟫_ℝ = ⟪x, avg R y⟫_ℝ := by
  classical
  rw [table_inner, table_inner]
  simp only [avg_apply, sum_div, sum_mul, mul_sum]
  unfold fiber
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : R a b
  · rw [if_pos (R.symm' h), if_pos h]
    have hf := fiber_eq h
    unfold fiber at hf
    rw [hf]
    ring
  · rw [if_neg (mt R.symm' h), if_neg h]

/-- Finer data preserve every older prediction. -/
theorem avg_fine_coarse {S R : Setoid Ω} (le : S ≤ R) (x : Table Ω) :
    avg S (avg R x) = avg R x :=
  avg_fix fun _ _ h => avg_observable R x (le h)

/-- The finite tower law, also for fibers of unequal sizes. -/
theorem avg_coarse_fine {S R : Setoid Ω} (le : S ≤ R) (x : Table Ω) :
    avg R (avg S x) = avg R x := by
  apply ext_inner_left ℝ
  intro y
  rw [← avg_symmetric, ← avg_symmetric, avg_fine_coarse le, avg_symmetric]

theorem avg_full (x : Table Ω) : avg ⊥ x = x :=
  avg_fix fun _ _ h => congrArg x h

theorem avg_empty (x : Table Ω) (a : Ω) :
    avg ⊤ x a = (∑ b, x b) / Fintype.card Ω := by
  have h : fiber ⊤ a = (univ : Finset Ω) := by
    ext b
    rw [mem_fiber]
    exact ⟨fun _ => mem_univ _, fun _ => trivial⟩
  rw [avg_apply, h, card_univ]

theorem residual_orthogonal {R : Setoid Ω} {y : Table Ω} (hy : Observable R y)
    (x : Table Ω) : ⟪x - avg R x, y⟫_ℝ = 0 := by
  rw [inner_sub_left, avg_symmetric, avg_fix hy, sub_self]

def mse (R : Setoid Ω) (x : Table Ω) : ℝ := meanSq (x - avg R x)

/-- Exact excess error of any competing predictor, hence optimality. -/
theorem mse_decomposition {R : Setoid Ω} {y : Table Ω} (hy : Observable R y)
    (x : Table Ω) : meanSq (x - y) = mse R x + meanSq (y - avg R x) := by
  have ho : Observable R (y - avg R x) := by
    intro a b h
    rw [PiLp.sub_apply, PiLp.sub_apply, hy h, avg_observable R x h]
  have he := norm_sub_sq_eq_norm_sq_add_norm_sq_real (residual_orthogonal ho x)
  rw [sub_sub_sub_cancel_right] at he
  simp only [mse, meanSq, sq, he, add_div]

theorem mse_minimal {R : Setoid Ω} {y : Table Ω} (hy : Observable R y)
    (x : Table Ω) : mse R x ≤ meanSq (x - y) := by
  rw [mse_decomposition hy]
  exact le_add_of_nonneg_right (meanSq_nonneg _)

/-- The gain from refining a partition is exactly the mean square of the innovation. -/
theorem mse_drop {S R : Setoid Ω} (h : S ≤ R) (x : Table Ω) :
    mse R x - mse S x = meanSq (avg S x - avg R x) := by
  have hobs : Observable S (avg R x) := fun _ _ hab => avg_observable R x (h hab)
  have ht := mse_decomposition hobs x
  unfold mse at *
  rw [ht, add_sub_cancel_left, meanSq, meanSq, norm_sub_rev]

/-- A prefix filtration on full tables, with the initial mean included in
the first period. On centered tables this is the zero initial forecast. -/
structure Chain (Ω : Type*) [Fintype Ω] (n : ℕ) where
  prefixAt : ℕ → Setoid Ω
  fine : Antitone prefixAt
  final : prefixAt n = ⊥
  pos : 0 < n

namespace Chain
variable {n : ℕ} (F : Chain Ω n)

def C (r : ℕ) : Table Ω →ₗ[ℝ] Table Ω :=
  if r = 0 then 0 else avg (F.prefixAt r)

theorem symm (r : ℕ) (x y : Table Ω) :
    ⟪F.C r x, y⟫_ℝ = ⟪x, F.C r y⟫_ℝ := by
  by_cases h : r = 0
  · simp [C,h]
  · simpa [C,h] using avg_symmetric (F.prefixAt r) x y

theorem nested {r s : ℕ} (h : r ≤ s) (x : Table Ω) :
    F.C r (F.C s x) = F.C r x ∧ F.C s (F.C r x) = F.C r x := by
  by_cases hr : r = 0
  · simp [C,hr]
  have hs : s ≠ 0 := by omega
  simp only [C,if_neg hr,if_neg hs]
  exact ⟨avg_coarse_fine (F.fine h) x, avg_fine_coarse (F.fine h) x⟩

def step (i : Fin n) := F.C (i.val + 1) - F.C i.val

theorem apart {i j : Fin n} (h : i ≠ j) (x : Table Ω) :
    F.step i (F.step j x) = 0 := by
  simp only [step,LinearMap.sub_apply,map_sub]
  rcases lt_or_gt_of_ne h with hl | hg
  · have h' : i.val + 1 ≤ j.val := hl
    rw [(F.nested (show i.val + 1 ≤ j.val + 1 by omega) x).1,
      (F.nested h' x).1, (F.nested (show i.val ≤ j.val + 1 by omega) x).1,
      (F.nested (show i.val ≤ j.val by omega) x).1]
    simp
  · have h' : j.val + 1 ≤ i.val := hg
    rw [(F.nested (show j.val + 1 ≤ i.val + 1 by omega) x).2,
      (F.nested (show j.val ≤ i.val + 1 by omega) x).2,
      (F.nested h' x).2, (F.nested (show j.val ≤ i.val by omega) x).2]
    simp

def resolution : Resolution (Table Ω) (Fin n) where
  P := F.step
  symmetric := by
    intro i x y
    simp only [step,LinearMap.sub_apply,inner_sub_left,inner_sub_right,F.symm]
  disjoint := fun h x => F.apart h x
  total := by
    intro x
    simp only [step,LinearMap.sub_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => F.C (j + 1) x - F.C j x),
      Finset.sum_range_sub (fun j => F.C j x)]
    simp [C, F.pos.ne', F.final, avg_full]

end Chain
end PC311.Projection