import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PC-311 主报告 §5.3、有限记录补篇 §6.1

一次抽样是有序三元组 (牌组, 第一张牌, 第二张牌)。相对串的化简、长短分类由
抽签规则提供。短串的输入是实际猜测的符号期望。长串的猜测在这里由全部牌组
的有符号权重算出。几何输入是单牌向量、相对串向量和参考向量。

精确情形用逐对内积等式和逐短串等式。有限情形用这两项的逐点误差界。
从历史核对推出逐点界的算符估计不在本模块内。
-/

noncomputable section

namespace PC311.Deck

open scoped BigOperators InnerProductSpace

variable {D R W E : Type*} [Fintype D] [Fintype R]

/-- 牌位类型统一为 R。各副牌可以用零概率补齐，也允许重复牌。 -/
structure Game (D R W : Type*) [Fintype D] [Fintype R] where
  weight : D → ℝ
  prob : D → R → ℝ
  sign : D → R → ℝ
  rel : D → R → R → W
  long : Finset W
  weight_nonneg : ∀ d, 0 ≤ weight d
  weight_sum : ∑ d, weight d = 1
  prob_nonneg : ∀ d r, 0 ≤ prob d r
  prob_sum : ∀ d, ∑ r, prob d r = 1
  sign_abs : ∀ d r, |sign d r| = 1

abbrev Draw (D R : Type*) := D × R × R

variable (G : Game D R W)

/-- 同副牌内有放回独立抽两次，包括 r = t。 -/
def mass (x : Draw D R) : ℝ :=
  G.weight x.1 * G.prob x.1 x.2.1 * G.prob x.1 x.2.2

def target (x : Draw D R) : ℝ :=
  G.sign x.1 x.2.1 * G.sign x.1 x.2.2

def word (x : Draw D R) : W :=
  G.rel x.1 x.2.1 x.2.2

def signedMass (x : Draw D R) : ℝ := mass G x * target G x

theorem mass_nonneg (x : Draw D R) : 0 ≤ mass G x :=
  mul_nonneg (mul_nonneg (G.weight_nonneg _) (G.prob_nonneg _ _)) (G.prob_nonneg _ _)

theorem mass_sum : ∑ x, mass G x = 1 := by
  unfold Draw mass
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, G.prob_sum, mul_one, G.weight_sum]

theorem abs_signedMass (x : Draw D R) : |signedMass G x| = mass G x := by
  simp only [signedMass, target, abs_mul, abs_of_nonneg (mass_nonneg G x), G.sign_abs, mul_one]

/-- 多数符号。零系数时任选正号。 -/
def majority (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1

theorem mul_majority (c : ℝ) : c * majority c = |c| := by
  by_cases hc : 0 ≤ c
  · simp [majority, hc, abs_of_nonneg hc]
  · simp [majority, hc, abs_of_neg (lt_of_not_ge hc)]

/-- 即使允许随机猜测，其条件符号期望 a 也不能改善多数规则。 -/
theorem majority_optimal (c a : ℝ) (ha : |a| ≤ 1) : c * a ≤ c * majority c := by
  rw [mul_majority]
  calc
    c * a ≤ |c * a| := le_abs_self _
    _ = |c| * |a| := abs_mul _ _
    _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = |c| := mul_one _

section Scoring

variable [DecidableEq W]

/-- C_w 对所有牌组和所有有序牌对求和，求和内保留符号。 -/
def coeff (w : W) : ℝ :=
  ∑ x, if word G x = w then signedMass G x else 0

/-- q w 是短串的奇偶符号期望，长串只看 w。 -/
def guess (q : W → ℝ) (w : W) : ℝ :=
  if w ∈ G.long then majority (coeff G w) else q w

/-- W 从逐对条件命中率求平均。符号乘积为 +1 表示命中，为 -1 表示失误。 -/
def win (q : W → ℝ) : ℝ :=
  ∑ x, mass G x * ((1 + target G x * guess G q (word G x)) / 2)

theorem win_bias (q : W → ℝ) :
    2 * win G q - 1 = ∑ x, signedMass G x * guess G q (word G x) := by
  apply sub_eq_iff_eq_add.mpr
  rw [win, Finset.mul_sum, ← mass_sum G, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [mass_sum G]
  unfold signedMass
  ring

variable [Fintype W]

/-- 对任意只依赖相对串的函数，把抽签对按相对串合并。 -/
theorem group_by_word (f : W → ℝ) :
    ∑ x, signedMass G x * f (word G x) = ∑ w, coeff G w * f w := by
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset W))]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

/-- 隐藏牌组后，同一个长串只取一次绝对值。 -/
theorem grouped_bias (q : W → ℝ) :
    2 * win G q - 1 =
      ∑ w, if w ∈ G.long then |coeff G w| else coeff G w * q w := by
  rw [win_bias, group_by_word]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∈ G.long <;> simp [guess, hw, mul_majority]

end Scoring

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- m_d 是该副牌内的带符号平均向量。v d r 表示 h_{g_r}。 -/
def mean (v : D → R → E) (d : D) : E :=
  ∑ r, (G.prob d r * G.sign d r) • v d r

def energy (v : D → R → E) : ℝ := ∑ d, G.weight d * ‖mean G v d‖ ^ 2

def gram (v : D → R → E) (x : Draw D R) : ℝ :=
  ⟪v x.1 x.2.1, v x.1 x.2.2⟫_ℝ

/-- 两次使用内积的可加性，得到同一副牌的完整有序双和。 -/
theorem mean_sq (v : D → R → E) (d : D) :
    ‖mean G v d‖ ^ 2 =
      ∑ r, ∑ t, G.prob d r * G.prob d t * (G.sign d r * G.sign d t) *
        ⟪v d r, v d t⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, mean, sum_inner]
  apply Finset.sum_congr rfl
  intro r _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem energy_pairs (v : D → R → E) :
    energy G v = ∑ x, signedMass G x * gram v x := by
  unfold energy Draw signedMass mass target gram
  simp only [Fintype.sum_prod_type, mean_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- 单个长串的补偿，包括 c = 0。 -/
theorem long_square (c : ℝ) (Z u : E) (hZ : ‖Z‖ = 1) (hu : ‖u‖ = 1) :
    |c| - c * ⟪Z, u⟫_ℝ = (1 / 2 : ℝ) * (|c| * ‖Z - majority c • u‖ ^ 2) := by
  have hs : |majority c| = 1 := by
    unfold majority
    split <;> simp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hs, hZ, hu]
  by_cases hc : 0 ≤ c
  · rw [majority, if_pos hc, abs_of_nonneg hc]
    ring
  · rw [majority, if_neg hc, abs_of_neg (lt_of_not_ge hc)]
    ring

variable [DecidableEq W]

/-- 先按相对串合并，再对非零长串各补一次。u w 表示 h_w。 -/
def correction (Z : E) (u : W → E) : ℝ :=
  (1 / 2 : ℝ) * ∑ w ∈ G.long with coeff G w ≠ 0,
    |coeff G w| * ‖Z - majority (coeff G w) • u w‖ ^ 2

theorem correction_all (Z : E) (u : W → E) :
    correction G Z u = (1 / 2 : ℝ) * ∑ w ∈ G.long,
      |coeff G w| * ‖Z - majority (coeff G w) • u w‖ ^ 2 := by
  unfold correction
  congr 1
  apply Finset.sum_filter_of_ne
  intro w _ h hw
  exact h (by simp [hw])

/-- 两个均方项之和，补篇式 (4) 中的 H。 -/
def H (v : D → R → E) (Z : E) (u : W → E) : ℝ :=
  energy G v + correction G Z u

omit [DecidableEq W] in
theorem energy_nonneg (v : D → R → E) : 0 ≤ energy G v :=
  Finset.sum_nonneg fun d _ => mul_nonneg (G.weight_nonneg d) (sq_nonneg _)

theorem correction_nonneg (Z : E) (u : W → E) : 0 ≤ correction G Z u :=
  mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

theorem H_nonneg (v : D → R → E) (Z : E) (u : W → E) : 0 ≤ H G v Z u :=
  add_nonneg (energy_nonneg G v) (correction_nonneg G Z u)

/-- 扣掉补偿后，长串用几何内积，短串仍用实际期望。 -/
def response (q : W → ℝ) (Z : E) (u : W → E) (w : W) : ℝ :=
  if w ∈ G.long then ⟪Z, u w⟫_ℝ else q w

variable [Fintype W]

theorem bias_with_correction (q : W → ℝ) (Z : E) (u : W → E)
    (hZ : ‖Z‖ = 1) (hu : ∀ w ∈ G.long, ‖u w‖ = 1) :
    2 * win G q - 1 =
      (∑ x, signedMass G x * response G q Z u (word G x)) + correction G Z u := by
  rw [grouped_bias, group_by_word, correction_all, Finset.mul_sum,
    ← Fintype.sum_ite_mem G.long, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∈ G.long
  · simp only [response, if_pos hw]
    rw [← long_square (coeff G w) Z (u w) hZ (hu w hw)]
    ring
  · simp [response, hw]

/-- 精确与有限情形共用的差值恒等式。右侧逐对比较，长串已无多数猜测误差。 -/
theorem residual (q : W → ℝ) (v : D → R → E) (Z : E) (u : W → E)
    (hZ : ‖Z‖ = 1) (hu : ∀ w ∈ G.long, ‖u w‖ = 1) :
    2 * win G q - 1 - H G v Z u =
      ∑ x, signedMass G x * (response G q Z u (word G x) - gram v x) := by
  rw [bias_with_correction G q Z u hZ hu, H, energy_pairs]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

section Exact

variable (q : W → ℝ) (v : D → R → E) (Z : E) (u : W → E)
    (hZ : ‖Z‖ = 1) (hu : ∀ w ∈ G.long, ‖u w‖ = 1)
    (hpair : ∀ x, gram v x = ⟪Z, u (word G x)⟫_ℝ)
    (hshort : ∀ w, w ∉ G.long → q w = ⟪Z, u w⟫_ℝ)

include hZ hu hpair hshort

/-- 主报告 §5.3 式 (3)。逐对交换没有误差，短串期望与内积一致。 -/
theorem mean_square_identity :
    2 * win G q - 1 = H G v Z u := by
  rw [← sub_eq_zero, residual G q v Z u hZ hu]
  apply Finset.sum_eq_zero
  intro x _
  rw [hpair x]
  by_cases hw : word G x ∈ G.long
  · simp [response, hw]
  · simp [response, hw, hshort _ hw]

theorem half_bound : (1 / 2 : ℝ) ≤ win G q := by
  linarith only [mean_square_identity G q v Z u hZ hu hpair hshort, H_nonneg G v Z u]

end Exact

end PC311.Deck
