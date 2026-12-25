import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Audits, mixing, and the order of limits in the finite supplement. -/
noncomputable section
open Filter Topology
namespace PC311.Scores

/-- The sum of losses bounds every individual loss in a uniform audit. -/
theorem charge {I : Type} [Fintype I] [Nonempty I] (loss : I → ℝ)
    (hn : ∀ i, 0 ≤ loss i) (i : I) :
    loss i ≤ (Fintype.card I : ℝ) * ((∑ j, loss j) / (Fintype.card I : ℝ)) := by
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']
  exact Finset.single_le_sum (f := loss) (fun j _ => hn j) (Finset.mem_univ _)

/-- Passing from the audit bound to an upper bound on the mixed score. -/
theorem penalty {e a b N ρ d : ℝ} (hn : 0 ≤ N) (hd : 0 ≤ d) (hr : 0 < ρ)
    (he : e ≤ a + b * Real.sqrt (N*d)) :
    (e + ρ*(1-d))/(1+ρ) ≤ (a + ρ + b^2*N/(4*ρ))/(1+ρ) := by
  apply div_le_div_of_nonneg_right _ (by linarith)
  have h : b * Real.sqrt (N*d) - ρ*d ≤ b^2*N/(4*ρ) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*ρ)).mpr
    have hs := sq_nonneg (2*ρ*Real.sqrt d - b*Real.sqrt N)
    rw [sub_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hn] at hs
    rw [Real.sqrt_mul hn]
    linarith
  linarith

theorem integer_penalty {a b N γ : ℝ} (ha : 0 < a) (hg : 0 < γ) :
    ∃ r : ℕ, 0 < (r : ℝ) ∧
      (a + r + b^2*N/(4*r))/(1+r) < (a+a*γ+r)/(1+r) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 0 (b^2*N/(4*a*γ)))
  obtain ⟨h0,h⟩ := max_lt_iff.mp hr
  refine ⟨r,h0,?_⟩
  apply (div_lt_div_iff_of_pos_right (by linarith : (0:ℝ) < 1+r)).mpr
  have hh : b^2*N/(4*r) < a*γ := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 4*r)).mpr
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 4*a*γ)).mp h
    linarith
  linarith

/-- This conclusion holds uniformly over all early plans and survives random mixing. -/
theorem single_separation {a b N γ : ℝ} (ha : 0 < a) (hg : 0 < γ) (hn : 0 ≤ N) :
    ∃ r : ℕ, 0 < (r : ℝ) ∧ ∃ cap : ℝ, cap < (a+a*γ+r)/(1+r) ∧
      ∀ e d : ℝ, 0 ≤ d → e ≤ a + b * Real.sqrt (N*d) →
      (e + r*(1-d))/(1+r) ≤ cap := by
  obtain ⟨r,hr,h⟩ := integer_penalty (b := b) (N := N) ha hg
  exact ⟨r,hr,_,h,fun _ _ hd he => penalty hn hd hr he⟩

theorem mixture {I : Type} [Fintype I] (w f : I → ℝ) {cap : ℝ}
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (h : ∀ i, f i ≤ cap) :
    ∑ i, w i * f i ≤ cap := by
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (hn i))
  rwa [← Finset.sum_mul,hs,one_mul] at ht

/-- The path bound in §5, after orthogonal decomposition for each fixed path. -/
theorem paths {I E : Type} [Fintype I] [NormedAddCommGroup E]
    (s l : ℕ) (w : I → ℝ) (v : I → E) (ε : ℝ)
    (hsize : Fintype.card I ≤ s^l) (hweight : ∑ i, (w i)^2 = 1)
    (h : ∀ i, ‖v i‖ ^ 2 ≤ (w i)^2 * ε^2) :
    ‖∑ i, v i‖ ^ 2 ≤ (s : ℝ)^l * ε^2 := by
  calc
    _ ≤ (∑ i, ‖v i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (Fintype.card I : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ))
        (fun i => ‖v i‖)
    _ ≤ (Fintype.card I : ℝ) * ∑ i, (w i)^2 * ε^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,hweight,one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (sq_nonneg _)

/-- A fixed-depth replacement estimate implies the diagonal limit.
The estimate itself is an explicit hypothesis of this theorem. -/
theorem diagonal {early late : ℕ → ℝ} (hn : ∀ i, 0 ≤ early i)
    (hle : ∀ i, early i ≤ late i)
    (replace : ∀ L, ∀ᶠ r in atTop, late r ≤ early L) :
    Tendsto (fun r => late r - early r) atTop (𝓝 0) := by
  have hb : BddBelow (Set.range early) := ⟨0,by rintro _ ⟨i,rfl⟩; exact hn i⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  obtain ⟨L,hL⟩ := exists_lt_of_ciInf_lt (show (⨅ i, early i) < (⨅ i,early i) + δ by linarith)
  filter_upwards [replace L] with r hr
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (hle r))]
  linarith only [ciInf_le hb r, hr,hL]

theorem persistent_gap {early late : ℕ → ℝ} {a b : ℝ}
    (hgap : a < b) (he : ∀ᶠ r in atTop, early r ≤ a) (hl : ∀ r, b ≤ late r) :
    ¬ Tendsto (fun r => late r - early r) atTop (𝓝 0) := by
  intro ht
  have h := ht.eventually (gt_mem_nhds (show 0 < b-a by linarith))
  obtain ⟨r,hr,h'⟩ := (he.and h).exists
  change late r - early r < b-a at h'
  linarith only [hr,h',hl r]

end PC311.Scores
