import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! One common completion for an arbitrary family of rational finite tests. -/
noncomputable section
open Set
namespace PC311.Separation

theorem ratPi (I : Type) :
    DenseRange (fun q : I → ℚ => fun i => (q i : ℝ)) :=
  DenseRange.piMap (X := fun _ : I => ℚ) (Y := fun _ => ℝ)
    (f := fun _ => fun q : ℚ => (q : ℝ)) (fun _ => Rat.denseRange_cast)

variable {I : Type} [Fintype I]

/-- A closed projection argument extends rational nonnegative stake vectors to real ones.
The maximizing choice may vary with the stakes. -/
theorem extendStakes {X : Type} [TopologicalSpace X] [CompactSpace X]
    (L : X → I → ℝ) (hL : Continuous L)
    (h : ∀ q : I → ℚ, (∀ i, 0 ≤ q i) → ∃ x, 0 ≤ ∑ i, (q i : ℝ) * L x i)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ x, 0 ≤ ∑ i, r i * L x i := by
  let S : Set ((I → ℝ) × X) :=
    {p | 0 ≤ ∑ i, max (p.1 i) 0 * L p.2 i}
  have hS : IsClosed S := by
    apply isClosed_le continuous_const
    exact continuous_finset_sum _ fun i _ =>
      (((continuous_apply i).comp continuous_fst).max continuous_const).mul
        (((continuous_apply i).comp hL).comp continuous_snd)
  have hit : r ∈ Prod.fst '' S := by
    refine (ratPi I).induction_on (p := fun y => y ∈ Prod.fst '' S) r
      (isClosedMap_fst_of_compactSpace S hS) ?_
    intro q
    obtain ⟨x,hx⟩ := h (fun i => max (q i) 0) (fun _ => le_max_right _ _)
    refine ⟨(fun i => (q i : ℝ), x), ?_, rfl⟩
    change 0 ≤ ∑ i, max (q i : ℝ) 0 * L x i
    simpa only [Rat.cast_max, Rat.cast_zero] using hx
  obtain ⟨⟨y,x⟩, hy, rfl⟩ := hit
  refine ⟨x, ?_⟩
  change 0 ≤ ∑ i, max (y i) 0 * L x i at hy
  simpa only [max_eq_left (hr _)] using hy

/-- A compact convex set hitting every rational halfspace with nonnegative normal
meets the nonnegative orthant. -/
theorem orthant (S : Set (I → ℝ)) (hc : IsCompact S) (hv : Convex ℝ S)
    (h : ∀ q : I → ℚ, (∀ i, 0 ≤ q i) → ∃ y ∈ S, 0 ≤ ∑ i, (q i : ℝ) * y i) :
    ∃ y ∈ S, ∀ i, 0 ≤ y i := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  by_contra bad
  have hd : Disjoint S (Ici 0) := Set.disjoint_left.mpr fun y hy h0 => bad ⟨y, hy, h0⟩
  obtain ⟨f,u,v,hu,huv,hv'⟩ :=
    geometric_hahn_banach_compact_closed hv hc (convex_Ici _) isClosed_Ici hd
  have h0 : v < 0 := by simpa using hv' 0 (by exact Set.left_mem_Ici)
  let e (i : I) : I → ℝ := fun j => if i = j then 1 else 0
  have hp : ∀ i, 0 ≤ f (e i) := by
    intro i
    apply le_of_not_gt
    intro hi
    have ht : 0 ≤ v / f (e i) := div_nonneg_of_nonpos h0.le hi.le
    have he : (v / f (e i)) • e i ∈ Ici (0 : I → ℝ) := by
      intro j
      change 0 ≤ v / f (e i) * (if i = j then 1 else 0)
      exact mul_nonneg ht (by split <;> simp)
    have hl := hv' _ he
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi.ne] at hl
    exact lt_irrefl _ hl
  obtain ⟨y,hy⟩ := extendStakes (fun x : S => x.val) continuous_subtype_val
    (fun q hq => by
      obtain ⟨a,ha,ha'⟩ := h q hq
      exact ⟨⟨a,ha⟩,ha'⟩) (fun i => f (e i)) hp
  have heq : ∑ i, y.val i • e i = y.val := by
    ext j
    simp [Finset.sum_apply, e]
  have hf : 0 ≤ f y.val := by
    conv_rhs => rw [← heq]
    rw [map_sum]
    simpa only [map_smul, smul_eq_mul, mul_comm] using hy
  exact (not_lt_of_ge hf) ((hu y y.property).trans (huv.trans h0))

/-- A finite-intersection argument. Each test depends continuously and affinely
on the completion. No enumeration of words or of tests is required. -/
theorem common {X D : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (K : Set X) (hk : IsCompact K) (hconv : Convex ℝ K)
    (L : D → X → ℝ) (hcont : ∀ d, Continuous (L d))
    (haff : ∀ d x y (a b : ℝ), a + b = 1 →
      L d (a • x + b • y) = a * L d x + b * L d y)
    (h : ∀ (s : Finset D) (q : s → ℚ), (∀ i, 0 ≤ q i) →
      ∃ x ∈ K, 0 ≤ ∑ i : s, (q i : ℝ) * L i.val x) :
    ∃ x ∈ K, ∀ d, 0 ≤ L d x := by
  classical
  let F (d : D) := {x | 0 ≤ L d x}
  have hF : ∀ d, IsClosed (F d) := fun d => isClosed_le continuous_const (hcont d)
  suffices hh : ∀ s : Finset D, (K ∩ ⋂ d ∈ s, F d).Nonempty by
    obtain ⟨x,hx,hx'⟩ := hk.inter_iInter_nonempty F hF hh
    exact ⟨x,hx,fun d => Set.mem_iInter.mp hx' d⟩
  intro s
  let T (x : X) (i : s) := L i.val x
  have hc : IsCompact (T '' K) := hk.image (continuous_pi fun i => hcont i.val)
  have hv : Convex ℝ (T '' K) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨_, hconv hx hy ha hb hab, funext fun i => haff i.val x y a b hab⟩
  obtain ⟨_, ⟨x,hx,rfl⟩, hpos⟩ := orthant (T '' K) hc hv (by
    intro q hq
    obtain ⟨x,hx,hm⟩ := h s q hq
    exact ⟨_,⟨x,hx,rfl⟩,hm⟩)
  exact ⟨x,hx, Set.mem_iInter₂.mpr fun d hd => hpos ⟨d,hd⟩⟩

end PC311.Separation
