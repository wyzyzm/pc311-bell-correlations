import PC311.Kernel
import Mathlib.Analysis.InnerProductSpace.Completion

/-! From the invariant kernel to a representation on a complete real Hilbert space. -/
noncomputable section
open UniformSpace
open scoped InnerProductSpace
namespace PC311.GNS
variable {G : Type} [Group G]

abbrev V (G : Type) := G →₀ ℝ

def form (z : G → ℝ) : V G →ₗ[ℝ] V G →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun i => Finsupp.linearCombination ℝ fun j => z (i⁻¹ * j)

theorem form_apply (z : G → ℝ) (v w : V G) :
    form z v w = ∑ i ∈ v.support, ∑ j ∈ w.support, v i * w j * z (i⁻¹ * j) := by
  simp only [form,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul, Finset.mul_sum,mul_assoc]

theorem form_symm (z : G → ℝ) (hi : ∀ g, z g⁻¹ = z g) (v w : V G) :
    form z v w = form z w v := by
  rw [form_apply,form_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hi (j⁻¹ * i),mul_inv_rev,inv_inv,mul_comm (v j)]

theorem form_pos (z : G → ℝ) (hp : Kernel.positive z) (v : V G) : 0 ≤ form z v v := by
  let e := (Fintype.equivFin v.support).symm
  have eq (a : G → ℝ) : ∑ i, a (e i).val = ∑ g ∈ v.support, a g :=
    (e.sum_comp (fun i : v.support => a i.val)).trans (Finset.sum_finset_coe _ _)
  rw [form_apply, ← eq]
  refine le_of_eq_of_le rfl ?_
  have h := hp _ (fun i => (e i).val) (fun i => v (e i).val)
  unfold Kernel.quadratic at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ =>
    eq (fun j => v (e i).val * v j * z ((e i).val⁻¹ * j)))

def core (z : G → ℝ) (hi : ∀ g, z g⁻¹ = z g) (hp : Kernel.positive z) :
    PreInnerProductSpace.Core ℝ (V G) where
  inner := fun x y => form z x y
  conj_inner_symm x y := by simpa using form_symm z hi y x
  re_inner_nonneg := form_pos z hp
  add_left x y w := by rw [map_add,LinearMap.add_apply]
  smul_left x y r := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,
    starRingEnd_apply,star_trivial]

def shift (a : G) : V G →ₗ[ℝ] V G :=
  Finsupp.linearCombination ℝ fun i => Finsupp.single (a * i) 1

@[simp] theorem shift_single (a i : G) (c : ℝ) :
    shift a (Finsupp.single i c) = Finsupp.single (a*i) c := by
  simp [shift,Finsupp.smul_single]

@[simp] theorem form_single (z : G → ℝ) (i j : G) (c d : ℝ) :
    form z (Finsupp.single i c) (Finsupp.single j d) = c * d * z (i⁻¹ * j) := by
  simp [form,mul_assoc]

theorem shift_one (x : V G) : shift 1 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,h,k]
  | single i c => simp

theorem shift_mul (a b : G) (x : V G) : shift (a*b) x = shift a (shift b x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | single i c => simp [mul_assoc]

theorem invariant (z : G → ℝ) (a : G) (x y : V G) :
    form z (shift a x) (shift a y) = form z x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]
  | single i c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | single j d => simp [mul_assoc]

section Extension
variable {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

def extend (f : E →ₗᵢ[ℝ] E) : Completion E →ₗᵢ[ℝ] Completion E where
  toFun := Completion.map f
  map_add' x y := by
    refine Completion.induction_on₂ x y (isClosed_eq
      (Completion.continuous_map.comp (continuous_fst.add continuous_snd))
      ((Completion.continuous_map.comp continuous_fst).add
        (Completion.continuous_map.comp continuous_snd))) ?_
    intro u v
    simp only [← Completion.coe_add, Completion.map_coe f.isometry.uniformContinuous, map_add]
  map_smul' r x := by
    refine Completion.induction_on x (isClosed_eq
      (Completion.continuous_map.comp (continuous_const.smul continuous_id))
      (continuous_const.smul Completion.continuous_map)) ?_
    intro u
    simp only [RingHom.id_apply,← Completion.coe_smul,
      Completion.map_coe f.isometry.uniformContinuous,map_smul]
  norm_map' x := by
    refine Completion.induction_on x (isClosed_eq Completion.continuous_map.norm
      continuous_norm) ?_
    intro u
    change ‖Completion.map f (u : Completion E)‖ = ‖(u : Completion E)‖
    rw [Completion.map_coe f.isometry.uniformContinuous,Completion.norm_coe,
      Completion.norm_coe, f.norm_map]

@[simp] theorem extend_coe (f : E →ₗᵢ[ℝ] E) (x : E) :
    extend f (x : Completion E) = (f x : Completion E) :=
  Completion.map_coe f.isometry.uniformContinuous _
end Extension

structure Model (G : Type) [Group G] where
  H : Type
  [group : NormedAddCommGroup H]
  [space : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  U : G → H →ₗᵢ[ℝ] H
  one : ∀ x, U 1 x = x
  mul : ∀ a b x, U (a*b) x = U a (U b x)
  ψ : H
  unit : ‖ψ‖ = 1

attribute [instance] Model.group Model.space Model.complete

def Model.expect (m : Model G) (a : G) := ⟪m.ψ, m.U a m.ψ⟫_ℝ

set_option maxHeartbeats 1000000 in
theorem reconstruct (z : G → ℝ) (h1 : z 1 = 1) (hi : ∀ g, z g⁻¹ = z g)
    (hp : Kernel.positive z) : ∃ m : Model G, m.expect = z := by
  letI cd := core z hi hp
  letI : SeminormedAddCommGroup (V G) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : NormedSpace ℝ (V G) := InnerProductSpace.Core.toSeminormedSpace
  letI : InnerProductSpace ℝ (V G) :=
    { cd with
      norm_sq_eq_re_inner := fun x => by
        change Real.sqrt (form z x x) ^ 2 = form z x x
        exact Real.sq_sqrt (form_pos z hp x) }
  let u (a : G) : V G →ₗᵢ[ℝ] V G :=
    { shift a with
      norm_map' := by
        intro x
        change Real.sqrt (form z (shift a x) (shift a x)) = Real.sqrt (form z x x)
        rw [invariant] }
  let v : V G := Finsupp.single 1 1
  have hv : ‖(v : Completion (V G))‖ = 1 := by
    rw [Completion.norm_coe]
    change Real.sqrt (form z v v) = 1
    simp [v,h1]
  have hone (x : Completion (V G)) : extend (u 1) x = x := by
    refine Completion.induction_on x (isClosed_eq (extend (u 1)).continuous continuous_id) ?_
    intro w
    rw [extend_coe]
    exact congrArg (fun b : V G => (b : Completion (V G))) (shift_one w)
  have hmul (a b : G) (x : Completion (V G)) :
      extend (u (a*b)) x = extend (u a) (extend (u b) x) := by
    refine Completion.induction_on x (isClosed_eq (extend (u (a*b))).continuous
      ((extend (u a)).continuous.comp (extend (u b)).continuous)) ?_
    intro w
    rw [extend_coe,extend_coe,extend_coe]
    exact congrArg (fun t : V G => (t : Completion (V G))) (shift_mul a b w)
  refine ⟨{ H := Completion (V G), U := fun a => extend (u a), one := hone, mul := hmul, ψ := v, unit := hv },?_⟩
  funext a
  change ⟪(v : Completion (V G)), extend (u a) (v : Completion (V G))⟫_ℝ = z a
  rw [extend_coe,Completion.inner_coe]
  change form z v (shift a v) = z a
  simp [v]

theorem Model.gram (m : Model G) (a b : G) :
    ⟪m.U a m.ψ, m.U b m.ψ⟫_ℝ = m.expect (a⁻¹*b) := by
  unfold Model.expect
  rw [← (m.U a).inner_map_map m.ψ (m.U (a⁻¹*b) m.ψ),← m.mul,mul_inv_cancel_left]

theorem Model.positive (m : Model G) : Kernel.positive m.expect := by
  intro n g c
  have h : Kernel.quadratic g c m.expect = ‖∑ i, c i • m.U (g i) m.ψ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [sum_inner]
    simp only [Kernel.quadratic,inner_sum,real_inner_smul_left,
      real_inner_smul_right,m.gram,mul_assoc,mul_left_comm]
  rw [h]
  exact sq_nonneg _

theorem rational_tests_iff_representation (f : G → Option ℝ)
    (hid : f 1 = some 1) (hi : ∀ g, f g⁻¹ = f g) :
    Kernel.passes (Kernel.box f) ↔ ∃ m : Model G, m.expect ∈ Kernel.box f := by
  constructor
  · intro ht
    obtain ⟨z,hz,h1,hz',hp⟩ := (Kernel.rational_tests_iff_kernel f hid hi).mp ht
    obtain ⟨m,hm⟩ := reconstruct z h1 hz' hp
    exact ⟨m,hm.symm ▸ hz⟩
  · rintro ⟨m,hm⟩
    exact (Kernel.passes_iff _ (Kernel.box_compact f) (Kernel.box_convex f)).mpr
      ⟨_,hm,m.positive⟩

end PC311.GNS