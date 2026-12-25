import PC311.GNS
import PC311.Walsh

/-! Bipartite Bell equivalence. The word group is the direct product
of two free products. Inputs and both padded answer types may differ. -/
noncomputable section
open scoped InnerProductSpace
open PC311.Projection PC311.Walsh
namespace PC311.Bell

variable {X Y A B : Type} [CommGroup A] [CommGroup B] [Fintype A] [Fintype B]

abbrev Words (X A : Type) [CommGroup A] := Monoid.CoprodI (fun _ : X => A)
abbrev GroupAB (X Y A B : Type) [CommGroup A] [CommGroup B] :=
  Words X A × Words Y B
abbrev Table (X Y A B : Type) := X → Y → A → B → ℝ

def letter (x : X) : A →* Words X A := Monoid.CoprodI.of (M := fun _ : X => A) (i := x)

def transform (C : Code A) (p : A → ℝ) (u : A) := ∑ a, C.χ a u * p a

theorem recover (C : Code A) (p : A → ℝ) (a : A) :
    ∑ u, C.χ a u * transform C p u = Fintype.card A * p a := by
  classical
  simp only [transform,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,orth₂]
  simp [ite_mul]

theorem injective (C : Code A) : Function.Injective (transform C) := by
  intro p q h
  funext a
  exact mul_left_cancel₀ (show (Fintype.card A : ℝ) ≠ 0 from
    (Nat.cast_pos.mpr Fintype.card_pos).ne') (by rw [← recover C,← recover C q,h])

def mask (C : Code A) (D : Code B) (p : A → B → ℝ) (u : A) (v : B) :=
  transform C (fun a => transform D (p a) v) u

theorem mask_injective (C : Code A) (D : Code B) : Function.Injective (mask C D) := by
  intro p q h
  funext a
  apply injective D
  funext v
  have hh : (fun a => transform D (p a) v) = fun a => transform D (q a) v :=
    injective C (funext fun u => congrFun (congrFun h u) v)
  exact congrFun hh a

/-- Real projective formulation of the commuting-operator model. -/
structure Realization (p : Table X Y A B) where
  H : Type
  [group : NormedAddCommGroup H]
  [space : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  z : H
  unit : ‖z‖ = 1
  P : X → Resolution H A
  Q : Y → Resolution H B
  commute : ∀ x y a b t, (P x).P a ((Q y).P b t) = (Q y).P b ((P x).P a t)
  joint : ∀ x y a b, p x y a b = ⟪z,(P x).P a ((Q y).P b z)⟫_ℝ

attribute [instance] Realization.group Realization.space Realization.complete

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mask_inner (C : Code A) (D : Code B) (P : Resolution E A) (Q : Resolution E B)
    (z : E) (u : A) (v : B) :
    mask C D (fun a b => ⟪z,P.P a (Q.P b z)⟫_ℝ) u v =
    ⟪z,encode C P u (encode D Q v z)⟫_ℝ := by
  change _ = ⟪z,signed C P u (signed D Q v z)⟫_ℝ
  simp only [mask,transform,signed_apply,map_sum,map_smul,inner_sum,real_inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem encode_commute (C : Code A) (D : Code B) (P : Resolution E A) (Q : Resolution E B)
    (h : ∀ a b t, P.P a (Q.P b t) = Q.P b (P.P a t)) (u : A) (v : B) :
    Commute (encode C P u) (encode D Q v) := by
  apply LinearIsometry.ext
  intro t
  change signed C P u (signed D Q v t) = signed D Q v (signed C P u t)
  simp only [signed_apply,map_sum,map_smul,Finset.smul_sum,h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem decode_commute (C : Code A) (D : Code B)
    (U : A →* (E →ₗᵢ[ℝ] E)) (V : B →* (E →ₗᵢ[ℝ] E))
    (h : ∀ u v t, U u (V v t) = V v (U u t)) (a : A) (b : B) (t : E) :
    (decode C U).P a ((decode D V).P b t) = (decode D V).P b ((decode C U).P a t) := by
  change proj C U a (proj D V b t) = proj D V b (proj C U a t)
  simp only [proj_apply,map_sum,map_smul,Finset.smul_sum,h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [smul_smul,mul_assoc,mul_left_comm,mul_comm]

variable (C : Code A) (D : Code B) (p : Table X Y A B)

/-- Fillings on all words. A missing side has the identity mask. -/
def fits (z : GroupAB X Y A B → ℝ) : Prop :=
  ∀ x y u v, z (letter x u,letter y v) = mask C D (p x y) u v

def allowed : Set (GroupAB X Y A B → ℝ) :=
  {z | (∀ g, z g ∈ Set.Icc (-1 : ℝ) 1) ∧ z 1 = 1 ∧ fits C D p z}

theorem compact_allowed : IsCompact (allowed C D p) := by
  have box : IsCompact {z : GroupAB X Y A B → ℝ | ∀ g, z g ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ => Set.Icc (-1 : ℝ) 1) (fun _ => isCompact_Icc)
  have hc : IsClosed {z : GroupAB X Y A B → ℝ | fits C D p z} := by
    simp only [fits,Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  exact box.inter_right ((isClosed_eq (continuous_apply _) continuous_const).inter hc)

theorem convex_allowed : Convex ℝ (allowed C D p) := by
  intro z hz w hw a b ha hb hab
  refine ⟨fun g => convex_Icc _ _ (hz.1 g) (hw.1 g) ha hb hab,?_,?_⟩
  · simp [hz.2.1,hw.2.1,hab]
  · intro x y u v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz.2.2 x y u v,hw.2.2 x y u v,
      ← add_mul,hab,one_mul]

theorem getModel (ht : Kernel.passes (allowed C D p)) :
    ∃ m : GNS.Model (GroupAB X Y A B), fits C D p m.expect := by
  obtain ⟨z,hz,hp⟩ :=
    (Kernel.passes_iff _ (compact_allowed C D p) (convex_allowed C D p)).mp ht
  have h1 : Kernel.sym z 1 = 1 := by simp [Kernel.sym,hz.2.1]
  have hi (g) : Kernel.sym z g⁻¹ = Kernel.sym z g := by simp [Kernel.sym,add_comm]
  have hpos : Kernel.positive (Kernel.sym z) := by
    intro n g c
    rw [Kernel.sym_quad]
    exact hp _ _ _
  obtain ⟨m,hm⟩ := GNS.reconstruct _ h1 hi hpos
  refine ⟨m,?_⟩
  rw [hm]
  intro x y u v
  have hi' : ((letter x u,letter y v) : GroupAB X Y A B)⁻¹ = (letter x u,letter y v) :=
    Prod.ext (by change (letter x u)⁻¹ = _; rw [← map_inv,C.inv])
      (by change (letter y v)⁻¹ = _; rw [← map_inv,D.inv])
  rw [Kernel.sym,hi',hz.2.2 x y u v]
  ring

theorem reconstruct (ht : Kernel.passes (allowed C D p)) : Nonempty (Realization p) := by
  obtain ⟨m,h⟩ := getModel C D p ht
  let U (x : X) : A →* (m.H →ₗᵢ[ℝ] m.H) :=
    { toFun := fun u => m.U (letter x u,1)
      map_one' := by
        ext t
        rw [map_one]
        exact m.one t
      map_mul' := by
        intro u v
        ext t
        rw [map_mul]
        simpa only [Prod.mk_mul_mk,one_mul] using m.mul (letter x u,1) (letter x v,1) t }
  let V (y : Y) : B →* (m.H →ₗᵢ[ℝ] m.H) :=
    { toFun := fun v => m.U (1,letter y v)
      map_one' := by
        ext t
        rw [map_one]
        exact m.one t
      map_mul' := by
        intro u v
        ext t
        rw [map_mul]
        simpa only [Prod.mk_mul_mk,one_mul] using m.mul (1,letter y u) (1,letter y v) t }
  have uv (x y u v t) : U x u (V y v t) = m.U (letter x u,letter y v) t := by
    change m.U (letter x u,1) (m.U (1,letter y v) t) = _
    rw [← m.mul,Prod.mk_mul_mk,mul_one,one_mul]
  have hc (x y u v t) : U x u (V y v t) = V y v (U x u t) := by
    rw [uv]
    change _ = m.U (1,letter y v) (m.U (letter x u,1) t)
    rw [← m.mul,Prod.mk_mul_mk,one_mul,mul_one]
  refine ⟨{ H := m.H, z := m.ψ, unit := m.unit, P := fun x => decode C (U x),
            Q := fun y => decode D (V y), commute := fun x y =>
              decode_commute C D (U x) (V y) (hc x y), joint := ?_ }⟩
  intro x y
  suffices p x y = (fun a b => ⟪m.ψ,(decode C (U x)).P a ((decode D (V y)).P b m.ψ)⟫_ℝ) by
    rw [this]
    exact fun _ _ => rfl
  apply mask_injective C D
  funext u v
  rw [mask_inner,encode_decode,encode_decode,uv]
  exact (h x y u v).symm

omit [Fintype A] [Fintype B] in
/-- Commutation extends first in one free product and then in the other. -/
theorem lifted_commute {N : Type} [Monoid N]
    (U : X → A →* N) (V : Y → B →* N)
    (hc : ∀ x y u v, Commute (U x u) (V y v)) (a : Words X A) (b : Words Y B) :
    Commute (Monoid.CoprodI.lift (M := fun _ : X => A) U a)
      (Monoid.CoprodI.lift (M := fun _ : Y => B) V b) := by
  induction a using Monoid.CoprodI.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | mul _ _ h k => rw [map_mul]; exact h.mul_left k
  | of x u =>
    rw [Monoid.CoprodI.lift_of]
    induction b using Monoid.CoprodI.induction_on with
    | one => rw [map_one]; exact Commute.one_right _
    | mul _ _ h k => rw [map_mul]; exact h.mul_right k
    | of y v => rw [Monoid.CoprodI.lift_of]; exact hc x y u v

theorem forward (r : Realization p) : Kernel.passes (allowed C D p) := by
  let U := fun x => encode C (r.P x)
  let V := fun y => encode D (r.Q y)
  let F : Words X A →* (r.H →ₗᵢ[ℝ] r.H) :=
    Monoid.CoprodI.lift (M := fun _ : X => A) U
  let K : Words Y B →* (r.H →ₗᵢ[ℝ] r.H) :=
    Monoid.CoprodI.lift (M := fun _ : Y => B) V
  have hcomm (a b) : Commute (F a) (K b) := lifted_commute U V
    (fun x y => encode_commute C D (r.P x) (r.Q y) (r.commute x y)) a b
  let m : GNS.Model (GroupAB X Y A B) :=
    { H := r.H
      U := fun g => F g.1 * K g.2
      one := by
        intro t
        simp
      mul := by
        intro a b t
        change (F (a.1*b.1) * K (a.2*b.2)) t = ((F a.1 * K a.2) * (F b.1 * K b.2)) t
        rw [map_mul,map_mul,mul_assoc,mul_assoc,
          ← mul_assoc (F b.1), (hcomm b.1 a.2).eq,mul_assoc]
      ψ := r.z
      unit := r.unit }
  refine (Kernel.passes_iff _ (compact_allowed C D p) (convex_allowed C D p)).mpr
    ⟨m.expect,⟨?_,?_,?_⟩,m.positive⟩
  · intro g
    have h := abs_real_inner_le_norm m.ψ (m.U g m.ψ)
    rw [(m.U g).norm_map,m.unit,mul_one] at h
    exact abs_le.mp h
  · rw [GNS.Model.expect,m.one,real_inner_self_eq_norm_sq,m.unit,one_pow]
  · intro x y u v
    have he : p x y = fun a b => ⟪r.z,(r.P x).P a ((r.Q y).P b r.z)⟫_ℝ :=
      funext fun a => funext fun b => r.joint x y a b
    rw [he,mask_inner]
    change ⟪r.z,F (letter x u) (K (letter y v) r.z)⟫_ℝ = _
    simp only [F,K,letter,Monoid.CoprodI.lift_of,U,V]

/-- Arbitrary finite signed rational card lists and rational nonnegative stakes
characterize exactly the real commuting projective correlations. -/
theorem tests_iff_commuting :
    Kernel.passes (allowed C D p) ↔ Nonempty (Realization p) :=
  ⟨reconstruct C D p, fun ⟨r⟩ => forward C D p r⟩

end PC311.Bell