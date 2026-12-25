import PC311.Projection
import Mathlib.GroupTheory.CoprodI
import Mathlib.Data.ZMod.Basic

/-! Walsh masks for any finite bit length. Encode and decode are proved
on arbitrary real inner product spaces. No dimension assumption. -/
noncomputable section
open scoped InnerProductSpace
open PC311.Projection
namespace PC311.Walsh

structure Code (A : Type) [CommGroup A] where
  χ : A → A → ℝ
  one : ∀ a, χ a 1 = 1
  mul : ∀ a u v, χ a (u*v) = χ a u * χ a v
  symm : ∀ a u, χ a u = χ u a
  inv : ∀ u : A, u⁻¹ = u
  sep : ∀ a : A, a ≠ 1 → ∃ u, χ a u ≠ 1

variable {A B : Type} [CommGroup A] [CommGroup B]

def prod (C : Code A) (D : Code B) : Code (A × B) where
  χ a u := C.χ a.1 u.1 * D.χ a.2 u.2
  one a := by simp [C.one,D.one]
  mul a u v := by simp only [Prod.fst_mul,Prod.snd_mul,C.mul,D.mul]; ring
  symm a u := by rw [C.symm,D.symm]
  inv u := Prod.ext (C.inv _) (D.inv _)
  sep a ha := by
    by_cases h : a.1 = 1
    · obtain ⟨u,hu⟩ := D.sep a.2 (fun h' => ha (Prod.ext h h'))
      exact ⟨(1,u), by simpa [C.one] using hu⟩
    · obtain ⟨u,hu⟩ := C.sep a.1 h
      exact ⟨(u,1), by simpa [D.one] using hu⟩

abbrev Bit := Multiplicative (ZMod 2)

def bitSign (a u : Bit) : ℝ := if a = 1 ∨ u = 1 then 1 else -1

def bitCode : Code Bit where
  χ := bitSign
  one a := by simp [bitSign]
  mul a u v := by
    have cases' : ∀ t : Bit, t = 1 ∨ t = Multiplicative.ofAdd 1 := by decide +kernel
    rcases cases' a with rfl|rfl <;> rcases cases' u with rfl|rfl <;>
      rcases cases' v with rfl|rfl <;>
      norm_num [bitSign, show (Multiplicative.ofAdd 1 : Bit) ≠ 1 by decide,
        show (Multiplicative.ofAdd 1 : Bit) * Multiplicative.ofAdd 1 = 1 by decide]
  symm a u := by simp [bitSign,or_comm]
  inv := by decide +kernel
  sep a ha := ⟨a, by norm_num [bitSign,ha]⟩

def trivialCode : Code Unit where
  χ _ _ := 1
  one _ := rfl
  mul _ _ _ := (one_mul _).symm
  symm _ _ := rfl
  inv _ := rfl
  sep _ h := (h (Subsingleton.elim _ _)).elim

/-- Iterating prod with bitCode gives the character table of bit strings. -/
structure Alphabet where
  Answer : Type
  [grp : CommGroup Answer]
  [fin : Fintype Answer]
  code : Code Answer

attribute [instance] Alphabet.grp Alphabet.fin

def bits : ℕ → Alphabet
  | 0 => { Answer := Unit, code := trivialCode }
  | k+1 => { Answer := Bit × (bits k).Answer, code := prod bitCode (bits k).code }

variable (C : Code A) [Fintype A]

omit [Fintype A] in
lemma left (a b : A) : (Equiv.mulLeft a) b = a*b := rfl

theorem orth (a : A) [DecidableEq A] :
    ∑ u, C.χ a u = if a = 1 then (Fintype.card A : ℝ) else 0 := by
  split
  · rename_i h
    subst a
    simp [show ∀ u, C.χ 1 u = 1 from fun u => (C.symm _ _).trans (C.one u)]
  · rename_i h
    obtain ⟨b,hb⟩ := C.sep a h
    have eq := Equiv.sum_comp (Equiv.mulLeft b) (C.χ a)
    simp only [left,C.mul,← Finset.mul_sum] at eq
    exact (mul_eq_zero.mp (show (C.χ a b - 1) * ∑ u, C.χ a u = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr hb)

theorem orth₂ (a b : A) [DecidableEq A] :
    ∑ u, C.χ a u * C.χ b u = if a = b then (Fintype.card A : ℝ) else 0 := by
  have hh (u : A) : C.χ a u * C.χ b u = C.χ (a*b) u := by
    rw [C.symm (a*b), C.mul, C.symm u a, C.symm u b]
  simp_rw [hh,orth]
  simp only [mul_eq_one_iff_eq_inv,C.inv]

omit [Fintype A] in
theorem Code.sq (a u : A) : C.χ a u * C.χ a u = 1 := by
  rw [← C.mul,show u*u = 1 by exact (mul_eq_one_iff_eq_inv.mpr (C.inv u).symm),C.one]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def signed (P : Resolution E A) (u : A) : E →ₗ[ℝ] E := ∑ a, C.χ a u • P.P a

theorem signed_apply (P : Resolution E A) (u : A) (x : E) :
    signed C P u x = ∑ a, C.χ a u • P.P a x := by
  simp [signed, LinearMap.sum_apply]

theorem component (P : Resolution E A) (u a : A) (x : E) :
    P.P a (signed C P u x) = C.χ a u • P.P a x := by
  rw [signed_apply,map_sum,Finset.sum_eq_single a]
  · rw [map_smul,P.idempotent]
  · intro b _ h
    rw [map_smul,P.disjoint h.symm,smul_zero]
  · simp

def encode (P : Resolution E A) : A →* (E →ₗᵢ[ℝ] E) where
  toFun u :=
    { signed C P u with
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← P.parseval,← P.parseval x]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [component,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,pow_two,C.sq,one_mul] }
  map_one' := by
    ext x
    change signed C P 1 x = x
    simp [signed_apply,C.one,P.total]
  map_mul' u v := by
    ext x
    change signed C P (u*v) x = signed C P u (signed C P v x)
    rw [signed_apply,signed_apply]
    simp only [component,C.mul,mul_smul]

variable (U : A →* (E →ₗᵢ[ℝ] E))

def proj (a : A) : E →ₗ[ℝ] E :=
  (Fintype.card A : ℝ)⁻¹ • ∑ u, C.χ a u • (U u).toLinearMap

theorem proj_apply (a : A) (x : E) :
    proj C U a x = (Fintype.card A : ℝ)⁻¹ • ∑ u, C.χ a u • U u x := by
  simp [proj,LinearMap.sum_apply]

theorem eigen (a v : A) (x : E) :
    U v (proj C U a x) = C.χ a v • proj C U a x := by
  rw [proj_apply,map_smul,map_sum,smul_comm (C.χ a v)]
  congr 1
  rw [Finset.smul_sum,← Equiv.sum_comp (Equiv.mulLeft v) (fun i => C.χ a v • C.χ a i • U i x)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [left,map_smul,C.mul,smul_smul,← mul_assoc,C.sq,
    one_mul,map_mul,LinearIsometry.coe_mul,Function.comp_apply]

theorem self (a : A) (x y : E) :
    ⟪proj C U a x, y⟫_ℝ = ⟪x, proj C U a y⟫_ℝ := by
  simp only [proj_apply,real_inner_smul_left,real_inner_smul_right,sum_inner,inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have hh : U u (U u y) = y := by
    change (U u * U u) y = y
    rw [← map_mul,mul_eq_one_iff_eq_inv.mpr (C.inv u).symm,map_one]
    rfl
  rw [← (U u).inner_map_map x (U u y), hh]

def decode : Resolution E A where
  P := proj C U
  symmetric := self C U
  disjoint := by
    classical
    intro a b hab x
    rw [proj_apply]
    simp only [eigen,smul_smul,← Finset.sum_smul,orth₂, if_neg hab,zero_smul,smul_zero]
  total := by
    classical
    intro x
    simp only [proj_apply,← Finset.smul_sum]
    rw [Finset.sum_comm]
    have h (u : A) : ∑ a, C.χ a u = if u = 1 then (Fintype.card A : ℝ) else 0 := by
      simp_rw [fun a => C.symm a u,orth]
    simp_rw [← Finset.sum_smul,h]
    have hc : (Fintype.card A : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp [ite_smul,← mul_smul,inv_mul_cancel₀ hc]

theorem encode_decode (u : A) (x : E) : encode C (decode C U) u x = U u x := by
  change signed C (decode C U) u x = _
  rw [signed_apply]
  conv_rhs => rw [← (decode C U).total x,map_sum]
  exact Finset.sum_congr rfl fun a _ => (eigen C U a u x).symm

end PC311.Walsh