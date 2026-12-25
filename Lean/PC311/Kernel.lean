import PC311.Separation
import Mathlib.Tactic.Ring

/-! The converse in §5 of the handoff. Finite signed stakes are left
unnormalized. Scaling a deck by t scales its payoff by t². -/
noncomputable section
open Set
namespace PC311.Kernel
variable {G : Type} [Group G]

structure CardList (G : Type) where
  n : ℕ
  g : Fin n → G
  c : Fin n → ℚ

def quadratic {n : ℕ} (g : Fin n → G) (c : Fin n → ℝ) (z : G → ℝ) :=
  ∑ i, ∑ j, c i * c j * z ((g i)⁻¹ * g j)

theorem scale {n : ℕ} (g : Fin n → G) (c : Fin n → ℝ) (z : G → ℝ) (t : ℝ) :
    quadratic g (fun i => t * c i) z = t^2 * quadratic g c z := by
  simp only [quadratic, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def payoff (d : CardList G) := quadratic d.g (fun i => (d.c i : ℝ))

/-- Test all finite rational mixtures. The sign of the best payoff is
nonnegative iff some common bounded filling attains a nonnegative payoff. -/
def passes (K : Set (G → ℝ)) : Prop :=
  ∀ (s : Finset (CardList G)) (q : s → ℚ), (∀ d, 0 ≤ q d) →
     ∃ z ∈ K, 0 ≤ ∑ d : s, (q d : ℝ) * payoff d.val z

def positive (z : G → ℝ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℝ), 0 ≤ quadratic g c z

theorem passes_iff (K : Set (G → ℝ)) (hc : IsCompact K) (hv : Convex ℝ K) :
    passes K ↔ ∃ z ∈ K, positive z := by
  constructor
  · intro h
    have cont (d : CardList G) : Continuous (payoff d) := by
      unfold payoff quadratic
      fun_prop
    have aff (d : CardList G) (x y : G → ℝ) (a b : ℝ) (_ : a+b=1) :
        payoff d (a • x + b • y) = a * payoff d x + b * payoff d y := by
      simp only [payoff,quadratic,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨z,hz,hp⟩ := Separation.common K hc hv payoff cont aff h
    refine ⟨z,hz,?_⟩
    intro n g c
    refine (Separation.ratPi (Fin n)).induction_on
      (p := fun u => 0 ≤ quadratic g u z) c ?_ (fun q => hp ⟨n,g,q⟩)
    exact isClosed_le continuous_const (by unfold quadratic; fun_prop)
  · rintro ⟨z,hz,h⟩ s q hq
    exact ⟨z,hz,Finset.sum_nonneg fun d _ =>
      mul_nonneg (Rat.cast_nonneg.mpr (hq d)) (h _ _ _)⟩

/-- A short word fixes a singleton, an unobserved one allows the full interval. -/
def allowed (f : G → Option ℝ) (g : G) : Set ℝ :=
  match f g with
  | none => Icc (-1) 1
  | some r => {r}

def box (f : G → Option ℝ) := {z : G → ℝ | ∀ g, z g ∈ allowed f g}

omit [Group G] in
theorem box_compact (f : G → Option ℝ) : IsCompact (box f) := by
  apply isCompact_pi_infinite (s := allowed f)
  intro i
  unfold allowed
  split
  · exact isCompact_Icc
  · exact isCompact_singleton

omit [Group G] in
theorem box_convex (f : G → Option ℝ) : Convex ℝ (box f) := by
  have hc (g : G) : Convex ℝ (allowed f g) := by
    unfold allowed
    split
    · exact convex_Icc _ _
    · exact convex_singleton _
  exact fun _ hx _ hy _ _ ha hb hab g => hc g (hx g) (hy g) ha hb hab

def sym (z : G → ℝ) (g : G) : ℝ := (z g + z g⁻¹) / 2

theorem sym_quad {n : ℕ} (g : Fin n → G) (c : Fin n → ℝ) (z : G → ℝ) :
    quadratic g c (sym z) = quadratic g c z := by
  have h : (∑ i, ∑ j, c i * c j * z ((g j)⁻¹ * g i)) = quadratic g c z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc
    _ = (quadratic g c z + ∑ i, ∑ j, c i * c j * z ((g j)⁻¹ * g i)) / 2 := by
      simp only [quadratic,sym,mul_inv_rev,inv_inv,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]; ring

/-- A single normalized real symmetric positive-definite function extending all
observable values, simultaneously for unbounded word lengths. -/
theorem rational_tests_iff_kernel (f : G → Option ℝ) (hid : f 1 = some 1)
    (hi : ∀ g, f g⁻¹ = f g) :
    passes (box f) ↔ ∃ z ∈ box f, z 1 = 1 ∧ (∀ g, z g⁻¹ = z g) ∧ positive z := by
  rw [passes_iff _ (box_compact f) (box_convex f)]
  constructor
  · rintro ⟨z,hz,hp⟩
    have hz' : (fun g => z g⁻¹) ∈ box f := by
      intro g
      simpa only [allowed,hi] using hz g⁻¹
    have he : sym z = (1/2 : ℝ) • z + (1/2 : ℝ) • (fun g => z g⁻¹) := by
      ext g
      simp only [sym,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have h1 : z 1 = 1 := by simpa [allowed,hid] using hz 1
    refine ⟨sym z,?_,?_,?_,?_⟩
    · rw [he]
      exact box_convex f hz hz' (by norm_num) (by norm_num) (by norm_num)
    · simp [sym,h1]
    · intro g
      simp only [sym,inv_inv,add_comm]
    · intro n g c
      rw [sym_quad]
      exact hp _ _ _
  · rintro ⟨z,hz,_,_,hp⟩
    exact ⟨z,hz,hp⟩

end PC311.Kernel