import PC311.Deck
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Classical finite stopping and coherent two-arm readout, report §7. -/
noncomputable section
namespace PC311.Detector

/-- The record includes the questions actually asked. Adaptivity and private
randomness are absorbed into a common nonnegative weight for each terminal
click record. There is no bound on record length. -/
def click {I H : Type} (hist : H → List I) (w : H → ℝ) (p : I → ℝ) (h : H) :=
  w h * ((hist h).map p).prod

lemma prod_nn {I : Type} (p : I → ℝ) (h : ∀ i, 0 ≤ p i) (l : List I) :
    0 ≤ (l.map p).prod := by
  induction l with
  | nil => simp
  | cons i l ih => exact mul_nonneg (h i) ih

lemma prod_pos {I : Type} (p : I → ℝ) (h : ∀ i, 0 < p i) (l : List I) :
    0 < (l.map p).prod := by
  induction l with
  | nil => simp
  | cons i l ih => exact mul_pos (h i) ih

theorem product_bound {I : Type} (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (h : ∀ i, q i ≤ 5*p i) (l : List I) :
    (l.map q).prod ≤ (5:ℝ)^l.length * (l.map p).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    calc
      _ ≤ (5*p a) * (5^l.length * (l.map p).prod) :=
        mul_le_mul (h _) ih (prod_nn q hq l) (mul_nonneg (by norm_num) (hp _))
      _ = _ := by ring

theorem full_support_no_click {I H : Type} (hist : H → List I) (w : H → ℝ)
    (p q : I → ℝ) (hw : ∀ h, 0 ≤ w h) (hp : ∀ i, 0 < p i)
    (hzero : HasSum (click hist w p) 0) :
    HasSum (click hist w q) 0 := by
  have hpos (h : H) : 0 < ((hist h).map p).prod := prod_pos p hp _
  have hnn (h : H) : 0 ≤ click hist w p h := mul_nonneg (hw h) (hpos h).le
  have hz (h : H) : w h = 0 := by
    have hl : click hist w p h ≤ 0 := by
      simpa only [Finset.sum_singleton] using sum_le_hasSum ({h} : Finset H) (fun i _ => hnn i) hzero
    exact (mul_eq_zero.mp (le_antisymm hl (hnn h))).resolve_right (hpos h).ne'
  have hh : click hist w q = fun _ => 0 := funext fun i => by simp [click,hz]
  rw [hh]
  exact hasSum_zero

abbrev Cell := Bool × Bool × Bool × Bool

def corr (x y : Bool) : ℝ := if y then (if x then -4/5 else 4/5) else 3/5

def zeroBox (i : Cell) : ℝ :=
  (1 + (if i.2.2.1 = i.2.2.2 then 1 else -1) * corr i.1 i.2.1) / 4

def white (_ : Cell) : ℝ := 1/4

def E (p : Cell → ℝ) (x y : Bool) :=
  p (x,y,false,false) + p (x,y,true,true) - p (x,y,false,true) - p (x,y,true,false)

def bias (p : Cell → ℝ) :=
  (50 - 5*(3*E p false false+4*E p false true+3*E p true false-4*E p true true))/144

theorem full (i : Cell) : 1/20 ≤ zeroBox i := by
  rcases i with ⟨x,y,a,b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> norm_num [zeroBox,corr]

theorem zeroPoint : bias zeroBox = 0 := by norm_num [bias,E,zeroBox,corr]
theorem whitePoint : bias white = 25/72 := by norm_num [bias,E,white]

theorem no_exact_detector {H : Type} (hist : H → List Cell) (w : H → ℝ)
    (hw : ∀ h, 0 ≤ w h) :
    ¬ (HasSum (click hist w zeroBox) (bias zeroBox) ∧
       HasSum (click hist w white) (bias white)) := by
  rw [zeroPoint,whitePoint]
  rintro ⟨h,k⟩
  have h0 := full_support_no_click hist w zeroBox white hw
    (fun i => lt_of_lt_of_le (by norm_num) (full i)) h
  have := h0.unique k
  norm_num at this

/-- Last step in the three-point lower bound. 4/3 is already larger than
the likelihood multiplier needed in the text. -/
theorem three_point {x a b c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (h : b^2 ≤ (4/3)*a*c) :
    x/5 ≤ |a| ∨ x/5 ≤ |b-x| ∨ x/5 ≤ |c-2*x| := by
  by_contra! hbad
  obtain ⟨ha',hb',hc'⟩ := hbad
  have hm := mul_le_mul (abs_lt.mp ha').2.le
    (show c ≤ 11*x/5 by linarith [(abs_lt.mp hc').2]) hc (by positivity)
  have hn : (4*x/5)^2 ≤ b^2 := pow_le_pow_left₀ (by positivity)
    (by linarith [(abs_lt.mp hb').1]) _
  nlinarith [sq_pos_of_pos hx]

section Coherent
open PC311.Deck
variable {D R W E : Type*} [Fintype D] [Fintype R] [Fintype W] [DecidableEq W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

def totalLong (G : Game D R W) := ∑ w ∈ G.long, |coeff G w|

def port (G : Game D R W) (v : D → R → E) (Z : E) (u : W → E) :=
  (energy G v + ∑ w ∈ G.long, 2 * |coeff G w| *
    ‖(1/2 : ℝ) • (Z - majority (coeff G w) • u w)‖^2)/(1+2*totalLong G)

theorem coherent_probability (G : Game D R W)
    (q : W → ℝ) (v : D → R → E) (Z : E) (u : W → E)
    (hZ : ‖Z‖ = 1) (hu : ∀ w ∈ G.long, ‖u w‖ = 1)
    (hpair : ∀ x, gram v x = ⟪Z, u (word G x)⟫_ℝ)
    (hshort : ∀ w, w ∉ G.long → q w = ⟪Z, u w⟫_ℝ) :
    port G v Z u = (2*win G q-1)/(1+2*totalLong G) := by
  rw [mean_square_identity G q v Z u hZ hu hpair hshort, H, correction_all,Finset.mul_sum,port]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  ring
end Coherent
end PC311.Detector