import PC311.Swaps
import PC311.Deck
import PC311.Projection

/-! Finite supplement, Eq. (4). The reduction witness records individual
audited crossings and exact identities. No bound on the *result* of the
reduction is a field of the witness. -/
noncomputable section
open scoped InnerProductSpace
namespace PC311.Transfer
open Swaps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M J : ℕ} {ε : ℝ} {z : E}

def ofResolution {n : ℕ} (A : Projection.Resolution E (Fin n)) : Setting E where
  n := n
  P := A.P
  total := A.total
  orth := fun _ _ h => A.orthogonal h

theorem sameAudit {n m : ℕ} (A : Projection.Resolution E (Fin n))
    (B : Projection.Resolution E (Fin m)) (x : E) :
    energy (ofResolution A) (ofResolution B) x = A.D B x := rfl

/-- A checked derivation of a reduction to a relative word. Both orientations
of a crossing are allowed by taking the corresponding directed audit. -/
inductive Reduction (M J : ℕ) (ε : ℝ) (z : E) :
    List (Gate E) → List (Gate E) → ℕ → Prop
  | exactStep {u v} (eq : word u = word v) : Reduction M J ε z u v 0
  | cross (A B : Gate E) (u w : List (Gate E))
      (a : A.n ≤ M) (b : B.n ≤ M) (size : ∀ g ∈ w, g.n ≤ M)
      (depth : w.length ≤ 2 * J - 2)
      (audit : historyEnergy A.toSetting B.toSetting w z ≤ ε ^ 2) :
      Reduction M J ε z (u ++ A :: B :: w) (u ++ B :: A :: w) 1
  | trans {u v w i j} : Reduction M J ε z u v i → Reduction M J ε z v w j →
      Reduction M J ε z u w (i + j)

theorem Reduction.bound {u v : List (Gate E)} {n : ℕ}
    (r : Reduction M J ε z u v n) (hM : 1 ≤ M) (he : 0 ≤ ε) :
    ‖word u z - word v z‖ ≤ (n : ℝ) * crossingCost M J ε := by
  induction r with
  | exactStep eq => simp [eq]
  | cross A B u w a b size depth audit =>
    simpa using swap_uniform_le A B a b hM u w size z depth he audit
  | @trans u v w i j _ _ hu hv =>
    rw [Nat.cast_add,add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (word v z) _).trans (add_le_add hu hv)

theorem Reduction.pair {u v w : List (Gate E)} {n : ℕ}
    (r : Reduction M J ε z (u.reverse ++ v) w n) (hM : 1 ≤ M)
    (he : 0 ≤ ε) (hz : ‖z‖ = 1) :
    |⟪word u z,word v z⟫_ℝ - ⟪z,word w z⟫_ℝ| ≤ (n : ℝ) * crossingCost M J ε := by
  rw [word_reverse,← word_append,← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hz,one_mul]
  exact r.bound hM he

variable {D R W : Type*} [Fintype D] [Fintype R] [DecidableEq W] [Fintype W]
variable (G : Deck.Game D R W)

def average (n : Deck.Draw D R → ℕ) : ℝ := ∑ x, Deck.mass G x * n x

def constant (M J : ℕ) (nbar : ℝ) :=
  (M : ℝ) * (1 + 2 * nbar * (M : ℝ) ^ (J-1))

theorem finite_bound (q : W → ℝ) (card : D → R → List (Gate E))
    (rel : W → List (Gate E)) (n : Deck.Draw D R → ℕ)
    (hM : 1 ≤ M) (he : 0 ≤ ε) (hz : ‖z‖ = 1)
    (steps : ∀ x : Deck.Draw D R, Reduction M J ε z
      ((card x.1 x.2.1).reverse ++ card x.1 x.2.2) (rel (Deck.word G x)) (n x))
    (short : ∀ w, w ∉ G.long → ∃ A B : Gate E, A.n ≤ M ∧ B.n ≤ M ∧
      word (rel w) z = A.R (B.R z) ∧ q w = shortScore A B z ∧
      energy A.toSetting B.toSetting z ≤ ε^2) :
    |2 * Deck.win G q - 1 - Deck.H G (fun d i => word (card d i) z)
      z (fun w => word (rel w) z)| ≤ constant M J (average G n) * ε := by
  let U := fun w => word (rel w) z
  let V := fun d i => word (card d i) z
  have hb (w : W) : |Deck.response G q z U w - ⟪z,U w⟫_ℝ| ≤ (M : ℝ) * ε := by
    unfold Deck.response
    split
    · rw [sub_self,abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) he
    · rename_i h
      obtain ⟨A,B,ha,hb,hw,hq,check⟩ := short w h
      rw [abs_sub_comm,hq,show U w = _ from hw]
      exact short_error_le A B ha hb z hz he check
  rw [Deck.residual G q V z U hz (fun w _ => (word_norm (rel w) z).trans hz)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, Deck.mass G x * ((M : ℝ) * ε + (n x : ℝ) * crossingCost M J ε) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul,Deck.abs_signedMass]
      apply mul_le_mul_of_nonneg_left _ (Deck.mass_nonneg G x)
      refine (abs_sub_le _ ⟪z,U (Deck.word G x)⟫_ℝ _).trans (add_le_add (hb _) ?_)
      rw [abs_sub_comm]
      exact (steps x).pair hM he hz
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,
        Deck.mass_sum,average,constant,crossingCost]
      ring

/-- The audit distribution is obtained by normalizing the marked mass.
A negative Bell bias produces a positive finite score gap. -/
theorem strict_gap {B C H e t γ ε : ℝ} (hB : 0 < B) (hH : 0 ≤ H)
    (early : |(1-2*B*e)-H| ≤ C*ε) (late : 1-2*B*t = -γ)
    (small : C*ε < γ) : e < t := by
  have h := (abs_le.mp early).1
  apply lt_of_mul_lt_mul_left _ hB.le
  linarith

end PC311.Transfer
