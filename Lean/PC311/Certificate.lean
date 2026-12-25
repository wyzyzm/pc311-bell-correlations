import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Exact finite certificates for PC-311

The input data below are the record assignment from `coins.csv`, the words and
signed multiplicities from `cert.json`, and the eight probabilities in §6.3 of
`finite.md`. The integer weights in `audit.csv` are *outputs* of the computation.
Bits are numbered from zero (`false` first). A table takes arguments x, y, i, j.
-/

namespace PC311.Certificate

abbrev Bit := Bool
abbrev Table := Bit → Bit → Bit → Bit → Rat
abbrev Point := Fin 16
abbrev Pairing := Point → Point

def sum2 {α : Type} [Add α] (g : Bit → α) : α := g false + g true

def cells {α : Type} (g : Bit → Bit → α) : List α :=
  [g false false, g false true, g true false, g true true]

def rows {α : Type} (g : Bit → Bit → Bit → Bit → α) : List (List α) :=
  cells fun x y => cells (g x y)

/-! ## Four coins (§1) -/

/-- The four bits of a record, in order from most to least significant,
encode the signs of the four coins (+1 is one). The index is 8[c=-1]+4t+k. -/
def record (r : Point) : Point :=
  match r.val with
  | 0 => 13 | 1 => 12 | 2 => 11 | 3 => 10
  | 4 => 15 | 5 => 7  | 6 => 1  | 7 => 9
  | 8 => 8  | 9 => 5  | 10 => 4 | 11 => 3
  | 12 => 14 | 13 => 6 | 14 => 0 | _ => 2

def points : List Point := List.finRange 16

def indexOfRecord (u : Point) : Point :=
  (points.find? fun r => record r == u).getD 0

theorem record_inverse : ∀ r : Point,
    record (indexOfRecord r) = r ∧ indexOfRecord (record r) = r := by decide +kernel

theorem records_once (u : Point) : ∃! r : Point, record r = u := by
  refine ⟨indexOfRecord u, (record_inverse u).1, fun s hs => ?_⟩
  rw [← hs, (record_inverse s).2]

def coin (u : Point) (place : Nat) : Int :=
  if u.val / place % 2 = 1 then 1 else -1

def target (r : Point) : Int :=
  let u := record r
  coin u 8 + coin u 4 + coin u 2

def squares (h : Point → Int) : Int :=
  (points.map fun r => h r * h r).sum

theorem target_values : points.map target =
    [1, 1, 1, 1, 3, 1, -3, -1, -1, -1, -1, -1, 3, 1, -3, -1] := by
  decide +kernel

theorem target_moments :
    ((points.map target).sum : Rat) / 16 = 0 ∧
    (squares target : Rat) / 16 = 3 := by decide +kernel

def label (c t k : Nat) : Point :=
  ⟨(8 * c + 4 * t + k % 4) % 16, Nat.mod_lt _ (by decide)⟩

def alice (x : Bit) (r : Point) : Point :=
  label (r.val / 8) (1 - r.val / 4 % 2) (x.toNat + 4 - r.val % 4)

def bob (y : Bit) (r : Point) : Point :=
  let t := r.val / 4 % 2
  label (r.val / 8) (1 - t) (r.val % 4 + if t = 0 then y.toNat else 4 - y.toNat)

theorem pairings : ∀ (x : Bit) (r : Point),
    alice x (alice x r) = r ∧ alice x r ≠ r ∧
    bob x (bob x r) = r ∧ bob x r ≠ r := by decide +kernel

theorem commute : ∀ (x y : Bit) (r : Point),
    alice x (bob y r) = bob y (alice x r) := by decide +kernel

/-- First the pair mean, then the residual. -/
def split (p : Pairing) (i : Bit) (h : Point → Rat) (r : Point) : Rat :=
  (if i then h r - h (p r) else h r + h (p r)) / 2

private theorem return_zero (p q : Pairing)
    (hp : ∀ r, p (p r) = r) (hc : ∀ r, p (q r) = q (p r))
    (i j : Bit) (h : Point → Rat) (r : Point) :
    split p (!i) (split q j (split p i h)) r = 0 := by
  cases i <;> cases j <;> simp [split, ← hc, hp] <;> ring

/-- Both directions of the check vanish pointwise for *any* leaf of any history. -/
theorem exact_return (x y i j : Bit) (h : Point → Rat) (r : Point) :
    split (alice x) (!i) (split (bob y) j (split (alice x) i h)) r = 0 ∧
    split (bob y) (!i) (split (alice x) j (split (bob y) i h)) r = 0 :=
  ⟨return_zero _ _ (fun s => (pairings x s).1) (commute x y) i j h r,
   return_zero _ _ (fun s => (pairings y s).2.2.1) (fun s => (commute x y s).symm) i j h r⟩

def grid (a b : Bit → Pairing) : Table := fun x y i j =>
  let h := split (b y) j (split (a x) i (fun r => (target r : Rat)))
  (points.map fun r => h r * h r).sum / (16 * 3)

def shares : Table := grid alice bob

theorem four_coin_shares : rows shares =
    [[11/24, 1/24, 1/24, 11/24], [5/12, 1/12, 1/12, 5/12],
     [5/12, 1/12, 1/12, 5/12], [1/8, 3/8, 3/8, 1/8]] := by decide +kernel

def normalized (q : Table) : Prop :=
  ∀ x y : Bit, (∀ i j : Bit, 0 ≤ q x y i j) ∧ sum2 (fun i => sum2 (q x y i)) = 1

theorem shares_normalized : normalized shares := by
  unfold normalized
  decide +kernel

def corr (q : Table) (x y : Bit) : Rat :=
  q x y false false - q x y false true - q x y true false + q x y true true

def productMean (x y : Bit) : Rat :=
  ((points.map fun r => target r * target (alice x (bob y r))).sum : Rat) / (16 * 3)

theorem correlations :
    (∀ x y : Bit, corr shares x y = productMean x y) ∧
    cells (corr shares) = [5/6, 2/3, 2/3, -1/2] := by decide +kernel

def chsh (q : Table) : Rat :=
  corr q false false + corr q false true + corr q true false - corr q true true

/-- For each question pair sum the two entries with i XOR j = xy. -/
def eightCellScore (q : Table) : Rat :=
  (sum2 fun x => sum2 fun y => sum2 fun i => q x y i (i ^^ (x && y))) / 8

theorem four_coin_score : chsh shares = 8/3 ∧ eightCellScore shares = 5/12 ∧
    3/8 < eightCellScore shares := by decide +kernel

def localTable (a₀ a₁ b₀ b₁ : Bit) : Table := fun x y i j =>
  if (if x then a₁ else a₀) = i ∧ (if y then b₁ else b₀) = j then 1 else 0

theorem one_shot_bound : ∀ a₀ a₁ b₀ b₁ : Bit,
    eightCellScore (localTable a₀ a₁ b₀ b₁) ≤ 3/8 := by decide +kernel

/-! ## Five decks (§§6.1–6.3) -/

abbrev Word := List Bit × List Bit

def cards : List Word :=
  [([], []), ([], [false]), ([], [true]), ([], [false, true]), ([], [true, false]),
   ([false], []), ([false], [false]), ([false], [true]), ([true], []),
   ([true], [false]), ([true], [true]), ([false, true], []), ([true, false], [])]

def decks : List (List Int) :=
  [[0, 782389, -5583946, -5175136, 13278823, 5583946, 2346107, 0, -782389, 0,
    -2346107, -13278823, 5175136],
   [-5074104, 1105932, 5427540, 9327773, 9225430, 5427540, -74121, -6968918,
    1105932, -8525359, -74121, 9225430, 9327773],
   [20316563, 9620672, -14979865, 6528833, -2996369, -14979865, 1875884, 10295887,
    9620672, -29316331, 1875884, -2996369, 6528833],
   [0, 26783762, 17440213, 1362630, 2410152, -17440213, 21941750, 0, -26783762,
    0, -21941750, -2410152, -1362630],
   [-40263135, 15491281, -18922994, 290021, -3635449, -18922994, 21381640,
    -7639613, 15491281, 2528555, 21381640, -3635449, 290021]]

def maxLength : Nat :=
  ((cards.map fun w => w.1.length + w.2.length).max?).getD 0

theorem deck_shape : cards.length = 13 ∧ decks.length = 5 ∧
    decks.map List.length = [13, 13, 13, 13, 13] ∧ maxLength = 2 := by decide +kernel

/-- The deck probability is proportional to the square of its absolute mass. -/
def denominator : Nat :=
  (decks.map fun row => let n := (row.map Int.natAbs).sum; n * n).sum

theorem denominator_eq : denominator = 73806281116606187 := by decide +kernel

/-- Fold from the right, keeping a reduced suffix. Each binary generator is
its own inverse and the two local words are reduced independently. -/
def reduce (g h : List Bit) : List Bit :=
  (g.reverse ++ h).foldr (fun i s =>
    match s with
    | [] => [i]
    | j :: js => if i = j then js else i :: j :: js) []

def relative (g h : Word) : Word := (reduce g.1 h.1, reduce g.2 h.2)

structure Count where
  word : Word
  mass : Nat
  signed : Int
  deriving DecidableEq

/-- All ordered pairs, diagonal included. Sum over the five decks at fixed
card indices first. No absolute value is taken on a signed sum here. -/
def orderedPairs : List (Count × Nat) :=
  let columns := cards.mapIdx fun i g => (g, decks.map fun row => row.getD i 0)
  columns.flatMap fun (g, a) => columns.map fun (h, b) =>
    let w := relative g h
    let products := List.zipWith (· * ·) a b
    let u := (products.map Int.natAbs).sum
    (⟨w, u, products.sum⟩, u * g.2.length * w.1.length)

def swaps : Nat := (orderedPairs.map Prod.snd).sum

theorem swap_count : swaps = 40430959600618228 := by decide +kernel

def merge (e : Count) : List Count → List Count
  | [] => [e]
  | c :: cs =>
    if e.word = c.word then ⟨c.word, e.mass + c.mass, e.signed + c.signed⟩ :: cs
    else c :: merge e cs

def counts : List Count := orderedPairs.foldr (fun p cs => merge p.1 cs) []

def long (w : Word) : Bool := w.1.length > 1 || w.2.length > 1

def longMass (cs : List Count) : Nat :=
  (cs.map fun c => if long c.word then c.signed.natAbs else 0).sum

theorem count_check : counts.length = 41 ∧
    (counts.map Count.mass).sum = denominator ∧ longMass counts = 395511148 := by
  decide +kernel

/-- A blank side uses question zero and contributes the positive sign. -/
def parity (w : Word) (i j : Bit) : Int :=
  if (i && !w.1.isEmpty) ^^ (j && !w.2.isEmpty) then -1 else 1

/-- Twice the unnormalized weight of a marked cell, including hidden-deck
majority errors at the fixed pair 00. -/
def weight (cs : List Count) (x y i j : Bit) : Int :=
  (cs.map fun c =>
    if long c.word then
      if x || y then 0 else (c.mass : Int) - c.signed.natAbs
    else if c.word.1.headD false = x ∧ c.word.2.headD false = y then
      (c.mass : Int) - c.signed * parity c.word i j
    else 0).sum

theorem audit_weights : rows (weight counts) =
    [[46344605079060696, 32699864583485088, 43853986238627732, 46640958248005172],
     [3556289559773044, 12880542422875156, 7155305010831596, 9281526971816604],
     [14249110158579552, 8751014552983424, 3322130309884340, 8820225915480468],
     [8525318967334292, 309462714857768, 309462714857768, 8525318967334292]] := by
  decide +kernel

/-! ## The exact gap, computed from the sixteen weights above. -/
def joint (x y : Bit) : Rat :=
  if x then (if y then 22/125 else 15713484/100000000)
  else (if y then 37/700 else 22/125)

def exterior : Table := fun x y i j =>
  let a : Rat := if x then 2/11 else 9/20
  let b : Rat := if y then 9/20 else 2/11
  let c := joint x y
  if i then (if j then c else a-c) else (if j then b-c else 1-a-b+c)

theorem exterior_normalized : normalized exterior := by unfold normalized; decide +kernel

def totalWeight : Int := ((rows (weight counts)).map List.sum).sum
def B : Rat := (totalWeight : Rat) / (2 * denominator)
def weighted (p : Table) : Rat :=
  (sum2 fun x => sum2 fun y => sum2 fun i => sum2 fun j =>
    (weight counts x y i j : Rat) * p x y i j) / totalWeight
def late : Rat := weighted exterior
def bias : Rat := 1 - 2*B*late
def C : Rat := 2*(1 + 4 * (swaps : Rat) / denominator)
def early : Rat := (1 + 7/65536)/(2*B)
def checks : Nat := (1+4+4^2)*4*2
def mixedGap : Rat :=
  let a : Rat := 1/(2*B)
  let b := 7*a
  let r : Rat := 2400000
  (late - a - b*b*checks/(4*r))/(1+r)

theorem exact_parameters : B = 5548372226430152/3208968744200269 ∧
    C < 7 ∧ checks = 168 := by decide +kernel

theorem exact_bias : bias = -158763037931407003824/317136364172917209765625 ∧
    (1+bias)/2 = 316977601134985802761801/634272728345834419531250 := by decide +kernel

theorem strict_gaps : late-early > 11388/100000000 ∧ mixedGap > 304/10000000000000 := by
  decide +kernel

theorem four_coin_balance : 1-2*B*weighted shares =
    23992992023661761/221418843349818561 + 1233540718/221418843349818561 := by
  decide +kernel

end PC311.Certificate