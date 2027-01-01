module

/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

/- Source paper attribution:
Brian Mingus, "Enormous Finite Numbers in Lean",
Zenodo 25637764 (2026), DOI 10.83249/s0ay-7c70, https://zenodo.org/records/25637764, CC BY 4.0.
Adapted from https://github.com/mingusb/enormous-numbers
-/

public import Papers.enormous_finite_numbers_lean.WalkProof107

/-!
# Record 107: Fair-Coin Decision Tree Bounds
-/

namespace Papers.enormous_finite_numbers_lean.Record107

@[expose] public section

/- CoinTrees107.lean -/
namespace ReturnLaw.Fair

/-- Inductive definition of `Tree`. -/
inductive Tree (α : Type) where
  | stop (answer : α)
  | toss (tails heads : Tree α)

variable {α : Type}

/-- Definition of `height`. -/
def height : Tree α → Nat
  | .stop _ => 0
  | .toss l r => max (height l) (height r) + 1

/-- An early answer ignores the remaining coin flips. The fallback on
empty input to an internal node is unreachable under the height bound. -/
def run : Tree α → Tape → α
  | .stop a, _ => a
  | .toss l r, bits =>
    if bits.headD false then run r bits.tail else run l bits.tail

/-- The operational version can signal that the coins ran out. -/
def supply : Tree α → Tape → Option α
  | .stop a, _ => some a
  | .toss _ _, [] => none
  | .toss l _, false :: bits => supply l bits
  | .toss _ r, true :: bits => supply r bits

theorem enoughCoins (t : Tree α) (bits : Tape) (h : height t ≤ bits.length) :
    supply t bits = some (run t bits) := by
  induction t generalizing bits with
  | stop a => rfl
  | toss l r il ir =>
    rw [height] at h
    cases bits with
    | nil => simp at h
    | cons x bs =>
      rw [List.length_cons, Nat.succ_le_succ_iff, Nat.max_le] at h
      cases x
      · exact il bs h.1
      · exact ir bs h.2

/-- Definition of `table`. -/
def table (b : Nat) (t : Tree α) := (words b).map (run t)

theorem entries (b : Nat) (t : Tree α) : (table b t).length = 2^b := by
  rw [table, List.length_map, wordsLength]

theorem splitTable (b : Nat) (l r : Tree α) :
    table (b+1) (.toss l r) = table b l ++ table b r := by
  simp [table, words, List.map_map, Function.comp_def, run]

/-- Compile any ordered deck of the right size into a toss tree. -/
theorem build (b : Nat) {ys : List α} (h : ys.length = 2^b) :
    ∃ t : Tree α, height t ≤ b ∧ table b t = ys := by
  induction b generalizing ys with
  | zero =>
    rw [Nat.pow_zero, List.length_eq_one_iff] at h
    obtain ⟨a,rfl⟩ := h
    exact ⟨.stop a, Nat.le_refl _, rfl⟩
  | succ b ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨l,hl,el⟩ := ih (ys := ys.take (2^b)) (by rw [List.length_take]; omega)
    obtain ⟨r,hr,er⟩ := ih (ys := ys.drop (2^b)) (by rw [List.length_drop]; omega)
    refine ⟨.toss l r, Nat.succ_le_succ (Nat.max_le.mpr ⟨hl,hr⟩), ?_⟩
    rw [splitTable, el, er, List.take_append_drop]

/-- Definition of `full`. -/
def full (ns : List Nat) (b : Nat) : Prop :=
  ∃ t : Tree Ticket, height t ≤ b ∧ Exact (pool ns) (table b t)

/-- Definition of `lastOnly`. -/
def lastOnly (ns : List Nat) (b : Nat) : Prop :=
  ∃ t : Tree Bool, height t ≤ b ∧
    hits (pool ns) allHome * 2^b = hits (table b t) id * (pool ns).length

theorem fullSizeIff (ns : List Nat) (b : Nat) :
    full ns b ↔ Feasible ns (2^b) := by
  constructor
  · rintro ⟨t,_,h⟩
    exact ⟨_,h,entries b t⟩
  · rintro ⟨ys,e,h⟩
    obtain ⟨t,l,w⟩ := build b h
    exact ⟨t,l,w.symm ▸ e⟩

theorem finalSizeIff (ns : List Nat) (b : Nat) :
    lastOnly ns b ↔ Terminal ns (2^b) := by
  constructor
  · rintro ⟨t,_,h⟩
    refine ⟨Nat.pow_pos (by decide),_,?_,h⟩
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (entries b t))
  · intro term
    obtain ⟨ys,e,h⟩ := (oneQuestion ns _).mp term
    obtain ⟨t,l,w⟩ := build b (ys := ys.map allHome) (by rw [List.length_map,h])
    refine ⟨t,l,?_⟩
    rw [w, hitsMap, ← h]
    exact e.2 _

theorem bitPrice (ns : List Nat) (b : Nat) :
    (full ns b ↔ cost ns ≤ b) ∧ (lastOnly ns b ↔ cost ns ≤ b) := by
  have c : Feasible ns (2^b) ↔ cost ns ≤ b := by
    rw [complete]
    constructor
    · rintro ⟨p,d⟩
      exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_dvd p d)
    · intro le
      exact ⟨Nat.pow_pos (by decide), Nat.pow_dvd_pow _ le⟩
  exact ⟨(fullSizeIff ns b).trans c,
    (finalSizeIff ns b).trans ((oneQuestion ns _).trans c)⟩

theorem threshold {m : Nat} {ns : List Nat} (e : 2^m ≤ price ns) :
    m ≤ cost ns ∧ (∀ b, lastOnly ns b → m ≤ b) ∧
    (∀ z, Terminal ns z → 2^m ∣ z) ∧ 2^m ∣ price ns := by
  rw [optimum] at e ⊢
  have le : m ≤ cost ns := (Nat.pow_le_pow_iff_right (by decide)).mp e
  refine ⟨le, fun b h => Nat.le_trans le ((bitPrice _ b).2.mp h),
    fun z h => Nat.dvd_trans (Nat.pow_dvd_pow 2 le) ?_, Nat.pow_dvd_pow _ le⟩
  exact ((complete ns z).mp ((oneQuestion ns z).mp h)).2

/-- An actual tree for the four-step example. It can answer on the first coin. -/
def tiny : Tree Bool :=
  .toss (.toss (.stop true) (.toss (.stop true) (.stop false))) (.stop false)

theorem early :
    height tiny = 3 ∧ supply tiny [true] = some false ∧
    supply tiny [false] = none ∧ hits (table 3 tiny) id = 3 ∧
    lastOnly [2] 3 ∧ ¬lastOnly [2] 2 := by
  have c : cost [2] = 3 := by
    have o : ones 2 = 1 := by
      rw [show 2 = 2*1 from rfl, onesEven, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
    change 2*2 - ones 2 + 0 = 3
    rw [o]
  refine ⟨rfl,rfl,rfl,by decide +kernel,⟨tiny, by decide +kernel, by decide +kernel⟩,?_⟩
  rw [(bitPrice _ _).2,c]
  decide

theorem seven (b : Nat) :
    (full [3,2] b ↔ 7 ≤ b) ∧ (lastOnly [3,2] b ↔ 7 ≤ b) := by
  have x : ones 3 = 2 := by
    rw [show 3 = 2*1+1 from rfl, onesOdd, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have y : ones 2 = 1 := by
    rw [show 2 = 2*1 from rfl, onesEven, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have c : cost [3,2] = 7 := by
    change 2*3-ones 3 + (2*2-ones 2 + 0) = 7
    rw [x, y]
  rw [← c]
  exact bitPrice _ _

end ReturnLaw.Fair

/-!
Exact mean cost for the single question "Do all walks finish at home?"
The mean over all possible tapes of the tree's height is total / 2^height.
We state the optimum as an integer equality and compare by cross multiplication.
-/

namespace ReturnLaw.Fair

/-- Count the actual reads. Unlike a padded path, a leaf costs no tosses. -/
def paid : Tree Bool → Tape → Nat
  | .stop _, _ => 0
  | .toss _ _, [] => 0
  | .toss l _, false :: bs => paid l bs + 1
  | .toss _ r, true :: bs => paid r bs + 1

/-- Definition of `volume`. -/
def volume (b : Nat) (t : Tree Bool) : Nat := ((words b).map (paid t)).sum

private theorem tick (xs : List Tape) (t : Tree Bool) :
    (xs.map fun s => paid t s + 1).sum = (xs.map (paid t)).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem atLeaf (b : Nat) (c : Bool) : volume b (.stop c) = 0 := by
  unfold volume
  generalize words b = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,paid,ih]

theorem splitCost (b : Nat) (l r : Tree Bool) :
    volume (b+1) (.toss l r) = 2^(b+1) + volume b l + volume b r := by
  unfold volume
  rw [words, List.map_append, List.sum_append, List.map_map, List.map_map]
  simp only [Function.comp_def, paid, tick, wordsLength, Nat.pow_succ]
  omega

/-- At least one path goes all the way down. At level i on that path,
at least a fraction 1 / 2^i of the tapes have to read the next toss. -/
theorem longest (t : Tree Bool) : 2 * 2^height t ≤ volume (height t) t + 2 := by
  induction t with
  | stop x => rw [height, atLeaf]; decide
  | toss l r hl hr =>
    rw [height, splitCost, Nat.pow_succ]
    rcases Nat.le_total (height l) (height r) with h|h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega

/-- Construct an answer with k successful tapes out of 2^b. At most one
branch of each toss can lead to another toss. -/
def oneBranch : Nat → Nat → Tree Bool
  | 0, k => .stop (decide (k = 1))
  | b+1, k =>
    if k ≤ 2^b then .toss (.stop false) (oneBranch b k)
    else .toss (.stop true) (oneBranch b (k - 2^b))

private theorem no (b : Nat) : hits (table b (.stop false)) id = 0 := by
  rw [table, hitsMap]
  exact hitsNone fun _ _ => by simp [run]

private theorem yes (b : Nat) : hits (table b (.stop true)) id = 2^b := by
  rw [table,hitsMap, hitsAll, wordsLength]
  intro x _
  rfl

theorem branchCount (b k : Nat) (bound : k ≤ 2^b) :
    height (oneBranch b k) = b ∧ hits (table b (oneBranch b k)) id = k ∧
    volume b (oneBranch b k) + 2 = 2 * 2^b := by
  induction b generalizing k with
  | zero =>
    rw [Nat.pow_zero] at bound
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> decide
  | succ b ih =>
    rw [Nat.pow_succ] at bound
    rw [oneBranch,Nat.pow_succ]
    split
    · next h =>
      obtain ⟨ht,ct,vol⟩ := ih k h
      rw [height,height,ht, Nat.zero_max,splitTable,hitsAppend,no,Nat.zero_add,ct,
          splitCost,atLeaf,Nat.pow_succ]
      omega
    · next h =>
      obtain ⟨ht,ct,vol⟩ := ih (k - 2^b) (by omega)
      rw [height,height,ht,Nat.zero_max,splitTable,hitsAppend,yes,ct,
          splitCost,atLeaf,Nat.pow_succ]
      omega

/-- Agreement with the endpoint event, evaluated on the actual height. -/
def agrees (ns : List Nat) (t : Tree Bool) : Prop :=
  hits (pool ns) allHome * 2^height t = hits (table (height t) t) id * (pool ns).length

/-- The fraction (2m - 2)/m is attained and is no larger than the
mean of any admissible tree. All denominators are positive. -/
def BestMean (ns : List Nat) (m : Nat) : Prop :=
  0 < m ∧
  (∃ t, agrees ns t ∧ 2^height t = m ∧ volume (height t) t = 2*m-2) ∧
  ∀ u, agrees ns u → (2*m-2) * 2^height u ≤ volume (height u) u * m

private theorem compareRates {m q v : Nat} (hm : 0 < m) (hmq : m ≤ q)
    (h : 2*q ≤ v+2) : (2*m-2) * q ≤ v*m := by
  have a := Nat.mul_le_mul_right m h
  rw [Nat.add_mul, Nat.mul_right_comm 2 q m] at a
  have b : 2*m*q = (2*m-2)*q + 2*q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ 2*m)]
  omega

theorem meanMinimum (ns : List Nat) : BestMean ns (price ns) := by
  have h := (leastPrice ns).2.1
  rw [optimum] at h ⊢
  obtain ⟨p,k,hk,eq⟩ := h
  obtain ⟨dep,count,used⟩ := branchCount (cost ns) k hk
  refine ⟨p,⟨oneBranch (cost ns) k,?_,?_,?_⟩,?_⟩
  · rw [agrees,dep,count,eq]
  · rw [dep]
  · rw [dep]; omega
  · intro u hu
    have low := ((bitPrice ns _).2.mp ⟨u,Nat.le_refl _,hu⟩)
    exact compareRates p (Nat.pow_le_pow_right (by decide) low) (longest u)

/-- The number in the catalogue is the exact denominator parameter:
the least expected cost of the final bit is 2 - 2/A_107. -/
theorem mean107 : BestMean ReturnLaw.Transfer.bank TreeColors.hundredSeventhEntry :=
  meanMinimum ReturnLaw.Transfer.bank

theorem smallMean : BestMean [3,2] 128 := by
  have eq : cost [3,2] = 7 :=
    Nat.le_antisymm ((bitPrice [3,2] 7).2.mp ((seven 7).2.mpr (Nat.le_refl _)))
      ((seven _).2.mp ((bitPrice [3,2] _).2.mpr (Nat.le_refl _)))
  have m := meanMinimum [3,2]
  rw [optimum, eq] at m
  exact m

private theorem compareParameters {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : (2*m-2)*n ≤ (2*n-2)*m) : m ≤ n := by
  have a : 2*m*n = (2*m-2)*n + 2*n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ 2*m)]
  have b : 2*n*m = (2*n-2)*m + 2*m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ 2*n)]
  rw [Nat.mul_right_comm 2 n m] at b
  omega

private theorem leastParameter {ns : List Nat} {m n : Nat}
    (h : BestMean ns m) (g : BestMean ns n) : m ≤ n := by
  obtain ⟨t,e,a,b⟩ := g.2.1
  have p := h.2.2 t e
  rw [a,b] at p
  exact compareParameters h.1 g.1 p

theorem identifies (ns : List Nat) (m : Nat) : BestMean ns m ↔ m = price ns := by
  have h := meanMinimum ns
  exact ⟨fun p => Nat.le_antisymm (leastParameter p h) (leastParameter h p),
    fun e => e.symm ▸ h⟩

theorem identifies107 (m : Nat) :
    BestMean ReturnLaw.Transfer.bank m ↔ m = TreeColors.hundredSeventhEntry :=
  identifies _ m

/-- Extra depth would force a strictly higher average. -/
theorem bestDepth {ns : List Nat} {t : Tree Bool} (e : agrees ns t)
    (h : volume (height t) t * price ns ≤ (2*price ns-2)*2^height t) :
    height t = cost ns := by
  have p : 0 < 2^height t := Nat.pow_pos (by decide)
  have a := Nat.mul_le_mul_right (price ns)
    (show 2 * 2^height t - 2 ≤ volume (height t) t from
      Nat.sub_le_iff_le_add.mpr (longest t))
  have l := compareParameters p (leastPrice ns).2.2.1 (Nat.le_trans a h)
  rw [optimum] at l
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l)
    ((bitPrice ns _).2.mp ⟨t,Nat.le_refl _,e⟩)

end ReturnLaw.Fair

end

end Papers.enormous_finite_numbers_lean.Record107
