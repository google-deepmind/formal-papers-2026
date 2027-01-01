module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PolyWord

/-!
# A first-order machine with explicit copying and comparison costs
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

namespace Word

/-- First component, with a default for the empty word. -/
@[expose] def head : Word → Word
  | nil => nil
  | pair x _ => x

/-- Second component, with a default for the empty word. -/
@[expose] def tail : Word → Word
  | nil => nil
  | pair _ y => y

/-- One Boolean bit. The empty word encodes false. -/
@[expose] def bit (b : Bool) : Word := if b then pair nil nil else nil

/-- Test for a nonempty word. -/
@[expose] def test : Word → Bool
  | nil => false
  | pair _ _ => true

@[simp] theorem test_bit (b : Bool) : (bit b).test = b := by cases b <;> rfl

theorem size_bit (b : Bool) : (bit b).size ≤ 3 := by cases b <;> decide

theorem size_head (x : Word) : x.head.size ≤ x.size := by
  cases x <;> simp only [size, head] <;> omega

theorem size_tail (x : Word) : x.tail.size ≤ x.size := by
  cases x <;> simp only [size, tail] <;> omega

end Word

/-- A finite program with no arbitrary literals or functions. The last instruction
folds from the right, giving its body the item, the accumulator and the old input. -/
abbrev Program := BinaryTree ℕ

namespace Program

/-- Read the input. -/
abbrev input : Program := .nil

/-- Write the empty word. -/
abbrev empty : Program := .node 0 .nil .nil

/-- Project the first field. -/
abbrev head (x : Program) : Program := .node 1 x .nil

/-- Project the second field. -/
abbrev tail (x : Program) : Program := .node 2 x .nil

/-- Construct a pair. -/
abbrev pair (x y : Program) : Program := .node 3 x y

/-- Compare two words. -/
abbrev lt (x y : Program) : Program := .node 4 x y

/-- Conditional control flow. -/
abbrev cond (b x y : Program) : Program := .node 5 b (.node 0 x y)

/-- Use the output of a subprogram as the new input. -/
abbrev call (f x : Program) : Program := .node 6 f x

/-- Fetch one record by its computed key, when a read-only store is attached. -/
abbrev fetch (x : Program) : Program := .node 8 x .nil

/-- Fold a list with a given seed and body. -/
abbrev fold (xs z step : Program) : Program := .node 7 xs (.node 0 z step)

end Program

/-- Result and number of elementary operations charged. -/
structure Output where
  /-- An unshared tree. -/
  value : Word
  /-- Includes the cost of emitting the tree. -/
  ticks : ℕ

/-- A read-only table with a cost for servicing a key. Copying the answer
to the register is charged by the fetch instruction itself. -/
abbrev Port := Word → Output

/-- Ordinary runs have no external records. -/
@[expose] def emptyPort : Port := fun _ ↦ ⟨.nil, 0⟩

namespace Program

/-- Charge one for dispatch and one per output bit, on top of the work of the children. -/
@[expose] def emit (x : Word) (t : ℕ) : Output := ⟨x, t + x.size + 1⟩

/-- Fold body input. -/
@[expose] def frame (x z env : Word) := Word.pair (.pair x z) env

/-- Evaluate the body once per link in the right spine. Each iteration also pays
for forming the entire input to the body. -/
@[expose] def iterate (body : Word → Output) (env z : Word) : Word → Output
  | .nil => emit z 0
  | .pair x xs =>
    let r := iterate body env z xs
    let a := frame x r.value env
    let s := body a
    emit s.value (r.ticks + a.size + s.ticks)

/-- Deterministic evaluation. Lexicographic comparison has a quadratic charge:
there are at most as many recursive calls as input tags, each with at most
one structural equality test. The cost does not presume shared subexpressions. -/
@[expose] def runWith (port : Port) : Program → Word → Output
  | .nil, e => emit e 0
  | .node 0 _ _, _ => emit .nil 0
  | .node 1 x _, e =>
    let a := runWith port x e
    emit a.value.head a.ticks
  | .node 2 x _, e =>
    let a := runWith port x e
    emit a.value.tail a.ticks
  | .node 3 x y, e =>
    let a := runWith port x e
    let b := runWith port y e
    emit (.pair a.value b.value) (a.ticks + b.ticks)
  | .node 4 x y, e =>
    let a := runWith port x e
    let b := runWith port y e
    emit (.bit (a.value.less b.value)) (a.ticks + b.ticks + (a.value.size + b.value.size) ^ 2)
  | .node 5 b (.node _ x y), e =>
    let a := runWith port b e
    let r := if a.value.test then runWith port x e else runWith port y e
    emit r.value (a.ticks + r.ticks)
  | .node 6 f x, e =>
    let a := runWith port x e
    let r := runWith port f a.value
    emit r.value (a.ticks + r.ticks)
  | .node 7 xs (.node _ z step), e =>
    let a := runWith port xs e
    let b := runWith port z e
    let r := iterate (runWith port step) e b.value a.value
    emit r.value (a.ticks + b.ticks + r.ticks)
  | .node 8 key _, e =>
    let a := runWith port key e
    let r := port a.value
    emit r.value (a.ticks + r.ticks)
  | _, _ => emit .nil 0

/-- Closed evaluation of the program on its input. -/
@[expose] def run (p : Program) (e : Word) := p.runWith emptyPort e

theorem size_le (p : Program) (port : Port) (e : Word) :
    (p.runWith port e).value.size ≤ (p.runWith port e).ticks := by
  unfold runWith
  split <;> simp only [emit] <;> omega

end Program

end

end

end Papers.arxiv_2611_05981.Time
