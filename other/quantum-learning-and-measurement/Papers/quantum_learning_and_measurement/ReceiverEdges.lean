/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ReceiverSource

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An integer witness for every permitted readout interval
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Fields of `Node` for an integer witness for every permitted readout interval: `mass`, `cost`.
-/
structure Node where
  /-- `Node.mass` has type `ℕ`. -/
  mass : ℕ
  /-- `Node.cost` has type `ℕ`. -/
  cost : ℕ
  deriving DecidableEq

/-- Fields of `Cell` for an integer witness for every permitted readout interval: `data`, `rad`,
`after`. -/
structure Cell where
  /-- `Cell.data` has type `Panel`. -/
  data : Panel
  /-- `Cell.rad` has type `Radii`. -/
  rad : Radii
  /-- `Cell.after` has type `Node`. -/
  after : Node

/-- `edge` is given by `decide (a.cost * 100^(2*k) + (b.mass-a.mass)^2 * 99^(2*k) ≤ b.cost *
100^(2*k))`. -/
def edge (a b : Node) (k : ℕ) : Bool :=
  decide (a.cost * 100^(2*k) + (b.mass-a.mass)^2 * 99^(2*k) ≤ b.cost * 100^(2*k))

/-- `arcs` in an integer witness for every permitted readout interval. -/
def arcs (a : Node) (n : ℕ) : List Cell → Bool
  | [] => true
  | c :: cs => edge a c.after n && arcs a (n+1) cs

/-- `localOK` is given by `c.rad.covers fit c.data && decide (a.mass + c.rad.total ≤
c.after.mass)`. -/
def localOK (fit : Point) (a : Node) (c : Cell) : Bool :=
  c.rad.covers fit c.data && decide (a.mass + c.rad.total ≤ c.after.mass)

/-- `valid` in an integer witness for every permitted readout interval. -/
def valid (fit : Point) (a : Node) : List Cell → Bool
  | [] => true
  | c :: cs => localOK fit a c && arcs a 1 (c :: cs) && valid fit c.after cs

/-- `last` in an integer witness for every permitted readout interval. -/
def last (a : Node) : List Cell → Node
  | [] => a
  | c :: cs => last c.after cs

theorem last_append (a : Node) (u v : List Cell) :
    last a (u ++ v) = last (last a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons c cs ih => exact ih c.after

theorem valid_tail {fit : Point} {a : Node} {u v : List Cell}
    (h : valid fit a (u ++ v) = true) : valid fit (last a u) v = true := by
  induction u generalizing a with
  | nil => exact h
  | cons c cs ih =>
    rw [List.cons_append, valid] at h
    exact ih (Bool.and_eq_true _ _ |>.mp h).2

theorem arcs_hit {a t : Node} {u v : List Cell} {n : ℕ} (ne : u ≠ [])
    (h : arcs a (n + 1) (u ++ v) = true) : edge a (last t u) (n+u.length) = true := by
  induction u generalizing t n with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.cons_append, arcs, Bool.and_eq_true] at h
    by_cases emp : cs = []
    · subst cs; exact h.1
    rw [last, List.length_cons, show n + (cs.length+1) = n+1+cs.length by omega]
    exact ih emp h.2

theorem valid_edge {fit : Point} {a : Node} {u v : List Cell} (ne : u ≠ [])
    (h : valid fit a (u ++ v) = true) : edge a (last a u) u.length = true := by
  have harc : arcs a (0+1) (u ++ v) = true := by
    cases u with
    | nil => contradiction
    | cons c cs =>
      rw [List.cons_append, valid, Bool.and_eq_true, Bool.and_eq_true] at h
      exact h.1.2
  simpa only [zero_add] using arcs_hit (t := a) ne harc

theorem valid_mass {fit : Point} {a : Node} {u v : List Cell} {y : ℝ}
    (h : valid fit a (u ++ v) = true)
    (z : Response (residual fit) (u.map Cell.data) y) :
    (a.mass : ℝ) + |y| ≤ (last a u).mass := by
  induction u generalizing a y with
  | nil =>
    rw [List.map_nil] at z
    cases z
    simp [last]
  | cons c cs ih =>
    rw [List.cons_append, valid, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [List.map_cons] at z
    have w := h.1.1
    rw [localOK, Bool.and_eq_true, decide_eq_true_eq] at w
    have hn : (a.mass : ℝ) + c.rad.total ≤ c.after.mass := by exact_mod_cast w.2
    cases z with
    | cons orient tail =>
      rename_i Y
      have hl := ih h.2 tail
      have hr := orient.bound w.1
      rw [last]
      linarith [abs_add_le (orient.rate c.data (residual fit)) Y]

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
