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

public import Papers.quantum_learning_and_measurement.ReceiverDirectional

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A separate bound for every path that leaves the proposed schedule
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- The next prescribed boundary with a separate prefix potential. -/
structure Landmark where
  /-- `Landmark.duration` has type `ℕ`. -/
  duration : ℕ
  /-- `Landmark.after` has type `Node`. -/
  after : Node

/-- `follow` is given by `if n = g.duration then g.after else b`. -/
def follow (g : Landmark) (n : ℕ) (b : Node) : Node :=
  if n = g.duration then g.after else b

/-- `choices` is given by `follow g n c.after decide (b.mass = c.after.mass) && edge a b n &&
choices a g (n+1) cs`. -/
def choices (a : Node) (g : Landmark) (n : ℕ) : List Cell → Bool
  | [] => true
  | c::cs =>
    let b := follow g n c.after
    decide (b.mass = c.after.mass) && edge a b n && choices a g (n+1) cs

/-- `itinerary` in A separate bound for every path that leaves the proposed schedule. -/
def itinerary (a : Node) (cs : List Cell) : List Landmark → Bool
  | [] => cs.isEmpty
  | g::gs => decide (0 < g.duration) && decide (g.duration ≤ cs.length) &&
      choices a g 1 cs && itinerary g.after (cs.drop g.duration) gs

theorem choices_hit {a t : Node} {g : Landmark} {u v : List Cell} {i : ℕ}
    (ne : u ≠ []) (hc : choices a g (i + 1) (u ++ v) = true) :
    let b := follow g (i+u.length) (last t u)
    b.mass = (last t u).mass ∧ edge a b (i+u.length) = true := by
  induction u generalizing t i with
  | nil => contradiction
  | cons c cs ih =>
    simp only [List.cons_append,choices,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hh : cs = []
    · subst cs
      exact hc.1
    · rw [last,List.length_cons,show i+(cs.length+1) = i+1+cs.length by omega]
      exact ih hh hc.2

/-- `Proper` is given by `∀ b ∈ gs, b ≠ []`. -/
def Proper (gs : List (List Panel)) := ∀ b ∈ gs, b ≠ []

theorem Timed.proper {gs : List (List Panel)} {v : ℝ} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Timed v gs f s) : Proper gs := by
  induction h with
  | done => simp [Proper]
  | coin _ _ _ _ il _ => exact il
  | read hn _ _ _ il _ =>
    rw [Proper,List.forall_mem_cons]
    exact ⟨hn,il⟩

theorem plan_upper {gs : List (List Panel)} {fit : Point} {a : Node} {cs : List Cell}
    (h : Proper gs) (hm : cs.map Cell.data = gs.flatten) (hv : valid fit a cs = true) :
    (a.cost:ℝ) + planValue fit.center gs ≤ (last a cs).cost := by
  induction gs generalizing a cs with
  | nil =>
    have he : cs = [] := by simpa using hm
    subst cs
    simp [planValue,last]
  | cons p ps ih =>
    rw [Proper,List.forall_mem_cons] at h
    rw [List.flatten_cons] at hm
    obtain ⟨u,v,rfl,rfl,hw⟩ := split_panels hm
    have hn : u ≠ [] := by simpa using h.1
    have hu := valid_bound hn hv (exact_response fit.center (u.map Cell.data))
    have ht := ih h.2 hw (valid_tail hv)
    rw [last_append,planValue,List.map_cons,List.sum_cons,List.length_map]
    rw [planValue] at ht
    linarith only [hu,ht]

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
