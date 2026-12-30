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

public import Papers.quantum_learning_and_measurement.DustContrast

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two polarizations and their continuous panel interpolation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

/-- `pair` is given by `(p.x:ℂ) + p.y * Complex.I`. -/
def pair (p : Point) : ℂ := (p.x:ℂ) + p.y * Complex.I

/-- `arc` is given by `((1-t)*(1-2*t)) • pair p.a + (4*t*(1-t)) • pair p.b + (t*(2*t-1)) • pair
p.c`. -/
def arc (p : Panel) (t : ℝ) : ℂ :=
  ((1-t)*(1-2*t)) • pair p.a + (4*t*(1-t)) • pair p.b + (t*(2*t-1)) • pair p.c

theorem arc_values (p : Panel) :
    arc p 0 = pair p.a ∧ arc p (1/2) = pair p.b ∧ arc p 1 = pair p.c := by
  norm_num [arc]

theorem arc_continuous (p : Panel) : Continuous (arc p) := by unfold arc; fun_prop

/-- `wave` in the two polarizations and their continuous panel interpolation. -/
def wave : List Panel → ℝ → ℂ
  | [], _ => 0
  | p::ps, t => if t ≤ 1 then arc p t else if ps = [] then pair p.c else wave ps (t-1)

/-- `Joined` is given by `List.IsChain (fun p q => p.c = q.a) ps`. -/
def Joined (ps : List Panel) := List.IsChain (fun p q => p.c = q.a) ps

theorem wave_start (p : Panel) (ps : List Panel) : wave (p::ps) 0 = pair p.a := by
  rw [wave,ite_eq_left zero_le_one,(arc_values p).1]

theorem continuous_wave {ps : List Panel} (h : Joined ps) : Continuous (wave ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons p ps ih =>
    have hs : Joined ps := List.IsChain.tail h
    have ht : Continuous (fun t : ℝ => if ps = [] then pair p.c else wave ps (t-1)) := by
      by_cases he : ps = []
      · simp only [ite_eq_left he]; exact continuous_const
      · simp only [ite_eq_right he]; exact (ih hs).comp (continuous_id.sub continuous_const)
    rw [show wave (p::ps) = fun t => if t ≤ 1 then arc p t else
        if ps = [] then pair p.c else wave ps (t-1) from rfl]
    refine (arc_continuous p).if_le ht continuous_id continuous_const ?_
    intro t he
    change t = 1 at he
    rw [he,(arc_values p).2.2,sub_self]
    cases ps with
    | nil => simp
    | cons q qs =>
      have eq := (List.isChain_cons_cons.mp h).1
      simp only [List.cons_ne_nil,ite_false,wave_start,eq]

theorem wave_tail {p : Panel} {ps : List Panel} (h : Joined (p::ps))
    (hn : ps ≠ []) {u : ℝ} (hu : 0 ≤ u) : wave (p::ps) (1+u) = wave ps u := by
  rcases hu.eq_or_lt with rfl|hp
  · cases ps with
    | nil => contradiction
    | cons q qs =>
      have he := (List.isChain_cons_cons.mp h).1
      rw [add_zero,wave,ite_eq_left le_rfl,(arc_values p).2.2,he,wave_start]
  · rw [wave,ite_eq_right (by linarith : ¬1+u ≤ 1),ite_eq_right hn,add_sub_cancel_left]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
