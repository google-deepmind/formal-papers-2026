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

public import Papers.quantum_learning_and_measurement.KerrArc

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniqueness wherever an exterior arc is supplied
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

variable {r v : ℝ → ℝ} {T : ℝ}

theorem arc_time (p : Permit a R e l q) (d : Interval a R e l q s) (c : ContinuousOn z s)
    (f : Arc a R e l q z r v T) (ht : t ∈ Icc 0 T) : elapsed a R e l q z (R - r t) = t := by
  let g (y : ℝ) := elapsed a R e l q z (R - r y) - y
  have hd (y : ℝ) (hy : y ∈ Icc 0 T) : HasDerivAt g 0 y := by
    have h := d.cv.ordConnected.out d.zero d.last (arc_orientation p f hy).1
    have e : lapse a R e l q z (R-r y) * (-v y) - 1 = 0 := by
      rw [arc_velocity p d c f hy,neg_neg,mul_inv_cancel₀ ((lapse_ok d c).pos _ h).ne',sub_self]
    rw [← e]
    exact ((primitive_rate d.toDomain (lapse_ok d c).cont h).comp y
      ((f.velocity y hy).const_sub R)).sub (hasDerivAt_id' y)
  have b := norm_image_sub_le_of_norm_deriv_le_segment' (f':=fun _ => 0) (C:=0)
    (fun y hy => (hd y hy).hasDerivWithinAt) (fun _ _ => by simp) t ht
  simpa [g,f.start,elapsed,prim_zero,sub_eq_zero] using b

theorem arc_extension (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (f : Arc a R e l q z r v T) (ht : t ∈ Icc 0 T) :
    t ≤ arrival a R e l q z ∧ position s a R e l q z t = r t ∧ speed s a R e l q z t = v t := by
  have h := (arc_orientation p f ht).1
  have hx := d.cv.ordConnected.out d.zero d.last h
  have ea := arc_time p d c f ht
  have b : path s a R e l q z t = R-r t :=
    (congrArg (path s a R e l q z) ea.symm).trans (at_distance d c hx)
  refine ⟨ea.ge.trans ((primitive_strict (lapse_ok d c)).monotoneOn hx d.last h.2),?_,?_⟩
  · rw [position,b,sub_sub_cancel]
  · rw [speed,b,arc_velocity p d c f ht]

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
