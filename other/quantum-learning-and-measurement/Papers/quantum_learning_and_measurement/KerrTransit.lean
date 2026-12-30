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

public import Papers.quantum_learning_and_measurement.KerrClock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separated radial evolution all the way to the horizon
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

theorem at_start (d : Interval a R e l q s) (c : ContinuousOn z s) :
    position s a R e l q z 0 = R := by
  rw [position,path,solve_zero (lapse_ok d c),sub_zero]

theorem arrives (d : Interval a R e l q s) (c : ContinuousOn z s) :
    position s a R e l q z (arrival a R e l q z) = horizon a := by
  rw [position,arrival,at_distance d c d.last,length,sub_sub_cancel]

theorem inward (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Icc 0 (arrival a R e l q z)) :
    speed s a R e l q z t < 0 :=
  neg_neg_of_pos (inv_pos.mpr ((lapse_ok d c).pos _ (clock p d c ht).2.1))

theorem speed_continuous (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) :
    ContinuousOn (speed s a R e l q z) (Icc 0 (arrival a R e l q z)) := by
  have h : ContinuousOn (path s a R e l q z) (Icc 0 (arrival a R e l q z)) :=
    continuousOn_of_forall_continuousAt fun _ ht => (clock_deriv d c
      (clock p d c ht).2.1 (clock p d c ht).2.2).continuousAt
  exact (((lapse_ok d c).cont.comp h fun _ ht => (clock p d c ht).2.1).inv₀
    fun _ ht => ((lapse_ok d c).pos _ (clock p d c ht).2.1).ne').neg

theorem in_range (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Icc 0 (arrival a R e l q z)) :
    position s a R e l q z t ∈ Icc (horizon a) R := by
  obtain ⟨hu,hl⟩ := (clock p d c ht).1
  unfold length at hl
  exact ⟨by unfold position; linarith, sub_le_self _ hu⟩

theorem exterior (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Ico 0 (arrival a R e l q z)) :
    horizon a < position s a R e l q z t := by
  have hc : t ∈ Icc 0 (arrival a R e l q z) := Ico_subset_Icc_self ht
  refine lt_of_le_of_ne (in_range p d c hc).1 ?_
  intro he
  have e : path s a R e l q z t = length a R := by
    unfold position at he
    unfold length
    linarith
  have h := (clock p d c hc).2.2
  rw [e] at h
  exact ht.2.ne h.symm

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
