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

public import Papers.quantum_learning_and_measurement.WordDistanceDecision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The converse bound on the affinity at a given error
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision

theorem Record.err_lower {d : Record} (hd : d.valid) :
    (1-d.h)^2 ≤ 4*d.err*(1-d.err) := by
  let m := fun i => min (d.p i) (d.q i)
  let M := fun i => max (d.p i) (d.q i)
  have hm (i) : 0 ≤ m i := le_min (hd.1.1 i) (hd.2.1 i)
  have hM (i) : 0 ≤ M i := (hd.1.1 i).trans (le_max_left _ _)
  have he (i) : m i + M i = d.p i + d.q i := min_add_max _ _
  have hP : ∑ i, m i = 2*d.err := by
    change (∑ i, m i) = 2*((∑ i, m i)/2)
    ring
  have hQ : ∑ i, M i = 2*(1-d.err) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hd.1.2,hd.2.2,hP] at h
    linarith only [h]
  have h1 : 1-d.h = ∑ i, Real.sqrt (m i) * Real.sqrt (M i) := by
    rw [Record.h,distSq,sub_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (d.p i) (d.q i) with h | h
    · rw [show m i = _ from min_eq_left h,show M i = _ from max_eq_right h]
    · rw [show m i = _ from min_eq_right h,show M i = _ from max_eq_left h,mul_comm]
  rw [h1]
  refine (pow_le_pow_left₀ (by positivity)
    (Real.sum_sqrt_mul_sqrt_le Finset.univ hm hM) 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hm i)),
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hM i)),hP,hQ]
  exact le_of_eq (by ring)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
