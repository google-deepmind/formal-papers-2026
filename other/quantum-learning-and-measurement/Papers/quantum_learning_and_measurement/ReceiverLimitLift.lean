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

public import Papers.quantum_learning_and_measurement.ReceiverLimitFinal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transferring a centered single-readout design to every perturbed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


theorem adjustment {ys : List Sample} {y : Direction → ℝ} {ε : ℝ}
    (h : Settings (old ys) y) (he : permitted ε ys) (q : Fit) :
    ∃ e, |e| ≤ (ys.length:ℝ)*(6*ε) ∧
      Program arbitrary q ys (fun d => y (shift q d) + d.signal*e) := by
  induction ys generalizing y with
  | nil =>
    cases h
    refine ⟨0,by simp,?_⟩
    simp only [mul_zero,add_zero]
    exact .nil
  | cons p ys ih =>
    change Settings (p.old :: old ys) y at h
    cases h with
    | @cons _ _ y z ht =>
      obtain ⟨e,hh,hp⟩ := ih ht (permitted_tail he)
      refine ⟨delta z p + e,?_,?_⟩
      · rw [List.length_cons,Nat.cast_add_one]
        exact (abs_add_le _ _).trans ((add_le_add (rate_error (he _ List.mem_cons_self) _) hh
          ).trans_eq (by ring))
      · have ha := Program.cons (p := p) z (show arbitrary p.old z from trivial) hp
        convert ha using 1
        funext d
        simp only [split_rate]
        ring

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
