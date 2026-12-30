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

public import Papers.quantum_learning_and_measurement.PaperWitnessCopies
public import Papers.quantum_learning_and_measurement.PaperAuditNineHomogeneous

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! S3. On two copies of a qubit source, the Fisher information exceeds one.
The same derivative enters the optimization and the two physical readouts. -/

open Matrix Phase Phase.Metrology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Devices
open CombFactor

theorem two_copy_ninth :
    499/250 ≤ pairInfo ∧
    Reset.Precision.design (S 0) (state 0 0) (D 0) 2 ≤ pairInfo ∧
    pairInfo ≤ 9 * Reset.Precision.design (S 0) (state 0 0) (D 0) 2 := by
  have h := Reset.Precision.factor_nine (M := 2) (f := fun x => state x 0) (traceFree 0)
    (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    (fun x _ => physical x 0) (tangent 0) (by decide)
  dsimp only at h
  rw [lawValues_eq (S 0) 2 (physical 0 0).1 (tangent 0)] at h
  exact ⟨precise.1,h⟩

theorem receiver_on_two_copies :
    ∃ (r : Tester (P 0) (history (P 0))) (E : Bit → Mat Bit) (a b : Arm (P 0)) (u : ℂ),
      (∀ i, (E i).PosSemidef) ∧ (∑ i, E i) = 1 ∧ u * conj u = 1 ∧
      499/250 ≤ pairInfo ∧
      bitInformation (fun x => circuitAccept a b u 2 (device x 0) 1) 0 =
      bitInformation (fun x => parallelAccept a b u (M := 2) (by decide) (device x 0) 1) 0 ∧
      pairInfo ≤ 9 * max (repeatedInformation 2 r E (fun x => device x 0) (fun _ => 1) 0)
        (bitInformation (fun x => circuitAccept a b u 2 (device x 0) 1) 0) := by
  obtain ⟨r,E,a,b,u,j,hE,h1,hu,_,_,hs,hp,_,_,hb⟩ :=
    Reset.Precision.receiver_nine (M := 2) (c := fun x => device x 0)
      (z := fun _ => 1) (input 0) (output 0)
      (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
      (fun x _ => (device_spec x 0 1).1) (device_tangent 0) (by decide)
  refine ⟨r,E,a,b,u,hE,h1,hu,two_copy_ninth.1,hs.trans hp.symm,?_⟩
  rw [(device_spec 0 0 1).2] at hb
  rw [hs]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

end QuantumLearning.PaperWitness.Devices
end

end Papers.quantum_learning_and_measurement
