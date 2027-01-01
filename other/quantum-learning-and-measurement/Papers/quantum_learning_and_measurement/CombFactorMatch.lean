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

public import Papers.quantum_learning_and_measurement.CombFactorEmbedding
public import Papers.quantum_learning_and_measurement.CombFactorPadding

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Agreement of the two descriptions of a pulse apparatus

After unpacking the private memory labels, the full amplitudes are
equal entrywise. Reference outputs live in exactly the clean flag.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

namespace Apparatus

theorem output_entry (d : Apparatus P) (κ : ℝ) (z : ℂ)
    (h : history P) (r : privateMemory P) :
    (d.process κ).output κ z h r = d.amplitude κ z h (unpackMemory P r) := by
  induction d with
  | start =>
    cases h
    cases r
    simp [process, Process.output, Process.active, Process.rest, amplitude]
  | @add P p pre u ih =>
    rcases h with ⟨b,a,h⟩
    rcases r with ⟨d,e,f⟩
    rw [process, Process.output_add, assemble_apply, ← Equiv.sum_comp (unpackMemory P).symm,
      Fintype.sum_prod_type]
    simp only [amplitude, show unpackMemory (p :: P) (d,e,f) = (d,e,f) from rfl,
      assemble_flags]
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_eq_single f]
    · rw [flagged_entry κ u z a b d e f j f, ite_eq_left rfl, ih, Equiv.apply_symm_apply]
    · intro k _ hk
      rw [flagged_entry κ u z a b d e f j k, ite_eq_right (Ne.symm hk), mul_zero]
    · simp

theorem response_eq (d : Apparatus P) (κ : ℝ) :
    ((d.device κ).response κ).top = (d.response κ).top := by
  funext z
  change ((d.process κ).response κ).top z = _
  rw [Process.response_top, response_top]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (unpackMemory P)]
  simp only [conjTranspose_apply, output_entry]

theorem rest_padded (d : Apparatus P) (κ : ℝ) :
    d.amplitude κ 1 = pad ((d.rest κ).amplitude 1) (clean P) := by
  induction d with
  | start =>
    ext i ⟨j,f⟩
    cases i
    cases j
    cases f
    simp [amplitude, pad, clean, Circuit.amplitude, rest]
  | @add P p pre u ih =>
    ext ⟨b,a,k⟩ ⟨d,e,f⟩
    simp only [amplitude, rest, Circuit.amplitude, clean, assemble_flags, ih, pad_step]
    refine sum_congr rfl (fun r _ => ?_)
    change _ * u.branch κ e 1 (b,d) (a,r) = _
    rw [u.branch_reference, u.branch_reference]
    cases e <;> rfl

theorem standby_entry (d : Apparatus P) (κ : ℝ) (t : Tester P G)
    (g : G) (r : history P) (f : flags P) :
    t.standby (d.process κ) g ((unpackMemory P).symm (r,f)) =
      if f = clean P then t.run (d.rest κ) 1 g r else 0 := by
  rw [Tester.standby, ← Process.at_reference (d.process κ) κ, Tester.run_eq]
  simp only [Matrix.mul_apply, output_entry, rest_padded, Equiv.apply_symm_apply, pad,
      Matrix.of_apply]
  by_cases h : f = clean P <;> simp [h]

end Apparatus
end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
