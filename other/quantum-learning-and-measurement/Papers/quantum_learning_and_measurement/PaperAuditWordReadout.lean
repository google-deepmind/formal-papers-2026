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

public import Papers.quantum_learning_and_measurement.PaperAuditWordPin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two descriptions of the benchmark agree exactly
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperAudit.Output
open QuantumLearning.WordFamily
open QuantumLearning.WordSpectral (operators squareRoot effect_entry)


variable {ι Ω : Type} {n : ι → Type} {o d A : Ω → Type}
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  [Fintype Ω] [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  [∀ w, Fintype (A w)] [∀ w, Fintype (o w)] [∀ w, Fintype (d w)]

/-- One can use a record register and measure it in the fixed record basis.
No condition is imposed on the trace of an individual branch. -/
theorem equivalent [∀ w, DecidableEq (A w)]
    (H : ∀ w, A w → Mat (Row n (slots w))) :
    Test slots S H ↔
      ∃ K : Branches n slots A (fun w => Row n (slots w)), Normalized slots S K ∧
        H = induced K (fun _ => pin) := by
  constructor
  · intro h
    obtain ⟨K,hn,hx⟩ := lift h
    refine ⟨K,hn,?_⟩
    funext w y
    apply recover
    intro X
    unfold induced
    rw [move, pin_trace, hx]
  · rintro ⟨K,hn,rfl⟩
    exact read hn (fun _ y => pin_pos y) (fun _ => pin_one)

end QuantumLearning.PaperAudit.Output

end

end Papers.quantum_learning_and_measurement
