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

public import Papers.quantum_learning_and_measurement.PaperAuditNineChoice
public import Papers.quantum_learning_and_measurement.WordFamilyList

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same factor for a list of independent sensors
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordArms WordContour
    WordFamily
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {S : Stream.Spaces n}
    {X D : ∀ i, Mat (n i)} {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

theorem list_nine [∀ i, Nonempty (n i)] (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    let M₂ := max (∑ i, jStar (S i) (f t i) (D i)) (Stream.rSigma S (f t) D ^ 2)
    M₂ ≤ Stream.jAll S (f t) D ∧ Stream.jAll S (f t) D ≤ 9*M₂ := by
  have h := nine hv ht hp hf (fun _ : Unit => Ordered.sites (Function.Embedding.refl ι))
  unfold optimum at h
  rw [← Ordered.values_eq (fun _ : Unit => Function.Embedding.refl ι),list_values S (fun i =>
      (hp t ht i).1) hf, list_benchmark] at h
  exact h

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
