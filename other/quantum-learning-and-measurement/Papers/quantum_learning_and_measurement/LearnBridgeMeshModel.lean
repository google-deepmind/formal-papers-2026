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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshVector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A proper spectral model supported on the prescribed mesh
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum

variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

variable {X : Grid A ι} (hx : X ∈ feasible A ι M s)

open scoped Classical in
/-- `realization` has type `Model ι M s` in A proper spectral model supported on the prescribed
mesh. -/
def realization : Model ι M s :=
  let P : Spectrum ι M := ⟨law X,inferInstance,(mass X s).trans hx,
    columns X,columns_strong X,normalized X⟩
  ⟨P,⟨(discrete X).integrable _,(moment X s).le.trans hx⟩,discrete X⟩

open scoped Classical in
theorem realizes (i j : ι) (g : ℝ → ℂ) :
    (∫ w, g w * (realization hx).val.entry i j w ∂(realization hx).val.ν) =
      ∑ a : A, g a.val * inner ℂ (X a i) (X a j) := by
  change (∫ w, g w * inner ℂ (columns X i w) (columns X j w) ∂law X) = _
  rw [integrate]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_smul_comm,coefficient_at]

open scoped Classical in
theorem mode_eq (i j : ι) (n : ℤ) :
    (realization hx).val.mode i j n = coefficient X i j n :=
  realizes hx i j fun w => (weight n w:ℂ)

open scoped Classical in
theorem kernel_eq (i j : ι) (t : ℝ) :
    (realization hx).val.kernel i j t = covariance X i j t :=
  realizes hx i j fun w => wave (-w) t

open scoped Classical in
theorem supported :
    ∀ᵐ w ∂(realization hx).val.ν, w ∈ A :=
  ae X fun a _ => a.property


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
