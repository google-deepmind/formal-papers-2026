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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantContact

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}
omit [Fintype α] in
theorem recover (F : Time → Mat α) (b : Bool) (hr : r ≠ 0) :
    F (some b) = F none + r • slope F b r := by
  rw [slope,smul_inv_smul₀ hr,add_sub_cancel]

omit [Fintype α] [Fintype β] in
theorem slope_tensor (F : Time → Mat α) (G : Time → Mat β) (b : Bool) (hr : r ≠ 0) :
    slope (fun x => F x ⊗ₖ G x) b r =
      slope F b r ⊗ₖ G none + F none ⊗ₖ slope G b r + r • (slope F b r ⊗ₖ slope G b r) := by
  change r⁻¹ • (F (some b) ⊗ₖ G (some b) - F none ⊗ₖ G none) = _
  rw [recover F b hr,recover G b hr]
  apply (inv_smul_eq_iff₀ hr).mpr
  simp only [add_kronecker,kronecker_add,smul_kronecker,kronecker_smul]
  module

omit [Fintype α] [Fintype β] in
theorem slope_difference (F : Time → Mat α) (G : Time → Mat β) (h : Close t u δ) :
    slope (fun x => F x ⊗ₖ G x) false t - slope (fun x => F x ⊗ₖ G x) true u =
      (slope F false t - slope F true u) ⊗ₖ G none +
      F none ⊗ₖ (slope G false t - slope G true u) +
      (t • (slope F false t ⊗ₖ slope G false t) -
        u • (slope F true u ⊗ₖ slope G true u)) := by
  rw [slope_tensor _ _ _ h.ne₁,slope_tensor _ _ _ h.ne₂,sub_left,sub_right]
  abel

omit [Fintype α] [Fintype β] in
theorem slope_bound (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hf : Within Z (F none) k) (hg : Within R (G none) l)
    {b : Bool} (h₁ : Within Z (slope F b r) k) (h₂ : Within R (slope G b r) l)
    (hz : Z.PosSemidef) (hr : R.PosSemidef)
    (hne : r ≠ 0) (hle : |r| ≤ 1) :
    Within (Z ⊗ₖ R) (slope (fun x => F x ⊗ₖ G x) b r) (4*k*l) := by
  rw [slope_tensor _ _ _ hne]
  have h := ((h₁.tensor hg).add (hf.tensor h₂)).add ((h₁.tensor h₂).mul r)
  refine h.widen (hz.kronecker hr) ?_
  nlinarith only [mul_nonneg hk hl,mul_le_mul_of_nonneg_right hle (mul_nonneg hk hl)]

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
