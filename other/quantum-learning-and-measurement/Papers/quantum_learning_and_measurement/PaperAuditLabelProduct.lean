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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseJoint
public import Papers.quantum_learning_and_measurement.GuardedPhaseFinite
public import Papers.quantum_learning_and_measurement.ResetBridgeLabelProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent scores at unequal channels
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Stream
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

/-- `law` is given by `∏ j, (s j).p (z j)`. -/
def law (z : ι → Λ) := ∏ j, (s j).p (z j)
/-- `score` is given by `(s i).score (z i)`. -/
def score (i : ι) (z : ι → Λ) := (s i).score (z i)

theorem nonnegative (z : ι → Λ) : 0 ≤ law s z :=
  Finset.prod_nonneg fun i _ => ((s i).positive (z i)).le

variable [DecidableEq ι]

theorem factor (f : ι → Λ → ℝ) :
    (∑ z : ι → Λ, law s z * ∏ j, f j (z j)) =
    ∏ j, ∑ a, (s j).p a * f j a := by
  simp only [law,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => Λ) (fun i a => (s i).p a * f i a)).symm

theorem mass : ∑ z : ι → Λ, law s z = 1 := by
  simpa only [Finset.prod_const_one,mul_one,Source.mass] using factor s (fun _ _ => 1)

omit [DecidableEq n] in
theorem independent_expansion (w : ι → Λ → ℝ) (Z : ι → Λ → Mat n) :
    (∑ z : ι → Λ, (∏ j, w j (z j)) • tensor (fun j => Z j (z j))) =
      tensor (fun j => ∑ a, w j a • Z j a) := by
  ext x t
  simp only [Matrix.sum_apply,Matrix.smul_apply,tensor_apply,
    Complex.real_smul,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => Λ)
    (fun i z => (w i z : ℂ) * Z i z (x i) (t i))).symm

omit [Fintype Λ] in
theorem selected_product (i : ι) (z : ι → Λ) (f : ι → Λ → ℝ) (g : Λ → ℝ) :
    (∏ j, f j (z j)) * g (z i) =
    ∏ j, (f j (z j) * if j = i then g (z j) else 1) := by
  rw [Finset.prod_mul_distrib]
  simp

end QuantumLearning.PaperAudit.Independent

end

end Papers.quantum_learning_and_measurement
