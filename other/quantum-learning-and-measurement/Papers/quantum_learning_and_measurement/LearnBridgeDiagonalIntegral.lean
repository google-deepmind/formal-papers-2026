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

public import Papers.quantum_learning_and_measurement.LearnBridgeSynthesis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Block-diagonal integration and summation
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `pack` in block-diagonal integration and summation. -/
def pack : (Op E × Op E) →L[ℂ] Op (Q E) :=
  LinearMap.mkContinuous
    { toFun := fun p => diag p.1 p.2
      map_add' := fun p q => diag_add _ _ _ _
      map_smul' := fun _ _ => diag_smul _ _ _ } 1
    (by
      intro p
      rw [one_mul]
      exact diag_bound (norm_nonneg p) (norm_fst_le p) (norm_snd_le p))

theorem diag_integral {μ : Measure ℝ} {A B : ℝ → Op E}
    (ha : Integrable A μ) (hb : Integrable B μ) :
    (∫ t, diag (A t) (B t) ∂μ) = diag (∫ t, A t ∂μ) (∫ t, B t ∂μ) := by
  have hi := ha.prodMk hb
  have hl : (∫ t, (A t,B t) ∂μ).1 = ∫ t, A t ∂μ :=
    ((ContinuousLinearMap.fst ℂ (Op E) (Op E)).integral_comp_comm hi).symm
  have hr : (∫ t, (A t,B t) ∂μ).2 = ∫ t, B t ∂μ :=
    ((ContinuousLinearMap.snd ℂ (Op E) (Op E)).integral_comp_comm hi).symm
  change (∫ t, pack (A t,B t) ∂μ) = _
  rw [(pack (E := E)).integral_comp_comm hi, ← hl, ← hr]
  rfl

omit [CompleteSpace E] in
theorem diag_series {A B : ℕ → Op E} {U V : Op E} (ha : HasSum A U) (hb : HasSum B V) :
    (∑' n, diag (A n) (B n)) = diag U V :=
  ((ha.prodMk hb).mapL (pack (E := E))).tsum_eq


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
