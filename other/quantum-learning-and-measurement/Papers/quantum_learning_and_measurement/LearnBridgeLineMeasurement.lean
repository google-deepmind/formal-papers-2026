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

public import Papers.quantum_learning_and_measurement.LearnBridgeLinePairs
public import Papers.quantum_learning_and_measurement.LearnBridgeLawDefect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurement of a random output vector, with the random label forgotten
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}
open ProductTest
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Ω : Type} [Fintype Ω] (D : Setting H G)

omit [CompleteSpace H] in
theorem squared_norm {f : Seed → H} (h : MemLp f 2 seeds) :
    ‖h.toLp f‖^2 = ∫ g, ‖f g‖^2 ∂seeds := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  refine Eq.trans (b := inner ℂ (h.toLp f) (h.toLp f)) ?_ ?_
  · rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with g hg
  rw [hg,inner_self_eq_norm_sq_to_K]
  norm_cast

omit [CompleteSpace H] in
theorem mixed_root {f q : Seed → H} (hf : MemLp f 2 seeds) (hq : MemLp q 2 seeds) :
    (√(∫ g, ‖f g‖^2 ∂seeds) - √(∫ g, ‖q g‖^2 ∂seeds))^2 ≤
      ∫ g, ‖f g - q g‖^2 ∂seeds := by
  change _ ≤ ∫ g, ‖(f-q) g‖^2 ∂seeds
  rw [← squared_norm hf,← squared_norm hq,← squared_norm (hf.sub hq),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),hf.toLp_sub hq,
    ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _

/-- Fields of `Readout` for measurement of a random output vector, with the random label
forgotten: `test`, `total`. -/
structure Readout (H F Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype Ω] where
  /-- `Readout.test` has type `Ω → H →L[ℂ] F`. -/
  test : Ω → H →L[ℂ] F
  /-- `Readout.total` has type `∀ v, ∑ y, ‖test y v‖^2 = ‖v‖^2`. -/
  total : ∀ v, ∑ y, ‖test y v‖^2 = ‖v‖^2

namespace Readout

variable (A : Readout H F Ω)

omit [CompleteSpace H] [CompleteSpace F] in
theorem small (y : Ω) (v : H) : ‖A.test y v‖ ≤ ‖v‖ :=
  le_of_sq_le_sq ((single_le_sum (f := fun y => ‖A.test y v‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ y)).trans_eq (A.total _)) (norm_nonneg _)

/-- Fields of `Prepared` for measurement of a random output vector, with the random label
forgotten: `strong`, `unit`. -/
structure Prepared (v : Seed → H) : Prop where
  /-- `Prepared.strong` has type `StronglyMeasurable v`. -/
  strong : StronglyMeasurable v
  /-- `Prepared.unit` has type `∀ g, ‖v g‖ = 1`. -/
  unit : ∀ g, ‖v g‖ = 1

variable {v w : Seed → H}

omit [CompleteSpace H] [CompleteSpace F] in
theorem branch_mem (hv : Prepared v) (y : Ω) :
    MemLp (fun g => A.test y (v g)) 2 seeds :=
  MemLp.of_bound ((A.test y).continuous.comp_stronglyMeasurable hv.strong).aestronglyMeasurable
    1 (Eventually.of_forall fun g => (A.small y _).trans_eq (hv.unit g))

omit [CompleteSpace H] [CompleteSpace F] in
theorem branch_sq (hv : Prepared v) (y : Ω) :
    Integrable (fun g => ‖A.test y (v g)‖^2) seeds :=
  (A.branch_mem hv y).integrable_norm_pow (p := 2) (by decide)

/-- `observed` in measurement of a random output vector, with the random label forgotten. -/
def observed (hv : Prepared v) : Law Ω where
  p y := ∫ g, ‖A.test y (v g)‖^2 ∂seeds
  pos y := integral_nonneg fun _ => sq_nonneg _
  total := by
    rw [← integral_finsetSum _ fun y _ => A.branch_sq hv y]
    simp [A.total,hv.unit]

omit [CompleteSpace H] [CompleteSpace F] in
theorem contracted (hv : Prepared v) (hw : Prepared w) :
    (A.observed hv).distance (A.observed hw) ≤ ∫ g, ‖v g - w g‖^2 ∂seeds := by
  refine (sum_le_sum fun y _ => mixed_root (A.branch_mem hv y) (A.branch_mem hw y)).trans_eq ?_
  erw [← integral_finsetSum _ fun y _ =>
    ((A.branch_mem hv y).sub (A.branch_mem hw y)).integrable_norm_pow (p := 2) (by decide)]
  simp only [Pi.sub_apply,← map_sub,A.total]

end Readout

theorem Setting.prepared (n : ℤ) (x : ℝ) :
    Readout.Prepared (fun g => D.out g n x 1) :=
  ⟨D.out_measurable n x,fun g => D.out_unit g n x zero_le_one⟩


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
