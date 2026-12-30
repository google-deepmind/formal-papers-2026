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

public import Papers.quantum_learning_and_measurement.LearnBridgeChannelJet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Norm control and integration for finite classical randomization
-/

open MeasureTheory Finset
noncomputable section
namespace QuantumLearning.Control

/-- Fields of `Lottery` for norm control and integration for finite classical randomization:
`weight`, `nonneg`, `total`. -/
structure Lottery (ι : Type*) [Fintype ι] where
  /-- `Lottery.weight` has type `ι → ℝ`. -/
  weight : ι → ℝ
  /-- `Lottery.nonneg` has type `∀ i, 0 ≤ weight i`. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- `Lottery.total` has type `∑ i, weight i = 1`. -/
  total : ∑ i, weight i = 1

namespace Lottery

variable {ι : Type*} [Fintype ι] (p : Lottery ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : ι → V} {c : ℝ}

/-- `average` is given by `∑ i, p.weight i • f i`. -/
def average (f : ι → V) := ∑ i, p.weight i • f i

theorem constant (c : V) : p.average (fun _ => c) = c := by
  rw [average, ← Finset.sum_smul, p.total, one_smul]

theorem add (f g : ι → V) : p.average (fun i => f i + g i) = p.average f + p.average g := by
  simp only [average, smul_add, sum_add_distrib]

theorem sub (f g : ι → V) : p.average (fun i => f i - g i) = p.average f - p.average g := by
  simp only [average, smul_sub, sum_sub_distrib]

theorem map (L : V →L[ℝ] W) (f : ι → V) :
    L (p.average f) = p.average (fun i => L (f i)) := by
  simp only [average, map_sum, map_smul]

theorem norm (hc : ∀ i, ‖f i‖ ≤ c) : ‖p.average f‖ ≤ c := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, p.weight i * c := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hc i) (p.nonneg i)
    _ = c := by rw [← sum_mul, p.total, one_mul]

theorem norm_sub (hc : ∀ i, ‖f i - g i‖ ≤ c) : ‖p.average f - p.average g‖ ≤ c := by
  rw [← p.sub]
  exact p.norm hc

theorem integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ι → α → V}
    (hg : ∀ i, Integrable (g i) μ) :
    (∫ t, p.average (fun i => g i t) ∂μ) = p.average (fun i => ∫ t, g i t ∂μ) := by
  unfold average
  rw [integral_finsetSum (f := fun i t => p.weight i • g i t) _ (fun i _ => (hg i).smul (p.weight
      i))]
  simp only [integral_smul]


end Lottery
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
