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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientProfile
public import Papers.quantum_learning_and_measurement.StopBridgeSide
public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredPrograms

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
variable [FiniteDimensional ℝ E] {A D : Procedures E} {F : E → ℝ}
  {K : Set (E →L[ℝ] ℝ)}
/-- `precisions` is given by `{z | ∃ r ∈ variances A g, 0 < r ∧ 1 / r = z}`. -/
def precisions (A : Procedures E) (g : E →L[ℝ] ℝ) :=
  {z | ∃ r ∈ variances A g, 0 < r ∧ 1 / r = z}

omit [FiniteDimensional ℝ E] in
theorem inverse {v : E} (hv : g v = 1) (hm : ∀ w, g w = 1 → F v ≤ F w)
    (hp : 0 < F v) (hl : IsLeast (variances A g) (1 / F v)) :
    IsGreatest (precisions A g) (unitPrecision g F) := by
  rw [precision_at hv hm]
  constructor
  · exact ⟨_,hl.1,by positivity,one_div_one_div _⟩
  rintro _ ⟨r,hr,hp',rfl⟩
  rw [← one_div_one_div (F v)]
  exact one_div_le_one_div_of_le (by positivity) (hl.2 hr)

theorem sharp (h : Benchmark D A K F) (hd : Regular D) (hg : g ≠ 0) :
    (unitPrecision g F = 0 ∧ variances A g = ∅) ∨
    (0 < unitPrecision g F ∧ IsGreatest (precisions A g) (unitPrecision g F) ∧
      unitPrecision g F ∈ precisions (Draw D) g) := by
  obtain ⟨v,hv,hm,ht⟩ := exact_variance h hd g hg
  rcases ht with ⟨hz,he⟩ | ⟨hp,hl,ha⟩
  · exact Or.inl ⟨(precision_at hv hm).trans hz,he⟩
  refine Or.inr ⟨hp.trans_eq (precision_at hv hm).symm,inverse hv hm hp hl,
    _,ha,by positivity,?_⟩
  rw [one_div_one_div,precision_at hv hm]

theorem stop_precision (T : Layout E) (hg : g ≠ 0) :
    (unitPrecision g T.value = 0 ∧ variances (MeasurablePolicy.Extended.experiments T) g = ∅) ∨
    (0 < unitPrecision g T.value ∧
      IsGreatest (precisions (MeasurablePolicy.Extended.experiments T) g) (unitPrecision g T.value)
          ∧
      unitPrecision g T.value ∈ precisions (Draw T.simple) g) := by
  rw [MeasurablePolicy.Extended.experiments_eq]
  exact sharp T.benchmark (simple T) hg

end Gradient
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
