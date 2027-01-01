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

public import Papers.quantum_learning_and_measurement.StopBridgeGeometry
public import Papers.quantum_learning_and_measurement.StopBridgeOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open StopTail

/-- `budget` is given by `{x | x.1 ^ 2 + ∑ i, x.2 i ^ 2 ≤ 1}`. -/
def budget (ι : Type) [Fintype ι] : Set (ℝ × (ι → ℝ)) :=
  {x | x.1 ^ 2 + ∑ i, x.2 i ^ 2 ≤ 1}

theorem budget_compact (ι : Type) [Fintype ι] : IsCompact (budget ι) := by
  have hc : IsClosed (budget ι) := isClosed_le (by fun_prop) continuous_const
  apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_pi_infinite (s := fun _ : ι => Set.Icc (-1 : ℝ) 1)
      fun _ => isCompact_Icc)).of_isClosed_subset hc
  rintro ⟨r, c⟩ h
  change r ^ 2 + ∑ i, c i ^ 2 ≤ 1 at h
  have hs : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · change -1 ≤ r ∧ r ≤ 1
    constructor <;> nlinarith
  · intro i
    have hi := single_le_sum (f := fun j => c j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    change -1 ≤ c i ∧ c i ≤ 1
    constructor <;> nlinarith [sq_nonneg r]

/-- `extendLaw` is given by `if h : j < n then q ⟨j, h⟩ else 0`. -/
def extendLaw {n : ℕ} (q : Fin n → ℝ) (j : ℕ) := if h : j < n then q ⟨j, h⟩ else 0

theorem extendLaw_isLaw {n : ℕ} {q : Fin n → ℝ} (hq : q ∈ lottery (Fin n)) :
    IsLaw n (extendLaw q) := by
  constructor
  · intro j hj
    simpa only [extendLaw, dite_eq_left hj] using hq.1 ⟨j, hj⟩
  · unfold extendLaw
    rw [← sum_fin_eq_sum_range q]
    exact hq.2

theorem restrict_lottery {n : ℕ} {q : ℕ → ℝ} (hq : IsLaw n q) :
    (fun i : Fin n => q i) ∈ lottery (Fin n) := by
  exact ⟨fun i => hq.nonneg i i.isLt, (sum_range q).symm.trans hq.mass⟩

theorem extendLaw_continuous (n : ℕ) : Continuous (@extendLaw n) := by
  apply continuous_pi
  intro j
  by_cases hj : j < n
  · simp only [extendLaw, dite_eq_left hj]
    exact continuous_apply _
  · simp only [extendLaw, dite_eq_right hj]
    exact continuous_const

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Gate.probe_compact (a : Gate E) : CompactSpace a.Probe := by
  change CompactSpace ↥{u : CombFactor.Ket a.space | ‖u‖ = 1}
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : CombFactor.Ket a.space) 1

theorem Block.controls_compact (b : Block E) : CompactSpace b.Controls := by
  let : ∀ j, CompactSpace (b.gates j).Probe := fun j => (b.gates j).probe_compact
  infer_instance

variable [FiniteDimensional ℝ E]

theorem Gate.slope_continuous (a : Gate E) : Continuous a.slope := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous fun u : a.Probe => (a.expect u v).re
  simp only [Gate.expect, mulVec, dotProduct]
  fun_prop

theorem Gate.gain_continuous (a : Gate E) : Continuous a.gain :=
  (a.slope_continuous.comp (continuous_apply false)).sub
    (a.slope_continuous.comp (continuous_apply true))

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
