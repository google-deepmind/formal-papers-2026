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

public import Papers.quantum_learning_and_measurement.LearnBridgeAdaptiveNecessary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact record laws for repeated binary experiments
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}
open ProductTest

variable {d : X → X → ℝ} {ε γ : ℝ} {S : Type*} {p : S → X → Set.Icc (0 : ℝ) 1}
  {m n : ℕ} {P : Rule.{u, 0} X}

/-- `record` is given by `Measure.sum fun t => ENNReal.ofReal (L.p t) • Measure.dirac t`. -/
def record [Fintype H] (L : Law H) : Measure H :=
  Measure.sum fun t => ENNReal.ofReal (L.p t) • Measure.dirac t

theorem record_apply [Fintype H] (L : Law H) {A : Set H} (hA : MeasurableSet A) :
    record L A = ENNReal.ofReal (L.avg (A.indicator 1)) := by
  have hpos (t) : 0 ≤ L.p t * A.indicator (1 : H → ℝ) t := by
    by_cases ht : t ∈ A <;> simp [ht,L.pos]
  rw [record,Measure.sum_apply _ hA,tsum_fintype,Law.avg,
    ENNReal.ofReal_sum_of_nonneg (fun t _ => hpos t)]
  refine sum_congr rfl fun t _ => ?_
  rw [smul_apply,Measure.dirac_apply' t hA]
  by_cases ht : t ∈ A <;> simp [ht]

instance [Fintype H] (L : Law H) : IsProbabilityMeasure (record L) where
  measure_univ := by
    rw [record_apply L MeasurableSet.univ]
    simp [Law.avg,L.total]

theorem record_success (p : Fin m → Set.Icc (0 : ℝ) 1) (risk : Data m n → ℝ) (ε : ℝ) :
    record (sample p n) {w | risk w ≤ ε} = ENNReal.ofReal (success p risk ε) := by
  rw [record_apply _ (Set.to_countable _).measurableSet,success]
  refine congrArg ENNReal.ofReal ((sample p n).avg_congr ?_)
  intro t
  by_cases h : risk t ≤ ε <;> simp [h]

/-- `Includes` is given by `∀ m n : ℕ, ∀ tests : Fin m → S, P (fun x => record (sample (vector p
tests x) n))`. -/
def Includes (P : Rule.{u, 0} X) (p : S → X → Set.Icc (0 : ℝ) 1) :=
  ∀ m n : ℕ, ∀ tests : Fin m → S, P (fun x => record (sample (vector p tests x) n))

theorem Includes.sufficient (hp : Includes P p) (hc : Calibrates p d) :
    UniformCalibration P d := by
  intro ε he
  obtain ⟨m,n,tests,out,ho⟩ := hc ε he
  refine ⟨Data m n,inferInstance,_,out,fun _ => inferInstance,hp m n tests,fun x =>
    ⟨(Set.to_countable _).measurableSet,?_⟩⟩
  rw [record_success (vector p tests x) (fun w => d x (out w))]
  exact ENNReal.ofReal_le_ofReal (ho x)


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
