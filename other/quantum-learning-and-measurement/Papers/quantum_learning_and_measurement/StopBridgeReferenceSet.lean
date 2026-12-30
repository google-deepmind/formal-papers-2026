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

public import Papers.quantum_learning_and_measurement.StopBridgeReference

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type} [Fintype Ω]

namespace Reference
variable (R : Reference E Ω)

/-- `reports` is given by `{Y | (∑ i, Y i * R.Q i 0) = 0 ∧ second Y R.Q ≤ 1 ∧ ∀ i, R.Q i 0 = 0 → Y
i = 0}`. -/
def reports : Set (Ω → ℝ) := {Y | (∑ i, Y i * R.Q i 0) = 0 ∧
    second Y R.Q ≤ 1 ∧ ∀ i, R.Q i 0 = 0 → Y i = 0}

/-- `gradient` is given by `∑ i, Y i • R.D i`. -/
def gradient (Y : Ω → ℝ) := ∑ i, Y i • R.D i
/-- `responses` is given by `R.gradient '' R.reports`. -/
def responses := R.gradient '' R.reports

theorem component_bound {Y : Ω → ℝ} (hy : Y ∈ R.reports) (i : Ω) :
    |Y i| ≤ √(1 / R.Q i 0) := by
  rcases (R.positive i).eq_or_lt with he | hp
  · rw [hy.2.2 i he.symm,abs_zero]
    exact Real.sqrt_nonneg _
  have hi : Y i ^ 2 * R.Q i 0 ≤ 1 :=
    (single_le_sum (f := fun j => Y j ^ 2 * R.Q j 0)
      (fun j _ => mul_nonneg (sq_nonneg _) (R.positive j)) (mem_univ i)).trans hy.2.1
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (le_div_iff₀ hp).mpr hi)

theorem compact : IsCompact R.reports := by
  have ht : IsClosed {Y : Ω → ℝ | (∑ i, Y i * R.Q i 0) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hs : IsClosed {Y : Ω → ℝ | second Y R.Q ≤ 1} :=
    isClosed_le (by unfold second; fun_prop) continuous_const
  have hn : IsClosed {Y : Ω → ℝ | ∀ i, R.Q i 0 = 0 → Y i = 0} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    by_cases hi : R.Q i 0 = 0
    · simp only [hi,forall_true_left]
      exact isClosed_eq (continuous_apply i) continuous_const
    · simp [hi]
  have hc : IsClosed R.reports := ht.inter (hs.inter hn)
  exact (isCompact_pi_infinite
    (s := fun i => Set.Icc (-√(1 / R.Q i 0)) (√(1 / R.Q i 0)))
    (fun _ => isCompact_Icc)).of_isClosed_subset hc fun _ hy i =>
      abs_le.mp (R.component_bound hy i)

theorem gradient_apply (Y : Ω → ℝ) (v : E) :
    R.gradient Y v = ∑ i, Y i * deriv (line v (R.Q i)) 0 := by
  change ContinuousLinearMap.apply ℝ ℝ v (∑ i, Y i • R.D i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [(R.slope i v).deriv]; rfl

theorem moments {Y : Ω → ℝ} (hy : Y ∈ R.reports) : Moments R.Q Y (R.gradient Y) :=
  ⟨hy.1,hy.2.1,fun v => (R.gradient_apply Y v).symm⟩

/-- `normalized` is given by `R.score v i / √(R.info v)`. -/
def normalized (v : E) (i : Ω) := R.score v i / √(R.info v)

theorem normalized_mem (v : E) : R.normalized v ∈ R.reports := by
  refine ⟨?_,?_,fun i hi => by simp [normalized,score,hi]⟩
  · simp only [normalized,div_mul_eq_mul_div,← Finset.sum_div,R.centered,zero_div]
  · have he : second (R.normalized v) R.Q = R.info v / R.info v := by
      simp only [second,normalized,div_pow,Real.sq_sqrt (R.nonnegative v),
        div_mul_eq_mul_div,← Finset.sum_div]
      exact congrArg (· / R.info v) (R.second_score v)
    rw [he]
    by_cases hz : R.info v = 0
    · simp [hz]
    rw [div_self hz]

theorem supported (v : E) : R.gradient (R.normalized v) v = √(R.info v) := by
  rw [R.gradient_apply]
  simp only [normalized,div_mul_eq_mul_div,← Finset.sum_div,R.directional]
  change R.info v / √(R.info v) = _
  exact Real.div_sqrt

theorem supports : Supports R.responses R.info := by
  refine ⟨R.compact.image (by unfold gradient; fun_prop), ?_, fun v =>
    ⟨_,⟨_, R.normalized_mem v, rfl⟩, R.supported v⟩⟩
  rintro _ ⟨Y,hy,rfl⟩ v
  have hm := R.moments hy
  have hb := R.lawBound.score (hm.calibrated R.law) v
  rw [risk,hm.variance] at hb
  exact hb.trans (mul_le_of_le_one_left (R.nonnegative v) hm.budget)

end Reference
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
