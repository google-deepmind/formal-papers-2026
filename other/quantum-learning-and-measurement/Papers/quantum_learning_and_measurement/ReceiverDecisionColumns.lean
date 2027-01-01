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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing the second amplitude so that a pair of state vectors has the required overlap
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {A : Type*} [Fintype A] {p q : A → ℝ} {t : ℝ}

/-- `ratio` is given by `Real.cos t / affinity p q`. -/
def ratio (p q : A → ℝ) (t : ℝ) := Real.cos t / affinity p q
/-- `residual` is given by `Real.sqrt (1-r^2)`. -/
def residual (r : ℝ) := Real.sqrt (1-r^2)

theorem factors (h : Real.cos t ≤ affinity p q) (ht : 0 ≤ t) (hu : t ≤ π / 2) :
    let r := ratio p q t
    0 ≤ r ∧ r ≤ 1 ∧ r^2+(residual r)^2 = 1 ∧ r * affinity p q = Real.cos t := by
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [Real.pi_pos],hu⟩)
  have hp := affinity_nonneg p q
  rcases hp.eq_or_lt with he|he
  · have hz : Real.cos t = 0 := le_antisymm (h.trans he.ge) hc
    simp [ratio,residual,hz]
  · have ha := div_nonneg hc he.le
    have hb := (div_le_one he).mpr h
    refine ⟨ha,hb,?_,div_mul_cancel₀ _ he.ne'⟩
    rw [residual,Real.sq_sqrt (sub_nonneg.mpr (by
      simpa only [one_pow,ratio] using pow_le_pow_left₀ ha hb 2))]
    ring

/-- `rcol` is given by `(r * Real.sqrt (q i) - Real.cos t * Real.sqrt (p i))/Real.sin t`. -/
def rcol (p q : A → ℝ) (t r : ℝ) (i : A) :=
  (r * Real.sqrt (q i) - Real.cos t * Real.sqrt (p i))/Real.sin t
/-- `scol` is given by `residual r * Real.sqrt (q i)/Real.sin t`. -/
def scol (q : A → ℝ) (t r : ℝ) (i : A) :=
  residual r * Real.sqrt (q i)/Real.sin t

theorem cross_zero (hp : Law p) {r : ℝ} (hr : r * affinity p q = Real.cos t) :
    (∑ i, Real.sqrt (p i) * rcol p q t r i) = 0 := by
  calc
    _ = (r*affinity p q - Real.cos t*(∑ i, p i))/Real.sin t := by
      unfold affinity
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [rcol,div_eq_mul_inv]
      linear_combination (-Real.cos t / Real.sin t) * Real.sq_sqrt (hp.1 i)
    _ = _ := by rw [hr,hp.2,mul_one,sub_self,zero_div]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
