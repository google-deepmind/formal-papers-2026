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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionUniversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A convex performance requirement for a yes or no answer
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `asks` is given by `{p | c ≤ p.2 true-p.1 true}`. -/
def asks (c : ℝ) : Set (Pair Bool) := {p | c ≤ p.2 true-p.1 true}

theorem asks_closed (c : ℝ) : IsClosed (asks c) :=
  isClosed_le continuous_const (by fun_prop)

theorem asks_convex (c : ℝ) : Convex ℝ (asks c) := by
  intro p hp q hq a b ha hb ht
  change c ≤ p.2 true - p.1 true at hp
  change c ≤ q.2 true - q.1 true at hq
  change c ≤ (a*p.2 true + b*q.2 true) - (a*p.1 true + b*q.1 true)
  calc
    _ = a*c+b*c := by rw [← add_mul,ht,one_mul]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb]

theorem bool_identity {p q : Bool → ℝ} (hp : Law p) (hq : Law q) :
    (q true - p true)^2 + affinity p q ^ 2 +
      (Real.sqrt (p true)*Real.sqrt (p false) -
       Real.sqrt (q true)*Real.sqrt (q false))^2 = 1 := by
  have ha := hp.2
  have hb := hq.2
  rw [Fintype.sum_bool] at ha hb
  have he : affinity p q = Real.sqrt (p true)*Real.sqrt (q true) +
      Real.sqrt (p false)*Real.sqrt (q false) := Fintype.sum_bool _
  rw [he,add_sq (Real.sqrt (p true)*Real.sqrt (q true)),
    sub_sq (Real.sqrt (p true)*Real.sqrt (p false))]
  simp only [mul_pow,Real.sq_sqrt (hp.1 _),Real.sq_sqrt (hq.1 _)]
  have hx : p false = 1-p true := by linarith only [ha]
  have hy : q false = 1-q true := by linarith only [hb]
  rw [hx,hy]
  ring

theorem contrast {p q : Bool → ℝ} {t : ℝ} (hp : Law p) (hq : Law q)
    (ht : 0 ≤ t) (hu : t ≤ π / 2) (h : Real.cos t ≤ affinity p q) :
    q true-p true ≤ Real.sin t := by
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [Real.pi_pos],hu⟩)
  have hv := pow_le_pow_left₀ hc h 2
  apply le_of_sq_le_sq _ (Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith))
  have hz := bool_identity hp hq
  linarith only [hz,hv,Real.sin_sq_add_cos_sq t,
    sq_nonneg (Real.sqrt (p true)*Real.sqrt (p false) -
             Real.sqrt (q true)*Real.sqrt (q false))]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
