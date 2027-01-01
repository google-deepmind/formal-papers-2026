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

public import Papers.quantum_learning_and_measurement.StopBridgeSideExample

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι Ω : Type} [Fintype ι] [Fintype Ω]
  {Q : ι → E → ℝ} {P : Ω → E → ℝ}
  {Y : ι → ℝ} {Z : Ω → ℝ} {g h : E → ℝ} {a b : ℝ}

/-- A centered statistic with its actual second moment and all first derivatives. -/
structure Measured (Q : ι → E → ℝ) (Y : ι → ℝ) (g : E → ℝ) (a : ℝ) : Prop where
  /-- `Measured.law` has type `Law Q`. -/
  law : Law Q
  /-- `Measured.centered` has type `∑ i, Y i * Q i 0 = 0`. -/
  centered : ∑ i, Y i * Q i 0 = 0
  /-- `Measured.cost` has type `second Y Q = a`. -/
  cost : second Y Q = a
  /-- `Measured.response` has type `∀ v, ∑ i, Y i * deriv (line v (Q i)) 0 = g v`. -/
  response : ∀ v, ∑ i, Y i * deriv (line v (Q i)) 0 = g v

namespace Measured

theorem risk_eq (hy : Measured Q Y g a) : risk Q Y = a := by
  simp only [risk,variance,mean,observe,line,zero_smul,hy.centered,sub_zero]
  exact hy.cost

theorem calibrated (hy : Measured Q Y g a) {G : E →L[ℝ] ℝ} (he : ∀ v, g v = G v) :
    Calibrated Q Y G := fun v =>
  ((hy.law.smooth v).mean_deriv Y).congr_deriv ((hy.response v).trans (he v))

theorem scale (hy : Measured Q Y g a) (r : ℝ) :
    Measured Q (fun i => r * Y i) (fun v => r * g v) (r^2 * a) := by
  refine ⟨hy.law,?_,?_,fun v => ?_⟩
  · simp only [mul_assoc,← Finset.mul_sum,hy.centered,mul_zero]
  · simp only [second,mul_pow,mul_assoc,← Finset.mul_sum]
    exact congrArg (_ * ·) hy.cost
  · simp only [mul_assoc,← Finset.mul_sum,hy.response]

theorem pair_first (hp : Law P)
    (hy : Measured Q Y g a) (hz : Measured P Z h b) (r c : ℝ) :
    ∑ p, statistic Y Z r c p * independent Q P p 0 = 0 := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, ∑ y, (r * (Y i * Q i 0) * P y 0 + c * Q i 0 * (Z y * P y 0)) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ =>
        by unfold statistic independent chain; ring
    _ = _ := by
      simp only [sum_add_distrib, ← Finset.mul_sum, hp.total, hz.centered, hy.centered,
        mul_one,mul_zero,add_zero]

theorem pair_second (hq : Law Q) (hp : Law P)
    (hz : Measured P Z h b) (Y : ι → ℝ) (r c : ℝ) :
    second (statistic Y Z r c) (independent Q P) =
      r^2 * second Y Q + c^2 * second Z P := by
  rw [second,Fintype.sum_sigma]
  calc
    _ = ∑ i, ∑ y, (r^2 * (Y i ^ 2 * Q i 0) * P y 0 +
        (2*r*c*Y i*Q i 0) * (Z y * P y 0) + (c^2 * (Z y^2 * P y 0)) * Q i 0) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ =>
        by unfold statistic independent chain; ring
    _ = _ := by
      simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.total, hq.total,
        hz.centered,mul_one,mul_zero,add_zero,second]

theorem pair_response (hq : Law Q) (hp : Law P)
    (hy : Measured Q Y g a) (hz : Measured P Z h b) (r c : ℝ) (v : E) :
    ∑ p, statistic Y Z r c p * deriv (line v (independent Q P p)) 0 =
      r * g v + c * h v := by
  rw [Fintype.sum_sigma]
  let a := fun i => deriv (line v (Q i)) 0
  let b := fun y => deriv (line v (P y)) 0
  calc
    _ = ∑ i, ∑ y, (r * (Y i * a i) * P y 0 + r * Y i * Q i 0 * b y +
        c * a i * (Z y * P y 0) + c * (Z y * b y) * Q i 0) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
      unfold independent
      rw [(hq.chain_diff (fun _ => hp) v ⟨i,y⟩).deriv]
      unfold statistic a b
      ring
    _ = _ := by
      simp only [a,b,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
        hq.total,hp.total,hp.stationary,hz.centered,hz.response,hy.response,
        mul_one,mul_zero,add_zero]

theorem pair (hy : Measured Q Y g a) (hz : Measured P Z h b) (r : ℝ) :
    Measured (independent Q P) (fun p => r * Y p.1 + Z p.2)
      (fun v => r * g v + h v) (r^2 * a + b) := by
  have hs : statistic Y Z r 1 = (fun p => r * Y p.1 + Z p.2) := by
    ext p; simp only [statistic,one_mul]
  rw [← hs]
  refine ⟨hy.law.independent hz.law,pair_first hz.law hy hz r 1,?_,fun v => ?_⟩
  · rw [pair_second hy.law hz.law hz,hy.cost,hz.cost,one_pow,one_mul]
  · rw [pair_response hy.law hz.law hy hz,one_mul]

theorem mix {Ω : ι → Type} [∀ i, Fintype (Ω i)] {R : ∀ i, Ω i → E → ℝ}
    {X : ∀ i, Ω i → ℝ} {G : ι → E → ℝ} {M : ι → ℝ}
    (hx : ∀ i, Measured (R i) (X i) (G i) (M i))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    Measured (mixed w R) (tagged X) (fun v => ∑ i, w i * G i v) (∑ i, w i * M i) := by
  have hl := fun i => (hx i).law
  refine ⟨Law.mix hl hw ht,?_,?_, fun v => ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [mixed, tagged, mul_left_comm (X _ _) (w _), ← Finset.mul_sum,
      fun i => (hx i).centered, mul_zero, sum_const_zero]
  · rw [second, Fintype.sum_sigma]
    simp only [mixed, tagged, mul_left_comm ((X _ _) ^ 2) (w _), ← Finset.mul_sum]
    exact sum_congr rfl fun i _ => congrArg (w i * ·) (hx i).cost
  · rw [Fintype.sum_sigma]
    simp only [(Law.mix_diff hl w v _).deriv, tagged, mul_left_comm (X _ _) (w _),
      ← Finset.mul_sum, fun i => (hx i).response]

end Measured
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
