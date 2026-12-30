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

public import Papers.quantum_learning_and_measurement.StopBridgeLocal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining a present report and a fresh continuation

These identities are for unconditioned record probabilities. A
zero-probability branch can be assigned zero output, with no division
by a parameter-dependent quantity.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ} {Y : Ω → ℝ}
  {G : E →L[ℝ] ℝ} {T : Layout E}

/-- `second` is given by `∑ y, Y y ^ 2 * P y 0`. -/
def second (Y : Ω → ℝ) (P : Ω → E → ℝ) := ∑ y, Y y ^ 2 * P y 0

/-- Fields of `Moments` for combining a present report and a fresh continuation: `centered`,
`budget`, `response`. -/
structure Moments (P : Ω → E → ℝ) (Y : Ω → ℝ) (G : E →L[ℝ] ℝ) : Prop where
  /-- `Moments.centered` has type `∑ y, Y y * P y 0 = 0`. -/
  centered : ∑ y, Y y * P y 0 = 0
  /-- `Moments.budget` has type `second Y P ≤ 1`. -/
  budget : second Y P ≤ 1
  /-- `Moments.response` has type `∀ v, ∑ y, Y y * deriv (line v (P y)) 0 = G v`. -/
  response : ∀ v, ∑ y, Y y * deriv (line v (P y)) 0 = G v

theorem Starts.total (h : Starts T P) (x : E) : ∑ y, P y x = 1 := by
  simpa only [observe,line,one_smul] using (h.physical.upper x).2.1 1

theorem Starts.smooth (h : Starts T P) (v : E) : Smooth (observe v P) :=
  (h.physical.upper v).1

theorem Starts.stationary (h : Starts T P) (v : E) :
    ∑ y, deriv (line v (P y)) 0 = 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) fun y _ => ((h.smooth v).diff y).hasDerivAt
  rw [show (fun t => ∑ y, observe v P y t) = fun _ => 1 from
    funext (h.physical.upper v).2.1] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem Moments.variance (h : Moments P Y G) (v : E) :
    StopBridge.variance Y (observe v P) = second Y P := by
  simp only [StopBridge.variance,mean,observe,line,zero_smul,h.centered,sub_zero,second]

theorem Moments.derivative (h : Moments P Y G) (hp : Starts T P) (v : E) :
    HasDerivAt (mean Y (observe v P)) (G v) 0 :=
  ((hp.smooth v).mean_deriv Y).congr_deriv (h.response v)

theorem Moments.score (h : Moments P Y G) (hp : Starts T P) (v : E) :
    (G v)^2 ≤ StopFilter.information (observe v P) := by
  have hs := hp.smooth v
  have hb := hs.calibration (hp.physical.upper v).2.1 Y
  rw [(h.derivative hp v).deriv,h.variance] at hb
  exact hb.trans (mul_le_of_le_one_left hs.information_nonneg h.budget)

theorem Moments.first_sum (h : Moments P Y G) (hp : Starts T P) (r c p : ℝ) :
    ∑ y, (r + c*Y y) * (p * P y 0) = r * p := by
  calc
    _ = ∑ y, (r*p*P y 0 + (c*p)*(Y y*P y 0)) :=
      sum_congr rfl fun y _ => by ring
    _ = _ := by rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h.centered,
        hp.total,mul_zero,add_zero,mul_one]

theorem Moments.square_sum (h : Moments P Y G) (hp : Starts T P) (r c p : ℝ) :
    ∑ y, (r + c*Y y)^2 * (p * P y 0) = r^2 * p + c^2 * second Y P * p := by
  calc
    _ = ∑ y, (r^2*p*P y 0 + (2*r*c*p)*(Y y*P y 0) + (c^2*p)*(Y y^2*P y 0)) :=
      sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← Finset.mul_sum,h.centered,hp.total,second]
      ring

theorem Moments.velocity_sum (h : Moments P Y G) (hp : Starts T P)
    {f : E → ℝ} {v : E} (hf : DifferentiableAt ℝ (line v f) 0) (r c : ℝ) :
    ∑ y, (r + c*Y y) * deriv (line v (fun x => f x * P y x)) 0 =
      r * deriv (line v f) 0 + c * G v * f 0 := by
  let d := deriv (line v f) 0
  let D := fun y => deriv (line v (P y)) 0
  have he (y) : deriv (line v (fun x => f x * P y x)) 0 = d * P y 0 + f 0 * D y := by
    have hd := (hf.hasDerivAt.fun_mul ((hp.smooth v).diff y).hasDerivAt).deriv
    simp only [observe,line,zero_smul] at hd
    exact hd
  calc
    _ = ∑ y, (r*d*P y 0 + (r*f 0)*D y + (c*d)*(Y y*P y 0) + (c*f 0)*(Y y*D y)) :=
      sum_congr rfl fun y _ => by rw [he]; ring
    _ = _ := by
      simp only [D,d,sum_add_distrib,← Finset.mul_sum,hp.total,hp.stationary,
        h.centered,h.response]
      ring

theorem scaled_mean {p : ℝ} (hp : 0 ≤ p) (c : ℝ) : c / √p * p = √p * c := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he]
  have hs := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem scaled_cost {p s : ℝ} (hp : 0 ≤ p) (hs : s ≤ 1) (c : ℝ) :
    (c / √p)^2 * s * p ≤ c^2 := by
  rcases hp.eq_or_lt with he | hp
  · simpa only [← he,mul_zero] using sq_nonneg c
  rw [div_pow,Real.sq_sqrt hp.le]
  calc
    _ = c^2 * s := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hs


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
