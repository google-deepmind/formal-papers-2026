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

public import Papers.quantum_learning_and_measurement.ResetBridgeTangent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The limiting objective and its unique optimizer

The square of the tangent bound exceeds the continuation radicand
by two explicit squares, including at zero continuation probability.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


/-- `earlyPart` is given by `Real.sqrt (4*(1-p)^2 + (1-p)*t)`. -/
def earlyPart (p t : ℝ) := Real.sqrt (4*(1-p)^2 + (1-p)*t)

/-- `latePart` is given by `Real.sqrt (p^2 + p*(Real.sqrt p + Real.sqrt (1-t))^2)`. -/
def latePart (p t : ℝ) :=
  Real.sqrt (p^2 + p*(Real.sqrt p + Real.sqrt (1-t))^2)

/-- `limiting` is given by `earlyPart p t + latePart p t`. -/
def limiting (p t : ℝ) := earlyPart p t + latePart p t

lemma gradient_big : 1/4 < gradient := by linarith only [gradient_range.1]

lemma intercept : 2 + gradient*optimum = phi optimum := by
  have h := tangent_condition
  rw [derivative_at] at h
  linarith only [h]

lemma tangent_slope : 2*gradient*(2+gradient*optimum) = 1 + 1/root := by
  rw [intercept,← derivative_at,derivative optimum_pos,
    show Real.sqrt optimum = root from Real.sqrt_sq root_pos.le]
  have h := phi_pos optimum_pos.le
  field_simp

lemma tangent_constant : gradient^2*optimum^2+root = 2 := by
  have h := phi_squared optimum_pos.le
  rw [← intercept,show Real.sqrt optimum = root from Real.sqrt_sq root_pos.le] at h
  have hh := congrArg (· * optimum) tangent_slope
  have he : (1+1/root)*optimum = optimum+root := by
    rw [add_mul,one_mul,optimum]
    have hr := root_pos
    field_simp
  rw [he] at hh
  linarith only [h,hh]

lemma difference (hp : 0 ≤ p) (ht : t ≤ 1) :
    (2*p+gradient*(1-t))^2 - (p^2+p*(Real.sqrt p+Real.sqrt (1-t))^2) =
      gradient^2*((1-t)-p*optimum)^2 + p/root*(Real.sqrt (1-t)-root*Real.sqrt p)^2 := by
  have he : p/root*root=p := div_mul_cancel₀ _ root_pos.ne'
  have h₁ := congrArg (fun x => x*p^2) tangent_constant
  have h₂ := congrArg (fun x => x*p*(1-t)) tangent_slope
  rw [add_mul 1,one_mul,show 1/root*p = p/root by ring] at h₂
  rw [add_sq (Real.sqrt p),sub_sq (Real.sqrt (1-t)),mul_pow root,Real.sq_sqrt hp,
    Real.sq_sqrt (sub_nonneg.mpr ht)]
  linarith only [h₁,h₂,congrArg (fun x => x*root*p) he,
    congrArg (fun x => x*Real.sqrt p*Real.sqrt (1-t)) he]

lemma late_bound (hp : 0 ≤ p) (ht : t ≤ 1) : latePart p t ≤ 2*p+gradient*(1-t) := by
  have hg := (show (0:ℝ) < 1/4 by norm_num).trans gradient_big
  have hu := sub_nonneg.mpr ht
  have hr := root_pos
  exact Real.sqrt_le_iff.mpr ⟨by positivity,sub_nonneg.mp ((difference hp ht).symm ▸
    (by positivity : (0:ℝ) ≤ gradient^2*((1-t)-p*optimum)^2 +
      p/root*(Real.sqrt (1-t)-root*Real.sqrt p)^2))⟩

lemma early_bound (hp : p ≤ 1) (ht : 0 ≤ t) : earlyPart p t ≤ 2*(1-p)+t/4 := by
  have h := sub_nonneg.mpr hp
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [sq_nonneg t]⟩

theorem limiting_bound (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    limiting p t ≤ coefficient - (gradient-1/4)*t := by
  unfold limiting coefficient
  linarith only [early_bound hp.2 ht.1,late_bound hp.1 ht.2]

theorem limiting_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    limiting p t ≤ coefficient :=
  (limiting_bound hp ht).trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr gradient_big.le) ht.1))

end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
