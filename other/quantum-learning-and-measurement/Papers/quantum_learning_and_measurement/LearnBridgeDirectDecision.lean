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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectProducts
public import Papers.quantum_learning_and_measurement.LearnBridgeDirectTangent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relative entropy dual tests on terminal events
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

variable {p q a b c : ℝ}

open scoped Classical in
/-- `reward` is given by `p*t + (1-p)*s`. -/
def reward (p t s : ℝ) := p*t + (1-p)*s
open scoped Classical in
/-- `fee` is given by `q*Real.exp t + (1-q)*Real.exp s`. -/
def fee (q t s : ℝ) := q*Real.exp t + (1-q)*Real.exp s

open scoped Classical in
/-- `Bound` is given by `∀ t s, reward p t s + 1 - fee q t s ≤ c`. -/
def Bound (p q c : ℝ) := ∀ t s, reward p t s + 1 - fee q t s ≤ c

open scoped Classical in
theorem Bound.same (hp : p ∈ Set.Icc (0 : ℝ) 1) : Bound p p 0 := by
  intro t s
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hp.1
  have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) (sub_nonneg.mpr hp.2)
  unfold reward fee
  linarith

open scoped Classical in
theorem Bound.grow (h : Bound p q a) (ha : a ≤ b) : Bound p q b := fun t s => (h t s).trans ha

open scoped Classical in
theorem Bound.pinsker (h : Bound p q c) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    2*(p-q)^2 ≤ c := by
  let r := 2*(p-q)
  have he (x : ℝ) := Real.exp_le_exp.mpr (cubic_log x)
  have he' (x : ℝ) : Real.exp (x-x^2/6) ≤ cubicBase x :=
    (he x).trans_eq (Real.exp_log (cubic_pos x))
  refine le_trans ?_ (h (r-r^2/6) (-r-(-r)^2/6))
  have hc := add_le_add (mul_le_mul_of_nonneg_left (he' r) hq.1)
    (mul_le_mul_of_nonneg_left (he' (-r)) (sub_nonneg.mpr hq.2))
  unfold reward fee
  refine le_trans (le_of_eq ?_) (sub_le_sub_left hc _)
  unfold cubicBase
  dsimp [r]
  ring

open scoped Classical in
theorem fee_nonneg (hq : q ∈ Set.Icc (0 : ℝ) 1) (t s : ℝ) : 0 ≤ fee q t s :=
  add_nonneg (mul_nonneg hq.1 (Real.exp_pos _).le)
    (mul_nonneg (sub_nonneg.mpr hq.2) (Real.exp_pos _).le)

open scoped Classical in
theorem Bound.branch (h : Bound p q c) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) (t s : ℝ) :
    a*(reward p t s + 1) - b*fee q t s ≤ a*Real.log (a/b) + a*c := by
  by_cases hz : a = 0
  · simpa [hz] using mul_nonneg hb (fee_nonneg hq t s)
  have ha' := ha.lt_of_ne (Ne.symm hz)
  have hb' := hb.lt_of_ne (Ne.symm (hab hz))
  let l := Real.log (a/b)
  have hr : reward p (t-l) (s-l) = reward p t s - l := by unfold reward;ring
  have hf : a * fee q (t-l) (s-l) = b * fee q t s := by
    unfold fee l
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log (div_pos ha' hb')]
    field_simp
  have hi := mul_le_mul_of_nonneg_left (h (t-l) (s-l)) ha
  rw [hr,mul_sub,hf] at hi
  unfold l at hi
  linarith


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
