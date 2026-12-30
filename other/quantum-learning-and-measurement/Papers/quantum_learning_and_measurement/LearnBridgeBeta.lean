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

public import Papers.quantum_learning_and_measurement.LearnBridgeKernelMoments
public import Mathlib.Probability.Distributions.Beta

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Beta moments, including the endpoint with no complement
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.Block.Learn

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {s x : ℝ} {a b n : ℕ}

open ProbabilityTheory

theorem beta_unit (a b : ℝ) : OnUnit (betaMeasure a b) := by
  rw [OnUnit, ae_iff]
  change (betaMeasure a b) (Set.Icc (0:ℝ) 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl ?_
  intro x hx
  have hx' : ¬ (0 < x ∧ x < 1) := fun h => hx ⟨h.1.le, h.2.le⟩
  rw [betaPDF_eq, ite_eq_right hx', ENNReal.ofReal_zero]
  rfl

theorem beta_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · rw [betaPDFReal, ite_eq_right h]

theorem beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure a b) = ∫ x, betaPDFReal a b x * f x := by
  unfold betaMeasure betaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_betaPDFReal a b).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (beta_nonneg ha hb _), smul_eq_mul]

theorem beta_normalization {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, betaPDFReal a b x = 1 := by
  have := isProbabilityMeasureBeta ha hb
  simpa using (beta_integral ha hb (fun _ => 1)).symm

theorem beta_multiply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (x : ℝ) :
    betaPDFReal a b x * x^n = (beta (a+n) b / beta a b) * betaPDFReal (a+n) b x := by
  have hz := (beta_pos ha hb).ne'
  have hz' := (beta_pos (show 0 < a+n by positivity) hb).ne'
  unfold betaPDFReal
  split
  case isFalse => simp
  case isTrue h =>
    rw [show a+n-1 = a-1+n by ring, Real.rpow_add h.1, Real.rpow_natCast]
    field_simp

theorem gamma_rising (ha : 0 < a) (n : ℕ) :
    Real.Gamma ((a:ℝ) + n) = rising a n * Real.Gamma a := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, rising_step,
      Nat.cast_add, mul_assoc]

theorem beta_moment (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∫ x, x^n ∂betaMeasure a b) = rising a n / rising (a+b) n := by
  have ha' : (0:ℝ) < a := by positivity
  have hb' : (0:ℝ) < b := by positivity
  rw [beta_integral ha' hb']
  simp_rw [beta_multiply ha' hb' n]
  rw [integral_const_mul, beta_normalization (by positivity) hb', mul_one,
    beta, beta, gamma_rising ha, add_right_comm (a:ℝ) (n:ℝ) (b:ℝ),
    ← Nat.cast_add, gamma_rising (by omega : 0 < a+b)]
  have ha₀ := Real.Gamma_pos_of_pos ha'
  have hb₀ := Real.Gamma_pos_of_pos hb'
  have hc₀ := Real.Gamma_pos_of_pos (show (0:ℝ) < ↑(a+b:ℕ) by positivity)
  field_simp

/-- `betaCount` is given by `if a = b then Measure.dirac 1 else betaMeasure a (b-a:ℕ)`. -/
def betaCount (a b : ℕ) : Measure ℝ :=
  if a = b then Measure.dirac 1 else betaMeasure a (b-a:ℕ)

theorem betaCount_unit (a b : ℕ) : OnUnit (betaCount a b) := by
  unfold betaCount
  split
  · rw [OnUnit]
    simp
  · exact beta_unit _ _

theorem betaCount_prob (ha : 0 < a) (hab : a ≤ b) :
    IsProbabilityMeasure (betaCount a b) := by
  unfold betaCount
  split
  · infer_instance
  · exact isProbabilityMeasureBeta (by positivity) (by exact_mod_cast (by omega : 0 < b-a))

theorem betaCount_moment (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (∫ x, x^n ∂betaCount a b) = rising a n / rising b n := by
  unfold betaCount
  split
  · subst b
    rw [integral_dirac, one_pow, div_self (rising_pos ha n).ne']
  · rw [beta_moment ha (by omega), Nat.add_sub_of_le hab]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
