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

public import Papers.quantum_learning_and_measurement.ResetBridgeThreeExact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A rational isolation interval for the point of tangency
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


/-- `polynomial` is given by `y^4 + 6*y^3 + y^2 - 8*y - 16`. -/
def polynomial (y : ℝ) := y^4 + 6*y^3 + y^2 - 8*y - 16

/-- `bracket` is given by `Set.Icc (150886188/100000000) (150886189/100000000)`. -/
def bracket : Set ℝ := Set.Icc (150886188/100000000) (150886189/100000000)

lemma root_exists : ∃ y ∈ bracket, polynomial y = 0 := by
  have hc : Continuous polynomial := by unfold polynomial; fun_prop
  exact intermediate_value_Icc (by norm_num :
    (150886188:ℝ)/100000000 ≤ 150886189/100000000) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (polynomial (150886188/100000000))
      (polynomial (150886189/100000000)) by norm_num [polynomial])

/-- `root` is given by `root_exists.choose`. -/
def root : ℝ := root_exists.choose
/-- `optimum` is given by `root^2`. -/
def optimum : ℝ := root^2
/-- `probability` is given by `1 / optimum`. -/
def probability : ℝ := 1 / optimum
/-- `gradient` is given by `2 * (1+root) / (root*(root^2+3*root+4))`. -/
def gradient : ℝ := 2 * (1+root) / (root*(root^2+3*root+4))
/-- `coefficient` is given by `2+gradient`. -/
def coefficient : ℝ := 2+gradient

theorem isolated : 150886188/100000000 ≤ root ∧ root ≤ 150886189/100000000 :=
  root_exists.choose_spec.1

theorem equation : polynomial root = 0 := root_exists.choose_spec.2

lemma root_big : 1 < root := by linarith only [isolated.1]
lemma root_pos : 0 < root := zero_lt_one.trans root_big

theorem polynomial_mono : StrictMonoOn polynomial (Set.Ici 1) := by
  intro x hx y _ hy
  have h : 1 ≤ x := hx
  have hx' := zero_le_one.trans h
  have hy' := h.trans hy.le
  have hs : 3 ≤ y^2 + y*x + x^2 := by
    nlinarith only [one_le_pow₀ h (n := 2),one_le_pow₀ hy' (n := 2),one_le_mul_of_one_le_of_one_le
        hy' h]
  have ht := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy.le)
  unfold polynomial
  linarith only [ht,hy,pow_le_pow_left₀ hx' hy.le 2,pow_le_pow_left₀ hx' hy.le 4]

theorem unique {y : ℝ} (hy : 1 ≤ y) (h : polynomial y = 0) : y = root :=
  polynomial_mono.injOn hy root_big.le (h.trans equation.symm)

theorem optimum_range : optimum ∈ Set.Ioo (1:ℝ) 3 := by
  unfold optimum
  have hh := pow_le_pow_left₀ root_pos.le isolated.2 2
  exact ⟨one_lt_pow₀ root_big (by decide),by linarith only [hh]⟩

theorem probability_range : 4392391/10000000 < probability ∧ probability < 4392392/10000000 := by
  have hp : 0 < optimum := zero_lt_one.trans optimum_range.1
  rw [probability,lt_div_iff₀ hp,div_lt_iff₀ hp,optimum]
  constructor
  · linarith only [pow_le_pow_left₀ root_pos.le isolated.2 2]
  · linarith only [pow_le_pow_left₀ (by norm_num) isolated.1 2]

theorem gradient_range : 3078242/10000000 < gradient ∧ gradient < 3078243/10000000 := by
  have hr := root_pos
  have hp : 0 < root*(root^2+3*root+4) := by positivity
  rw [gradient,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · linarith only [isolated.1,isolated.2,pow_le_pow_left₀ hr.le isolated.2 2,
      pow_le_pow_left₀ hr.le isolated.2 3]
  · linarith only [isolated.1,isolated.2,pow_le_pow_left₀ (by norm_num) isolated.1 2,
      pow_le_pow_left₀ (by norm_num) isolated.1 3]

theorem coefficient_range :
    23078242/10000000 < coefficient ∧ coefficient < 23078243/10000000 := by
  unfold coefficient
  constructor <;> linarith only [gradient_range.1,gradient_range.2]

theorem coefficient_strict : Real.sqrt 5 < coefficient ∧ coefficient < Real.sqrt (11/2) := by
  have h := coefficient_range
  have hp : 0 < coefficient := by linarith only [h.1]
  constructor
  · exact (Real.sqrt_lt (by norm_num) hp.le).mpr
      (by linarith only [pow_le_pow_left₀ (by norm_num) h.1.le 2])
  · exact (Real.lt_sqrt hp.le).mpr
      (by linarith only [pow_le_pow_left₀ hp.le h.2.le 2])

end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
