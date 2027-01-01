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

public import Papers.quantum_learning_and_measurement.LearnBridgeOperators

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product tests with unnormalized complex couplings and endpoints
-/

open MeasureTheory Finset
open scoped Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
open ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ}

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem pairing_scale (F : (∀ i, X i) → ℝ) (g : ∀ i, X i → ℝ) (t : ℝ) :
    pairing μ (fun x => t * F x) g = t * pairing μ F g := by
  simp_rw [pairing, mul_assoc]
  exact integral_const_mul _ _

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem oneNorm_scale (F : (∀ i, X i) → ℝ) (t : ℝ) :
    oneNorm μ (fun x => t * F x) = |t| * oneNorm μ F := by
  simp_rw [oneNorm, abs_mul]
  exact integral_const_mul _ _

theorem divide_vector (hb : 0 < b) {v : E} (hv : ‖v‖ ≤ b) : ‖b⁻¹ • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_le_iff₀ hb, mul_one]
  exact hv

attribute [local instance] realIPs

variable {A : Ops X E} {v w : E}

theorem scaled_predictor (ha : 0 < a) (hb : 0 < b)
    (hA : Limited A a) (hm : StrongOps A) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (ht : ∀ g, Legal g → |pairing μ (fun x => (amp A v w x).re) g| ≤ c)
    (hn : 1 ≤ n) [CompleteSpace E] :
    oneNorm μ (fun x => (amp A v w x).re) ≤
      a^n*b^2 * rate n (c / (a^n*b^2)) := by
  let d := a^n * b^2
  have hd : 0 < d := by unfold d; positivity
  let F := fun x => (amp A v w x).re
  have he : coefficient (normal a A) (b⁻¹ • v) (b⁻¹ • w) = fun x => d⁻¹ * F x :=
    funext (normal_form a b A v w)
  have hL := ordered_product μ hn (normal_contract ha hA) (normal_measurable a hm)
    (divide_vector hb hv) (divide_vector hb hw)
  have hi := integral_coefficient (μ := μ) (normal_contract ha hA)
    (normal_measurable a hm) (divide_vector hb hv) (divide_vector hb hw)
  rw [he] at hL hi
  have hB : iota μ (fun x => d⁻¹ * F x) ≤ c / d := by
    apply iota_le
    intro g hg
    rw [pairing_scale, abs_mul, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (ht g hg) (inv_pos.mpr hd).le
  rw [oneNorm_scale, abs_of_pos (inv_pos.mpr hd)] at hL
  exact (inv_mul_le_iff₀ hd).mp (hL.trans (rate_mono _ (iota_nonneg hi) hB))


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
