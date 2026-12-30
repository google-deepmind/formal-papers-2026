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

public import Papers.quantum_learning_and_measurement.PaperAuditJensenInduction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extension of the averaged product bound to independent probability spaces
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest.Averaging


open MeasureTheory Filter
open scoped Topology
variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    {A : Chain X E} {v : E 0} {w : E n}

theorem coded (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hn : 2 ≤ n) (ha : Contracts A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (L : Labels X) :
    (squareMean μ (labeled A v w L))^n ≤ price n * (iota μ (labeled A v w L))^2 := by
  let F := coefficient (restrictChain A L) v w
  have hi : Integrable (fun x => F (encode L x)) (Measure.pi μ) :=
    unit_integrable (labeled_measurable _ _ _ _) (labeled_unit ha hv hw L)
  unfold squareMean labeled
  rw [push μ L (fun y => (F y)^2)]
  exact by_averaging hn (restrict_contract ha L) hv hw (label_test L F hi)

theorem independent_product (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hn : 2 ≤ n) (ha : Contracts A) (hm : pointwise A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (squareMean μ (coefficient A v w))^n ≤ price n * (iota μ (coefficient A v w))^2 := by
  obtain ⟨L, hL⟩ := coefficient_approx ha hm v w
  let G := fun k => labeled A v w (L k)
  let F := coefficient A v w
  have hG (k : ℕ) : Measurable (G k) := labeled_measurable _ _ _ _
  have hU (k : ℕ) : ∀ x, |G k x| ≤ 1 := labeled_unit ha hv hw _
  have hF : Measurable F := measurable_coefficient ha hm _ _
  have hV : ∀ x, |F x| ≤ 1 := coefficient_unit ha hv hw
  have hI : Integrable F (Measure.pi μ) := unit_integrable hF hV
  have hT : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x)) := hL
  have h₁ := (squareMean_limit μ hG hU hT).pow n
  have h₂ := (tendsto_const_nhds (x:=iota μ F)).add (difference_limit μ hG hU hF hV hT)
  rw [add_zero] at h₂
  apply le_of_tendsto_of_tendsto' h₁ (tendsto_const_nhds.mul (h₂.pow 2))
  intro k
  have hi : Integrable (G k) (Measure.pi μ) := unit_integrable (hG k) (hU k)
  exact (coded μ hn ha hv hw (L k)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (iota_nonneg hi)
      (iota_sub hI hi) 2) (price_pos n).le)

end QuantumLearning.ProductTest.Averaging

end

end Papers.quantum_learning_and_measurement
