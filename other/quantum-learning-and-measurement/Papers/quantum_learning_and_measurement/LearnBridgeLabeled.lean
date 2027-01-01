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

public import Papers.quantum_learning_and_measurement.LearnBridgePairing
public import Papers.quantum_learning_and_measurement.LearnBridgeRateRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product estimate for operators depending measurably on finite labels
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {A : Chain X E} {v : E 0} {w : E n}

theorem label_test (L : Labels X) (F : Cols L → ℝ)
    (hi : Integrable (fun x => F (encode L x)) (Measure.pi μ)) :
    Tested (encodedLaw μ L) F (iota μ (fun x => F (encode L x))) := by
  intro g hg
  rw [← push μ L (fun x => F x * test g x)]
  let f : ∀ i, X i → ℝ := fun i => g i ∘ (L i).code
  have hf : Legal f := fun i =>
    ⟨(measurable_of_countable (g i)).comp (L i).measurable, fun x => hg i _⟩
  have he : (fun x => F (encode L x) * test g (encode L x)) =
      (fun x => F (encode L x) * test f x) := rfl
  rw [he]
  exact (le_abs_self _).trans (score_le hi hf)

omit [∀ i, MeasurableSpace (X i)] in
theorem coefficient_unit (ha : Contracts A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (x : ∀ i, X i) : |coefficient A v w x| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv (run_bound ha hw x)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem unit_integrable {F : (∀ i, X i) → ℝ} (hm : Measurable F) (h : ∀ x, |F x| ≤ 1) :
    Integrable F (Measure.pi μ) :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x))

/-- `labeled` is given by `coefficient (restrictChain A L) v w (encode L x)`. -/
def labeled (A : Chain X E) (v : E 0) (w : E n) (L : Labels X) (x : ∀ i, X i) :=
  coefficient (restrictChain A L) v w (encode L x)

theorem labeled_measurable (A : Chain X E) (v : E 0) (w : E n) (L : Labels X) :
    Measurable (labeled A v w L) :=
  measurable_from_encode L _

theorem labeled_unit (ha : Contracts A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (L : Labels X) (x : ∀ i, X i) : |labeled A v w L x| ≤ 1 :=
  coefficient_unit (restrict_contract ha L) hv hw _

variable [∀ i, CompleteSpace (E i)]

theorem labeled_product (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hn : 2 ≤ n) (ha : Contracts A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (L : Labels X) :
    oneNorm μ (labeled A v w L) ≤ Real.sqrt (squareMean μ (labeled A v w L)) ∧
    Real.sqrt (squareMean μ (labeled A v w L)) ≤ rate n (iota μ (labeled A v w L)) := by
  let F := coefficient (restrictChain A L) v w
  have hi : Integrable (fun x => F (encode L x)) (Measure.pi μ) :=
    unit_integrable (labeled_measurable _ _ _ _) (labeled_unit ha hv hw L)
  unfold oneNorm squareMean labeled
  rw [push μ L (fun y => |F y|), push μ L (fun y => (F y)^2)]
  exact finite_product hn (restrict_contract ha L) hv hw (iota_nonneg hi) (label_test L F hi)


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
