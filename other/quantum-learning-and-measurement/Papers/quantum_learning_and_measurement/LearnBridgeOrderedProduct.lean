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

public import Papers.quantum_learning_and_measurement.LearnBridgeTimeTriangle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fubini factorisation for an ordered product in an associative algebra
-/

open MeasureTheory
noncomputable section
namespace QuantumLearning.Control.Probe

variable {n : ℕ} {A : Type*} [NormedRing A]
  {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)] {f : Fin n → ℝ → A}

/-- `product` is given by `(List.ofFn fun i => f i (x i)).prod`. -/
def product (f : Fin n → ℝ → A) (x : Times n) := (List.ofFn fun i => f i (x i)).prod

theorem product_succ {f : Fin (n + 1) → ℝ → A} (x : Times (n + 1)) :
    product f x = f 0 (x 0) * product (fun i : Fin n => f i.succ) (fun i => x i.succ) := by
  rw [product, List.ofFn_succ, List.prod_cons]
  rfl

theorem product_integrable (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (product f) (Measure.pi μ) := by
  induction n with
  | zero =>
    simp [isFiniteMeasure_iff]
  | succ n ih =>
    have hh := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hh.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have ht : Integrable (product (fun i : Fin n => f i.succ)) (Measure.pi (fun i => μ i.succ)) :=
      ih (fun i => hf i.succ)
    simp only [Function.comp_def, product_succ, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ,
      Fin.zero_succAbove]
    exact (hf 0).mul_prod ht

variable [NormedAlgebra ℝ A] [CompleteSpace A]

theorem product_integral (hf : ∀ i, Integrable (f i) (μ i)) :
    ∫ x, product f x ∂Measure.pi μ =
      (List.ofFn fun i => ∫ t, f i t ∂μ i).prod := by
  induction n with
  | zero => simp [product, measureReal_def]
  | succ n ih =>
    have ht : Integrable (product (fun i : Fin n => f i.succ)) (Measure.pi (fun i => μ i.succ)) :=
      product_integrable (fun i => hf i.succ)
    calc
      _ = ∫ x : ℝ × Times n, f 0 x.1 * product (fun i => f i.succ) x.2
          ∂((μ 0).prod (Measure.pi (fun i => μ i.succ))) := by
        rw [← (measurePreserving_piFinSuccAbove μ 0).symm.integral_comp']
        simp only [product_succ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, Fin.zero_succAbove,
              cast_eq]
      _ = _ := by
        rw [List.ofFn_succ, List.prod_cons, ← ih (fun i => hf i.succ)]
        exact integral_prod_bilin (ContinuousLinearMap.mul ℝ A) (hf 0) ht


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
