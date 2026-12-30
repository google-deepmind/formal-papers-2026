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

public import Papers.quantum_learning_and_measurement.LearnBridgeRectangleScale
public import Papers.quantum_learning_and_measurement.LearnBridgeComplexBound
public import Papers.quantum_learning_and_measurement.LearnBridgeQuadratures

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An unnormalized rectangle estimate for measured products of couplings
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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {A : Ops X E} {B : Ops X F} {v w : E} {v' w' : F}
  {h R δ : ℝ} {k : ℕ}

/-- `Probed` is given by `∀ g, Legal g → ∃ p : ℕ → ℂ, Observed p R δ ∧ (p n).re = h^n * pairing μ
(fun x => (H x).re) g ∧ (p n).im = h^n * pairing μ (fun x => (H x).im) g`. -/
def Probed (μ : ∀ i, Measure (X i)) (H : (∀ i, X i) → ℂ) (h R δ : ℝ) :=
  ∀ g, Legal g → ∃ p : ℕ → ℂ, Observed p R δ ∧
    (p n).re = h^n * pairing μ (fun x => (H x).re) g ∧
    (p n).im = h^n * pairing μ (fun x => (H x).im) g

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Probed.tests {H : (∀ i, X i) → ℂ} (ho : Probed μ H h R δ)
    (hh : 0 < h) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hk₁ : 0 < k) (hk : 2 * Real.exp (2 * R) / 2 ^ k ≤ δ) :
    Both μ H (3 * δ * Real.exp 1 * (k : ℝ)^n / h^n) := by
  intro g hg
  obtain ⟨p, hp, h₁, h₂⟩ := ho g hg
  obtain ⟨hr,hi⟩ := quadratures hR hp hδ hk₁ hk n
  rw [h₁, abs_mul, abs_of_pos (pow_pos hh _), mul_comm] at hr
  rw [h₂, abs_mul, abs_of_pos (pow_pos hh _), mul_comm] at hi
  exact ⟨(le_div_iff₀ (pow_pos hh _)).mpr hr, (le_div_iff₀ (pow_pos hh _)).mpr hi⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem window (hn : 1 ≤ n) (ha : 0 < a)
    (hA : Limited A a) (hm : StrongOps A) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hB : Limited B a) (hm' : StrongOps B) (hv' : ‖v'‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (ho : Probed μ (fun x => amp A v w x - amp B v' w' x) h R δ)
    (hh : 0 < h) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hk₁ : 0 < k) (hk : 2 * Real.exp (2 * R) / 2 ^ k ≤ δ) :
    h^n * (∫ x, ‖amp A v w x - amp B v' w' x‖ ∂Measure.pi μ) ≤
      localConstant n * a^(n-1) * k * δ^(1/(n : ℝ)) * h^(n-1) := by
  have hd := difference_bound ha hA hm hv hw hB hm' hv' hw'
    (ho.tests hh hR hδ hk₁ hk) hn
  exact (mul_le_mul_of_nonneg_left hd (pow_pos hh _).le).trans
    (rectangle_scale ha hh hδ hn)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
