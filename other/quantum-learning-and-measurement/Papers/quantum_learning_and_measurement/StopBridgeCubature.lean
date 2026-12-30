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

public import Papers.quantum_learning_and_measurement.StopBridgeForms

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {Ω V W T : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {good : Ω → Prop} {f : Ω → V} {m n : ℕ}
variable {A C : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    {input : T → A} {slots : T → Fin n → C} {G : T → Ω → W}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ C] [FiniteDimensional ℝ W] in
theorem Form.zero : Form (fun (_ : A) (_ : Fin n → C) => (0 : W)) := by
  refine ⟨fun K => ⟨?_,?_⟩,fun _ => Multi.const _⟩ <;> simp

theorem cubature [IsFiniteMeasure μ] (hg : ∀ᵐ x ∂μ, good x)
    (hf : Integrable f μ) (hG : ∀ t, Integrable (G t) μ)
    (h : ∀ x, good x → ∃ F : A → (Fin n → C) → W, Form F ∧
        ∀ t, F (input t) (slots t) = G t x) :
    ∃ (I : Type) (_ : Fintype I) (b : I → Ω) (w : I → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i • f (b i) = ∫ x, f x ∂μ) ∧
      ∀ t, (∑ i, w i • G t (b i)) = ∫ x, G t x ∂μ := by
  classical
  have hex (x : Ω) : ∃ F : A → (Fin n → C) → W, Form F ∧
      (good x → ∀ t, F (input t) (slots t) = G t x) := by
    by_cases hx : good x
    · obtain ⟨F,h₀,h₁⟩ := h x hx
      exact ⟨F,h₀,fun _ => h₁⟩
    · exact ⟨_,Form.zero,fun hx' => (hx hx').elim⟩
  choose F hF hFG using hex
  let H : T → Ω → W := fun t x => F x (input t) (slots t)
  have ha (t : T) : H t =ᵐ[μ] G t := hg.mono fun x hx => hFG x hx t
  have hi (t : T) : Integrable (H t) μ := (hG t).congr (ha t).symm
  have hs : Small H := (Form.small hF).pull (fun t => (input t, slots t))
  obtain ⟨I,ii,b,w,hb,hw,he,ht⟩ := positive_sample hg hf hi hs
  refine ⟨I,ii,b,w,hb,hw,he,fun t => ?_⟩
  rw [← integral_congr_ae (ha t),← ht t]
  exact sum_congr rfl fun i _ => congrArg (w i • ·) (hFG _ (hb i) t).symm

end Phase.Certification.Integrated.Sampling
end

end Papers.quantum_learning_and_measurement
