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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
variable {A D : Procedures E} {F : E → ℝ} {K : Set (E →L[ℝ] ℝ)}

/-- `Regular` is given by `∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, A Ω P → ∀ y, DifferentiableAt
ℝ (P y) 0`. -/
def Regular (A : Procedures E) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, A Ω P → ∀ y, DifferentiableAt ℝ (P y) 0

theorem Regular.draw (h : Regular D) : Regular (Draw D) := by
  intro Ω _ P hp
  cases hp with
  | mix _ _ _ hd =>
    rintro ⟨i,z⟩
    exact (h (hd i) z).const_mul _

theorem Regular.eq (h : Regular A) (g : E →L[ℝ] ℝ) :
    variances A g = risks A g := by
  refine Set.Subset.antisymm (subset A g) ?_
  rintro r ⟨Ω,f,P,Z,hp,hy,he⟩
  exact ⟨Ω,f,P,Z,hp,full (h hp) hy,he⟩

theorem exact_variance [FiniteDimensional ℝ E] (h : Benchmark D A K F) (hd : Regular D)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → F v ≤ F w) ∧
      ((F v = 0 ∧ variances A g = ∅) ∨
       (0 < F v ∧ IsLeast (variances A g) (1 / F v) ∧ 1 / F v ∈ variances (Draw D) g)) := by
  obtain ⟨v,hv,hm,ht⟩ := h.exact g hg
  refine ⟨v,hv,hm,?_⟩
  rcases ht with ⟨hz,he⟩ | ⟨hp,hl,ha⟩
  · exact Or.inl ⟨hz,Set.eq_empty_of_subset_empty (he ▸ subset A g)⟩
  rw [← Regular.eq (Regular.draw hd)] at ha
  refine Or.inr ⟨hp,⟨?_,fun _ hr => hl.2 (subset A g hr)⟩,ha⟩
  obtain ⟨Ω,f,P,Z,hh,hy,he⟩ := ha
  exact ⟨Ω,f,P,Z,h.allows hh,hy,he⟩

end Gradient
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
