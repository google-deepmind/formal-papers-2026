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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredRates

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
theorem probe (hw : W.FG) :
    ∃ (J : Type) (_ : Fintype J) (u : J → E), ∀ {f g : E → ℝ},
      f ∈ W → g ∈ W → (∀ j, f (u j) = g (u j)) → f = g := by
  classical
  let _ := Module.Finite.of_fg hw
  let eval : E → W →ₗ[ℝ] ℝ := fun x => (LinearMap.proj x).comp W.subtype
  obtain ⟨D,hd,he,hb⟩ := exists_linearIndependent ℝ (Set.range eval)
  let _ := hb.finite
  choose u hu using fun d : D => (show ∃ x, eval x = d.val from hd d.prop)
  refine ⟨D,Fintype.ofFinite _,u,?_⟩
  intro f g hf hg h
  let L : (W →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ := LinearMap.applyₗ (⟨f,hf⟩ - ⟨g,hg⟩ : W)
  have hs : Submodule.span ℝ (Set.range eval) ≤ LinearMap.ker L := by
    rw [← he,Submodule.span_le]
    intro d hd
    rw [← show eval (u ⟨d,hd⟩) = d from hu ⟨d,hd⟩]
    exact sub_eq_zero.mpr (h ⟨d,hd⟩)
  funext x
  exact sub_eq_zero.mp (show f x - g x = 0 from hs (Submodule.subset_span
    (show eval x ∈ Set.range eval from ⟨x,rfl⟩)))

omit [Fintype Ω] in
theorem simultaneous {R : (Ω → E → ℝ) → Prop} (hw : W.FG)
    (hr : ∀ Q, R Q → ∀ y, Q y ∈ W)
    (h : ∀ (J : Type) [Fintype J] (u : J → E), ∃ Q, R Q ∧ ∀ j y, Q y (u j) = P y (u j)) :
    R P := by
  obtain ⟨J,_,u,hu⟩ := probe hw
  obtain ⟨Q,hQ,he⟩ := h J u
  suffices Q = P from this ▸ hQ
  funext y x
  obtain ⟨Z,hZ,hz⟩ := h (Option J) (fun a => a.elim x u)
  have hy := hu (hr _ hQ y) (hr _ hZ y) (fun j => (he j y).trans (hz (some j) y).symm)
  exact (congrFun hy x).trans (hz none y)

end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
