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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranchControl

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Branch-by-branch identity through a coherent instrument
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {l r b : ℝ} {ι : Type} [Fintype ι] {R U : ι → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]

theorem action_slide (D : Op E) (A : Op H) (B : Op G)
    (L : H →L[ℂ] G) (h : ∀ x, L (A x) = B (L x)) (x : Joint E H) :
    send L (action D A x) = action D B (send L x) := by
  have he : (send L).comp (action D A) = (action D B).comp (send L) := by
    apply Joint.ext
    intro v u
    simp only [ContinuousLinearMap.comp_apply,action_atom,send_atom,h]
  exact DFunLike.congr_fun he x

theorem evolve_slide (M : Bath E a) (S : Bath H 1) (P : Bath G 1)
    (L : H →L[ℂ] G) (hl : l ≤ r)
    (h : ∀ t ∈ Set.Ico l r, ∀ j x, L (S.field j t x) = P.field j t (L x)) (x : Joint E H) :
    send L (evolve (interaction S M) l r x) = evolve (interaction P M) l r (send L x) := by
  refine evolve_intertwine (interaction_generator _ _) (interaction_generator _ _) hl _ ?_ x
  intro t ht u
  simp only [interaction,sum_apply,map_sum,coupling,smul_apply,map_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [action_slide _ _ (P.field j t) L (h t ht j)]

variable [∀ i, FiniteDimensional ℂ (R i)]
  [CompleteSpace H] [∀ i, CompleteSpace (R i)]

theorem splice_run (M : Bath E a) (W : H →ₗᵢ[ℂ] Stack R) (S : Bath H 1)
    (P : ∀ i, Bath (R i) 1) (L : ∀ i, R i →L[ℂ] U i)
    (hl : l ≤ b) (hr : b ≤ r) (x : Joint E H) (i : ι) :
    send (exitAt i) (send (branches L)
      (evolve (interaction (splice W S b P) M) l r (send W.toContinuousLinearMap x))) =
        send (L i) (evolve (interaction (P i) M) b r
          (send ((exitAt i).comp W.toContinuousLinearMap)
            (evolve (interaction S M) l b x))) := by
  have he : (exitAt i).comp (branches L) = (L i).comp (exitAt i) := rfl
  rw [send_comp,he,← send_comp,evolve_split (interaction_generator _ _) hl hr,
    ← evolve_slide M S _ _ hl (fun _ ht => first_control W S P ht.2),
    evolve_slide M _ (P i) _ hr (fun _ ht j u => last_control W S P ht.1 j u i),
    send_comp]


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
