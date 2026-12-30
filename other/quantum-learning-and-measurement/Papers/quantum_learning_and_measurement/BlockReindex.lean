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

public import Papers.quantum_learning_and_measurement.BlockDivergence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Divergence in arbitrary finite coordinates

Reindexing the cube lets us use any Hermitian coordinate family directly.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

open MeasureTheory

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `permute` in divergence in arbitrary finite coordinates. -/
def permute (e : κ ≃ Fin (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x ∘ e
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

omit [Fintype κ] [DecidableEq κ] in
theorem permute_eval (e : κ ≃ Fin (n + 1)) (x : Fin (n + 1) → ℝ) (i : κ) :
    permute e x i = x (e i) := rfl

omit [Fintype κ] in
theorem permute_single (e : κ ≃ Fin (n + 1)) (i : Fin (n + 1)) :
    permute e (Pi.single i 1) = Pi.single (e.symm i) 1 := by
  ext j
  simp [permute_eval, Pi.single_apply, e.eq_symm_apply]

theorem permute_div (e : κ ≃ Fin (n + 1)) {f : κ → (κ → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (x : Fin (n + 1) → ℝ) :
    divergence (fun i => f (e.symm i) ∘ permute e) x = divergence f (permute e x) := by
  unfold divergence
  rw [← Equiv.sum_comp e.symm (fun i => part (f i) (permute e x) i)]
  refine sum_congr rfl fun i _ => ?_
  unfold part
  have h := ((((hf (e.symm i)).differentiable one_ne_zero _).hasFDerivAt).comp
    x (permute e).hasFDerivAt).fderiv
  rw [h, ContinuousLinearMap.comp_apply, permute_single]

theorem cube_bound_any [Nonempty κ] {f : κ → (κ → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {r c l : ℝ} (hr : 0 < r)
    (hbound : ∀ i x, |f i x| ≤ c * r)
    (hd : ∀ x, (∀ i, |x i| ≤ r) → l ≤ divergence f x) :
    l ≤ Fintype.card κ * c := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := κ)).ne'
  let e : κ ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  rw [Fintype.card_congr e]
  apply cube_bound (f := fun i => f (e.symm i) ∘ permute e)
    (fun i => (hf _).comp (permute e).contDiff) hr (fun i x => hbound _ _)
  intro x hx
  rw [permute_div e hf x]
  exact hd (permute e x) fun i => hx (e i)

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
