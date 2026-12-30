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

public import Papers.quantum_learning_and_measurement.LearnBridgeResponseBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Regrouping the squared norm of an absolutely summable vector series
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem regroup {f : ℕ → ℕ → ℂ}
    (hf : Summable (fun z : ℕ × ℕ => f z.1 z.2)) :
    (∑' z : ℕ × ℕ, f z.1 z.2) = ∑' n, ∑ q ∈ range (n+1), f q (n-q) := by
  let g := fun z : ℕ × ℕ => f z.1 z.2
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ f]
  conv_rhs => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq g]
  have hs := HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr
    (show Summable g from hf)
  exact hs.tsum_sigma' (fun _ => (hasSum_fintype _).summable)

theorem inner_series [CompleteSpace E] {u : ℕ → E} (hu : Summable (fun n => ‖u n‖)) :
    inner ℂ (∑' n, u n) (∑' n, u n) =
      ∑' n, ∑ q ∈ range (n+1), inner ℂ (u q) (u (n-q)) := by
  have hp := hu.mul_of_nonneg hu (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs := hp.of_norm_bounded (f := fun z : ℕ × ℕ => inner ℂ (u z.1) (u z.2))
    (fun z => norm_inner_le_norm _ _)
  rw [← regroup (f := fun q p => inner ℂ (u q) (u p)) hs, hs.tsum_prod]
  have h₁ (x : E) : inner ℂ x (∑' n, u n) = ∑' n, inner ℂ x (u n) :=
    (innerSL ℂ x).map_tsum hu.of_norm
  have h₂ (x : E) : inner ℂ (∑' n, u n) x = ∑' n, inner ℂ (u n) x :=
    ((innerSL ℂ).flip x).map_tsum hu.of_norm
  rw [h₂]
  simp_rw [h₁]


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
