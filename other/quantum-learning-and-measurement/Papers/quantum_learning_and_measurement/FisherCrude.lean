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

public import Papers.quantum_learning_and_measurement.FisherEnvelope
public import Papers.quantum_learning_and_measurement.FisherQuotient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The quadratic bound at small budgets

Pairwise Cauchy--Schwarz on all insertions gives the elementary estimate
A_M ≤ M α and hence information at most M² times the one-copy optimum.
Unlike the sharper recurrence this does not use phase fitting.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k Ω : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Fintype Ω]
  {V : Submodule ℝ (Mat n)} {M : ℕ} {U W : Matrix n k ℂ}
  {X D : Mat n} {T : Mat (Fin M → n)} {H : Ω → Mat (Fin M → n)} {a : ℝ}

theorem crude_energy (hx : proc V (U * Uᴴ))
    (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hT : T.PosSemidef) (ht : normalized V T) :
    rp T (energy M U W) ≤ (M : ℝ) ^ 2 * a ^ 2 := by
  have hd (i : Fin M) : rp T (insertion i U W * (insertion i U W)ᴴ) ≤ a ^ 2 := by
    obtain ⟨F,hF,he⟩ := single_marginal hT ht i hx
    rw [insertion_gram, ← he]
    exact hau F hF
  have hc (i j : Fin M) : rp T (insertion i U W * (insertion j U W)ᴴ) ≤ a ^ 2 := by
    apply (le_abs_self _).trans
    refine block_abs hT (gram_block (insertion j U W) (insertion i U W)) (sq_nonneg a) ?_
    rw [sq (a ^ 2)]
    exact mul_le_mul (hd i) (hd j)
      (rp_nonneg hT (posSemidef_self_mul_conjTranspose _)) (sq_nonneg _)
  rw [energy, velocity, conjTranspose_sum, Matrix.sum_mul, rp_sum]
  calc
    _ ≤ ∑ _i : Fin M, ∑ _j : Fin M, a ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.mul_sum, rp_sum]
      exact Finset.sum_le_sum fun j _ => hc i j
    _ = _ := by simp [sq, mul_assoc]

variable [Nonempty n]

theorem crude_amplitude (hv : traceless V) (hx : proc V (U * Uᴴ))
    (ha : 0 ≤ a) (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2) (M : ℕ) :
    maxAmplitude V M U W ≤ M * a := by
  obtain ⟨T,hT,ht,he⟩ := amplitude_attained hv M U W
  apply (sq_le_sq₀ (maxAmplitude_nonneg hv _ _ _) (by positivity)).mp
  rw [← he, mul_pow]
  exact crude_energy hx hau hT ht

theorem fisher_crude (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    fisher H X D ≤ (M : ℝ) ^ 2 * jOne V X D := by
  obtain ⟨W,s,hd,_,hu,he⟩ := optimal_amplitude hv hX had
  have h := crude_energy (hX ▸ hx) hu (effects_psd hH) ht
  rw [← he]
  exact (fisher_le_energy hX hd hH).trans (by linarith only [h])


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
