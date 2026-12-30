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

public import Papers.quantum_learning_and_measurement.FisherExpansion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The derivative recursion for unrestricted joint tests

The visible part is controlled by a common diagonal block. For each
first position we tensor that block with the *aggregate* derivative
block on the remaining positions. This proves the desired bound before
taking a supremum, including the case of derivatives changing total mass.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} {M : ℕ} {a b A β r : ℝ}

lemma abs_sum_fin {x : Fin M → ℝ} (h : ∀ i, |x i| ≤ b) :
    |∑ i, x i| ≤ (M : ℝ) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

variable [Fintype n]

lemma block_abs {T L J R : Mat n} (hT : T.PosSemidef)
    (h : (fromBlocks L J Jᴴ R).PosSemidef)
    (hb : 0 ≤ b) (hc : rp T L * rp T R ≤ b ^ 2) : |rp T J| ≤ b := by
  apply (Complex.abs_re_le_norm _).trans
  exact (sq_le_sq₀ (norm_nonneg _) hb).mp ((block_cauchy hT h).trans hc)

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {X P E D J : Mat n} {T : Mat (Fin M → n)} {S : Mat (Fin (M + 1) → n)}

/-- Each diagonal term uses just one ordinary marginal. -/
theorem diagonal_bound (hT : T.PosSemidef) (ht : normalized V T)
    (hx : proc V X) (ha : ∀ F, tester V F → rp F D ≤ a ^ 2) :
    rp T (tangent M X D) ≤ (M : ℝ) * a ^ 2 := by
  rw [tangent_slots, rp_sum]
  have h (i : Fin M) : rp T (slot i X D) ≤ a ^ 2 := by
    obtain ⟨F,hF,he⟩ := single_marginal hT ht i hx
    rw [← he]
    exact ha F hF
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

/-- The two visible slots cost at most the square of the common scale. -/
theorem visible_pair (hS : S.PosSemidef) (ht : normalized V S)
    (i : Fin (M + 1)) (j : Fin M) (hx : proc V X) (hp : proc V P)
    (he : (fromBlocks (b • P) E Eᴴ (b • P)).PosSemidef) :
    |rp S (splice i E (slot j X Eᴴ))| ≤ b ^ 2 := by
  have hh := splice_block i he (slot_block j hx.1 (block_flip he))
  apply block_abs hS hh (sq_nonneg _)
  have hs : slot j X (b • P) = b • slot j X P := by
    rw [← Complex.coe_smul, slot_smul, Complex.coe_smul]
  rw [hs, splice_smul_left, splice_smul_right, rp_smul, rp_smul, rp,
    two_slots_normalized ht i j hx hp hp, Complex.one_re]
  exact le_of_eq (by ring)

/-- Both visible slots, summed over all ordered pairs. -/
theorem both_visible (hS : S.PosSemidef) (ht : normalized V S)
    (hx : proc V X) (hp : proc V P)
    (he : (fromBlocks (b • P) E Eᴴ (b • P)).PosSemidef) :
    |rp S (mixed (M+1) X E Eᴴ)| ≤ ((M+1 : ℕ) : ℝ) * (M * b ^ 2) := by
  rw [mixed_splice, rp_sum]
  refine abs_sum_fin fun i => ?_
  rw [tangent_slots, splice_sum, rp_sum]
  exact abs_sum_fin fun j => visible_pair hS ht i j hx hp he

variable [Fintype k] {U W : Matrix n k ℂ}

/-- A common upper radius for all tested derivative amplitudes. -/
def energyBound (V : Submodule ℝ (Mat n)) (M : ℕ) (U W : Matrix n k ℂ) (A : ℝ) : Prop :=
  ∀ T : Mat (Fin M → n), T.PosSemidef → normalized V T → rp T (energy M U W) ≤ A ^ 2

/-- The whole cross sum at fixed first position. Cauchy--Schwarz is
applied to the derivative on the remaining positions *as a single block*. -/
theorem aggregate (hS : S.PosSemidef) (ht : normalized V S)
    (i : Fin (M + 1)) (hx : proc V (U * Uᴴ)) (hp : proc V P)
    (he : (fromBlocks (b • P) E Eᴴ (b • P)).PosSemidef)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hu : energyBound V M U W A) :
    |rp S (splice i E (tangent M (U * Uᴴ) (W * Uᴴ)ᴴ))| ≤ b * A := by
  obtain ⟨F,hF,hf,h⟩ := tail_marginal hS ht i hp
  have hg := splice_block i he (block_flip (velocity_block M U W))
  rw [tangent_adj, hx.1.isHermitian.eq] at hg
  apply block_abs hS hg (mul_nonneg hb hA)
  have hv : rp F (copies M (U * Uᴴ)) = 1 := by rw [rp, hf.copies hx, Complex.one_re]
  rw [splice_smul_left, splice_smul_left, rp_smul, rp_smul, ← h, ← h, hv, mul_one]
  calc
    _ = b ^ 2 * rp F (energy M U W) := by ring
    _ ≤ b ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left (hu F hF hf) (sq_nonneg _)
    _ = _ := (mul_pow b A 2).symm

/-- One visible and one full slot, summed over all ordered pairs. -/
theorem one_visible (hS : S.PosSemidef) (ht : normalized V S)
    (hx : proc V (U * Uᴴ)) (hp : proc V P)
    (he : (fromBlocks (b • P) E Eᴴ (b • P)).PosSemidef)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hu : energyBound V M U W A) :
    |rp S (mixed (M+1) (U * Uᴴ) E (W * Uᴴ)ᴴ)| ≤ ((M+1 : ℕ) : ℝ) * (b * A) := by
  rw [mixed_splice, rp_sum]
  exact abs_sum_fin fun i => aggregate hS ht i hx hp he hb hA hu

/-- The l = M+1 recurrence with any valid upper bound at M. -/
theorem energy_step (hS : S.PosSemidef) (ht : normalized V S)
    (hx : proc V (U * Uᴴ)) (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : 0 ≤ b) (hv : visible V (W * Uᴴ) b)
    (hA : 0 ≤ A) (hu : energyBound V M U W A) :
    rp S (energy (M+1) U W) ≤
      (M+1 : ℝ) * a ^ 2 + 2 * (M+1 : ℝ) * b * A + (M+1 : ℝ) * M * b ^ 2 := by
  obtain ⟨P,E,hp,he,hb'⟩ := hv
  have hd := diagonal_bound hS ht hx hau
  have ho := (abs_le.mp (one_visible hS ht hx hp hb' hb hA hu)).2
  have ht' := (abs_le.mp (both_visible hS ht hx hp hb')).1
  rw [energy_expansion, rp_add, exchange hS ht hx he]
  simp only [Nat.cast_add, Nat.cast_one] at hd ho ht'
  linarith only [hd, ho, ht']

/-- The same estimate stated directly with an amplitude and the two
bounds on the real and imaginary traces. -/
theorem energy_rec [Nonempty n] (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r)
    (hS : S.PosSemidef) (ht : normalized V S)
    (hA : 0 ≤ A) (hu : energyBound V M U W A) :
    rp S (energy (M+1) U W) ≤
      (M+1 : ℝ) * a ^ 2 + 2 * (M+1 : ℝ) * (β+r) * A +
      (M+1 : ℝ) * M * (β+r) ^ 2 := by
  obtain ⟨hs,he⟩ := gauge_visible hv hD hb hr
  exact energy_step hS ht (hX ▸ hx) hau hs he hA hu


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
