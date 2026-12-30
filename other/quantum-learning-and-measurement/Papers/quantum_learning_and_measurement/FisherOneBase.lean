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

public import Papers.quantum_learning_and_measurement.FisherTensorBase
public import Papers.quantum_learning_and_measurement.PhaseOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-copy information and weak bounds

Effects may have any finite outcome type. The set of one-copy values uses
`Fin m` to keep its universe fixed. Relabelling preserves both the total
effect and the information, including zero-probability branches.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k Ω : Type*} [Fintype n] [Fintype Ω] {X D F : Mat n} {H : Ω → Mat n}

/-- Information at a fixed point of a one-copy experiment. -/
def oneFisher (H : Ω → Mat n) (X D : Mat n) : ℝ :=
  ∑ y, rp (H y) D ^ 2 / rp (H y) X

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

/-- Values from all finite experiments, expressed with canonical labels. -/
def oneValues (V : Submodule ℝ (Mat n)) (X D : Mat n) : Set ℝ :=
  {j | ∃ (m : ℕ) (H : Fin m → Mat n), (∀ i, (H i).PosSemidef) ∧
    tester V (∑ i, H i) ∧ j = oneFisher H X D}

/-- The one-copy supremum, with no lower cutoff on the tester. -/
def jOne (V : Submodule ℝ (Mat n)) (X D : Mat n) : ℝ := sSup (oneValues V X D)

theorem oneFisher_mem (hH : ∀ y, (H y).PosSemidef) (ht : tester V (∑ y, H y))
    (X D : Mat n) : oneFisher H X D ∈ oneValues V X D := by
  let e := (Fintype.equivFin Ω).symm
  refine ⟨_,fun i => H (e i),fun i => hH _,?_,?_⟩
  · rwa [Equiv.sum_comp e H]
  · exact (Equiv.sum_comp e (fun y => rp (H y) D ^ 2 / rp (H y) X)).symm

lemma oneValues_nonempty [Nonempty n] (hv : traceless V) (X D : Mat n) :
    (oneValues V X D).Nonempty := by
  have hu := uniform_tester hv
  let H : Unit → Mat n := fun _ => ((Fintype.card n : ℝ)⁻¹) • 1
  exact ⟨_, oneFisher_mem (H := H) (fun _ => hu.1) (by simpa [H] using hu) X D⟩

omit [DecidableEq n] in
lemma oneFisher_nonneg (hH : ∀ y, (H y).PosSemidef) (hx : X.PosSemidef) (D : Mat n) :
    0 ≤ oneFisher H X D :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (rp_nonneg (hH i) hx)

variable [Fintype k] {U W : Matrix n k ℂ}

omit [Fintype n] [DecidableEq n] in
lemma gram_block (U W : Matrix n k ℂ) :
    (fromBlocks (W * Wᴴ) (W * Uᴴ) (W * Uᴴ)ᴴ (U * Uᴴ)).PosSemidef := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← fromRows_mul_fromCols,
    ← conjTranspose_fromRows_eq_fromCols_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq n] in
theorem oneFisher_le (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) :
    oneFisher H X D ≤ 4 * rp (∑ y, H y) (W * Wᴴ) := by
  rw [oneFisher, rp_comm, rp_sum, Finset.mul_sum, hX, hD]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := outcome_le (hH y) (gram_block U W)
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, rp_comm (H y) (W * Wᴴ)] at h

omit [Fintype k] in
/-- Compactness of the tester base as the projection of the compact
cross-block set with the diagonal retained. -/
theorem testers_compact [Nonempty n] (V : Submodule ℝ (Mat n)) :
    IsCompact {F | tester V F} := by
  have he : {F | tester V F} =
      {F | cross V F} ∩ ({F : Mat n | F.PosSemidef} ∩
        {F : Mat n | ∀ P, proc V P → (P * F).trace = 1}) := by
    ext F
    exact ⟨fun h => ⟨h.cross_self,h⟩,fun h => h.2⟩
  rw [he]
  apply (cross_compact V).inter_right
  apply isClosed_setOfPred_posSemidef.inter
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro P
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_eq (continuous_trace_mul P) continuous_const)

theorem oneValues_bdd [Nonempty n] (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (V : Submodule ℝ (Mat n)) : BddAbove (oneValues V X D) := by
  have hc : Continuous (fun F : Mat n => 4 * rp (W * Wᴴ) F) :=
    continuous_const.mul (continuous_rp _)
  obtain ⟨b,hb⟩ := ((testers_compact V).image hc).bddAbove
  refine ⟨b,?_⟩
  rintro _ ⟨m,G,hG,ht,rfl⟩
  refine (oneFisher_le hX hD hG).trans ?_
  rw [rp_comm]
  exact hb ⟨_,ht,rfl⟩

theorem oneFisher_le_jOne [Nonempty n] (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) (ht : tester V (∑ y, H y)) :
    oneFisher H X D ≤ jOne V X D :=
  le_csSup (oneValues_bdd hX hD V) (oneFisher_mem hH ht X D)

theorem jOne_nonneg [Nonempty n] (hv : traceless V) (hX : X = U * Uᴴ)
    (hD : D = W * Uᴴ + U * Wᴴ) : 0 ≤ jOne V X D := by
  obtain ⟨_,m,G,hG,ht,rfl⟩ := oneValues_nonempty hv X D
  exact (oneFisher_nonneg hG (hX.symm ▸ posSemidef_self_mul_conjTranspose U) D).trans
    (oneFisher_le_jOne hX hD hG ht)

theorem jOne_upper [Nonempty n] (hv : traceless V) (hX : X = U * Uᴴ)
    (hD : D = W * Uᴴ + U * Wᴴ) {a : ℝ}
    (ha : ∀ F, tester V F → 4 * rp F (W * Wᴴ) ≤ a) :
    jOne V X D ≤ a := by
  apply csSup_le (oneValues_nonempty hv X D)
  rintro _ ⟨m,G,hG,ht,rfl⟩
  exact (oneFisher_le hX hD hG).trans (ha _ ht)


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
