module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.StretchedWeightedErrorAssembly
public import Papers.arxiv_2610_02983.Spatial.StretchedPatchWeight

/-! Transfer a mesh-uniform local quadratic reconstruction error to the physical heat weights. -/
public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

/-- The physical multiplier is transferred from the clipped patch to its cell with a constant
depending only on the spatial Lipschitz bound and the fixed dimension. -/
private theorem local_error_weight
    (u : WeakSobolevJet d 2 (volume.restrict G.domain) G.domain)
    (e : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain)
    (i : CartesianCellIndex G.count) {C h : ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h)
    (ρ : SpatialProfile (volume.restrict G.domain)) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : h * w.q t ≤ 1)
    (hlocal :
      let K := volume.restrict (G.partition.cell i)
      let P := volume.restrict (G.clippedPatch i.1)
      bochnerL2Norm K (WeakSobolevJet.value e) + h * bochnerL2Norm K (WeakSobolevJet.field 1 e) ≤
        C * h ^ 2 * (bochnerL2Norm P (WeakSobolevJet.field 2 u) +
          bochnerL2Norm P (WeakSobolevJet.field 1 u) + bochnerL2Norm P (WeakSobolevJet.value u))) :
    let σ := (ρ.scaled η).multiplier w τ t
    let K := volume.restrict (G.partition.cell i)
    let P := volume.restrict (G.clippedPatch i.1)
    bochnerL2Norm K (σ.map (WeakSobolevJet.value e)) +
        h * bochnerL2Norm K (σ.map (WeakSobolevJet.field 1 e)) ≤
      (Real.exp (L * (d : ℝ) * 3) ^ 2 * C) * h ^ 2 *
        (bochnerL2Norm P (σ.map (WeakSobolevJet.field 2 u)) +
          bochnerL2Norm P (σ.map (WeakSobolevJet.field 1 u)) +
          bochnerL2Norm P (σ.map (WeakSobolevJet.value u))) := by
  let σ := (ρ.scaled η).multiplier w τ t
  let W := Real.exp (L * (d : ℝ) * 3)
  let K := volume.restrict (G.partition.cell i)
  let P := volume.restrict (G.clippedPatch i.1)
  obtain ⟨z, hz⟩ := openCoordinateBox_nonempty _ _ (G.patch_pos i.1)
  let s := σ.value z
  have hs : 0 < s := ρ.scaled_multiplier_pos η w τ t z
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hKP : K ≤ P := G.clippedPatch_cell_measure i
  have hPS : P ≤ volume.restrict G.domain :=
    Measure.restrict_mono (G.clippedPatch_subset_domain i.1) le_rfl
  have hw : ∀ᵐ x ∂P, |σ.value x| ≤ W * s ∧ s ≤ W * |σ.value x| := by
    filter_upwards [ae_restrict_mem (G.clippedPatch_isOpen i.1).measurableSet] with x hx
    exact G.clippedPatch_weight_compare i.1 h hh hup ρ L hL hLip w τ t η hη hm hx hz
  have left := (hw.filter_mono (ae_mono hKP)).mono fun _ hx => hx.1
  have right := hw.mono fun _ hx => hx.2
  have hv := σ.bochner_map_le_anchor (hKP.trans hPS) W s left (WeakSobolevJet.value e)
  have hg := mul_le_mul_of_nonneg_left
    (σ.bochner_map_le_anchor (hKP.trans hPS) W s left (WeakSobolevJet.field 1 e)) hh.le
  have h2 := σ.bochner_le_map_anchor hPS W s hs right (WeakSobolevJet.field 2 u)
  have h1 := σ.bochner_le_map_anchor hPS W s hs right (WeakSobolevJet.field 1 u)
  have h0 := σ.bochner_le_map_anchor hPS W s hs right (WeakSobolevJet.value u)
  let Z := bochnerL2Norm P (σ.map (WeakSobolevJet.field 2 u)) +
    bochnerL2Norm P (σ.map (WeakSobolevJet.field 1 u)) +
    bochnerL2Norm P (σ.map (WeakSobolevJet.value u))
  have range :
      bochnerL2Norm P (WeakSobolevJet.field 2 u) + bochnerL2Norm P (WeakSobolevJet.field 1 u) +
        bochnerL2Norm P (WeakSobolevJet.value u) ≤ (W / s) * Z := by
    simpa only [Z, mul_add] using add_le_add (add_le_add h2 h1) h0
  have lhs := add_le_add hv hg
  have mid := mul_le_mul_of_nonneg_left hlocal (mul_nonneg hW hs.le)
  have rhs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left range
    (mul_nonneg hC (sq_nonneg h))) (mul_nonneg hW hs.le)
  calc
    _ ≤ (W * s) * (bochnerL2Norm K (WeakSobolevJet.value e) +
        h * bochnerL2Norm K (WeakSobolevJet.field 1 e)) := by nlinarith only [lhs]
    _ ≤ _ := mid
    _ ≤ (W * s) * (C * h ^ 2 * (W / s * Z)) := rhs
    _ = (W ^ 2 * C) * h ^ 2 * Z := by field_simp

/-- The unweighted local approximation on the genuine stretched-grid patches yields the original
global quadratic L² and linear first-order estimates for both physical weight signs. -/
theorem physical_patch_approximation {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ K ≥ (0 : ℝ), ∀ (G : TensorGrid d) (h : ℝ), 0 < h →
      (∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) →
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h * w.q t ≤ 1 →
      ∀ (u : WeakSobolevJet d 2 (volume.restrict G.domain) G.domain)
        (e : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain),
      (∀ i : CartesianCellIndex G.count,
        let K := volume.restrict (G.partition.cell i)
        let P := volume.restrict (G.clippedPatch i.1)
        bochnerL2Norm K (WeakSobolevJet.value e) +
            h * bochnerL2Norm K (WeakSobolevJet.field 1 e) ≤
          C * h ^ 2 * (bochnerL2Norm P (WeakSobolevJet.field 2 u) +
            bochnerL2Norm P (WeakSobolevJet.field 1 u) +
            bochnerL2Norm P (WeakSobolevJet.value u))) →
      let σ := (ρ.scaled η).multiplier w τ t
      σ.seminorm (WeakSobolevJet.value e) ≤ K * h ^ 2 * WeakSobolevJet.weightedNorm (w.q t) σ u ∧
      WeakSobolevJet.weightedNorm (w.q t) σ e ≤
        K * h * WeakSobolevJet.weightedNorm (w.q t) σ u := by
  let A := Real.exp (L * (d : ℝ) * 3) ^ 2 * C
  let K := Real.sqrt (18 * ((3 ^ d * d.factorial : ℕ) : ℝ)) * A
  refine ⟨K, mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) hC), ?_⟩
  intro G h hh hup ρ hLip w τ t η hη hm u e hlocal
  apply G.weighted_patch_error_bounds _ u e (w.lower t) (C := A) (mul_nonneg (sq_nonneg _) hC) hh hm
  intro i
  exact G.local_error_weight u e i hC hh hup ρ hL hLip w τ t η hη hm (hlocal i)

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
