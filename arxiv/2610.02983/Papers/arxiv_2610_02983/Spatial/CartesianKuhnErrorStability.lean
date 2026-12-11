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

public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnErrorLocality

/-! Stability of the genuine value/weak-gradient error on one actual cell,
controlled by the original residual on its actual clipped patch. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem cartesianKuhnErrorJet_local_stability (d : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C > 0, ∀ (o δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ)
      (i : CartesianCellIndex N) (h : ℝ), 0 < h → (∀ j, h/κ ≤ δ j) →
      ∀ u : WeakSobolevJet d 1
        (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)))
        (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)),
      let μK := volume.restrict (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points)
      let μB := volume.restrict (cartesianClippedPatch o δ N i)
      bochnerL2Norm μK (WeakSobolevJet.value (cartesianKuhnErrorJet o δ hδ N u))+
        h*bochnerL2Norm μK (WeakSobolevJet.field 1 (cartesianKuhnErrorJet o δ hδ N u)) ≤
      C*(bochnerL2Norm μB (WeakSobolevJet.value u)+h*bochnerL2Norm μB (WeakSobolevJet.field 1 u))
        := by
  obtain ⟨A,hA,hgrad⟩ := cartesianKuhnProjection_local_gradient_bound d κ hκ
  refine ⟨A+2,by positivity,?_⟩
  intro o δ hδ N i h hh hlower u
  dsimp only
  let μK := volume.restrict (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points)
  let μB := volume.restrict (cartesianClippedPatch o δ N i)
  let q := cartesianKuhnProjectionJet o δ hδ N (WeakSobolevJet.value u)
  have hKB : μK ≤ μB := cartesianClippedPatch_cell_measure o δ hδ N i
  have hBS : μB ≤ volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)) :=
    Measure.restrict_mono (cartesianClippedPatch_subset_domain o δ N i) le_rfl
  have hKS := hKB.trans hBS
  have hv : bochnerL2Norm μK (WeakSobolevJet.value u) ≤ bochnerL2Norm μB (WeakSobolevJet.value u) :=
    bochnerL2Norm_mono_measure ((Lp.memLp _).mono_measure hBS) hKB
  have hg : bochnerL2Norm μK (WeakSobolevJet.field 1 u) ≤
    bochnerL2Norm μB (WeakSobolevJet.field 1 u) :=
    bochnerL2Norm_mono_measure ((Lp.memLp _).mono_measure hBS) hKB
  have hq : bochnerL2Norm μK (WeakSobolevJet.value q) ≤
    bochnerL2Norm μB (WeakSobolevJet.value u) := by
    rw [bochnerL2Norm_congr_ae ((cartesianKuhnProjectionJet_ae o δ hδ N
        (WeakSobolevJet.value u)).filter_mono (ae_mono hKS))]
    exact cartesianKuhnProjection_patch_norm_bound o δ hδ N _ i
  have hqg := hgrad o δ hδ N i h hh hlower (WeakSobolevJet.value u)
  change bochnerL2Norm μK (WeakSobolevJet.field 1 q) ≤
    (A/h)*bochnerL2Norm μB (WeakSobolevJet.value u) at hqg
  have hev : bochnerL2Norm μK (WeakSobolevJet.value (cartesianKuhnErrorJet o δ hδ N u)) ≤
      2*bochnerL2Norm μB (WeakSobolevJet.value u) := by
    rw [cartesianKuhnErrorJet,map_sub]
    exact (bochnerL2Norm_lp_sub hKS _ _).trans (by linarith)
  have heg : bochnerL2Norm μK (WeakSobolevJet.field 1 (cartesianKuhnErrorJet o δ hδ N u)) ≤
      bochnerL2Norm μB (WeakSobolevJet.field 1 u)+(A/h)*bochnerL2Norm μB (WeakSobolevJet.value u)
        := by
    rw [cartesianKuhnErrorJet,map_sub]
    exact (bochnerL2Norm_lp_sub hKS _ _).trans (add_le_add hg hqg)
  have hgscaled := mul_le_mul_of_nonneg_left heg hh.le
  have hcancel : h*(A/h)=A := mul_div_cancel₀ A hh.ne'
  have hnn := mul_nonneg hh.le (bochnerL2Norm_nonneg (WeakSobolevJet.field 1 u) (μ := μB))
  change bochnerL2Norm μK (WeakSobolevJet.value (cartesianKuhnErrorJet o δ hδ N u))+
    h*bochnerL2Norm μK (WeakSobolevJet.field 1 (cartesianKuhnErrorJet o δ hδ N u)) ≤ _
  rw [mul_add,← mul_assoc,hcancel] at hgscaled
  nlinarith

end Papers.arxiv_2610_02983
