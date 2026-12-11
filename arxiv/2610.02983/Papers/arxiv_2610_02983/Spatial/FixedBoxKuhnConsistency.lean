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

public import Papers.arxiv_2610_02983.Spatial.CartesianCellKuhnConsistency
public import Papers.arxiv_2610_02983.Spatial.FixedBoxCellReconstruction

/-! The same actual Kuhn jet and cell error on a fixed physical box. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The first-order Kuhn reconstruction of interior grid data expressed on a fixed box with the
same mesh endpoints. -/
@[expose]
def cartesianBoxKuhnReconstructionJet (lo hi δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j)
    (N : Fin d → ℕ) (hbox : ∀ j, lo j + (N j : ℝ) * δ j = hi j)
    (f : CartesianInteriorIndex N → ℝ) :
    WeakSobolevJet d 1 (volume.restrict (openCoordinateBox lo hi)) (openCoordinateBox lo hi) :=
  (funext hbox) ▸ cartesianKuhnReconstructionJet lo δ hδ N f

theorem cartesianBoxCell_kuhn_L2_consistency : ∃ C > (0:ℝ),
    ∀ (lo hi δ : Fin d → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin d → ℕ)
      (hbox : ∀ j, lo j+(N j:ℝ)*δ j=hi j)
      (h : ℝ) (_hh : 0 ≤ h) (_hstep : ∀ j, δ j ≤ h) (f : CartesianPhysicalState δ hδ N),
      ‖cartesianBoxCellIsometry lo hi δ hδ N hbox f-
        WeakSobolevJet.value (cartesianBoxKuhnReconstructionJet lo hi δ hδ N hbox f)‖ ≤
        C*h*‖WeakSobolevJet.field 1 (cartesianBoxKuhnReconstructionJet lo hi δ hδ N hbox f)‖ := by
  obtain ⟨C,hC,hbound⟩ := cartesianCell_kuhn_L2_consistency (d := d)
  refine ⟨C,hC,?_⟩
  intro lo hi δ hδ N hbox h hh hstep f
  have he := funext hbox
  subst hi
  change ‖cartesianCellIsometry lo δ hδ N f-WeakSobolevJet.value
      (cartesianKuhnReconstructionJet lo δ hδ N f)‖ ≤ _
  rw [cartesianKuhnReconstructionJet_value lo δ hδ N f]
  exact hbound lo δ hδ N h hh hstep f

end Papers.arxiv_2610_02983
