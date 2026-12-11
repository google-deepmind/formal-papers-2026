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

public import Papers.arxiv_2610_02983.Spatial.LipschitzGlobalSobolev
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Every actual compactly supported Lipschitz function has a full-space
H¹ jet with its genuine a.e. Frechet derivative. -/
public noncomputable section

open MeasureTheory Set
open scoped NNReal
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {f : SpatialCoordinates d → ℝ} {C : ℝ≥0}

theorem compactLipschitz_fderiv_memLp (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    MemLp (fderiv ℝ f) 2 (volume : Measure (SpatialCoordinates d)) := by
  have hg : MemLp ((tsupport f).indicator (fun _ => (C : ℝ))) 2
      (volume : Measure (SpatialCoordinates d)) :=
    memLp_indicator_const _ (isClosed_tsupport f).measurableSet.nullMeasurableSet _
      (.inr hf.measure_lt_top.ne)
  apply hg.of_le_mul (c := 1) (measurable_fderiv ℝ f).aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx,one_mul,Real.norm_eq_abs,abs_of_nonneg C.coe_nonneg]
    exact norm_fderiv_le_of_lipschitz ℝ hC
  · rw [indicator_of_notMem hx,fderiv_of_notMem_tsupport ℝ hx]
    simp

/-- The global `L²` class of the Fréchet derivative of a compactly supported Lipschitz function. -/
@[expose]
def compactLipschitzDerivativeLp (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    Lp (SpatialCoordinates d →L[ℝ] ℝ) 2 (volume : Measure (SpatialCoordinates d)) :=
  (compactLipschitz_fderiv_memLp hC hf).toLp (fderiv ℝ f)

theorem compactLipschitzDerivativeLp_ae (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    compactLipschitzDerivativeLp hC hf =ᵐ[volume] fderiv ℝ f := MemLp.coeFn_toLp _

/-- The global `L²` class of a compactly supported real Lipschitz function. -/
@[expose]
def compactLipschitzLp (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    Lp ℝ 2 (volume : Measure (SpatialCoordinates d)) :=
  (hC.continuous.memLp_of_hasCompactSupport hf).toLp f

theorem compactLipschitzLp_ae (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    compactLipschitzLp hC hf =ᵐ[volume] f := MemLp.coeFn_toLp _

/-- The first-order weak Sobolev jet of a compactly supported Lipschitz function on the full
space. -/
@[expose] def compactLipschitzSobolevJet (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    WeakSobolevJet d 1 volume Set.univ := by
  apply lipschitzGlobalJet hC (compactLipschitzLp hC hf) (compactLipschitzDerivativeLp hC hf)
    (compactLipschitzLp_ae hC hf)
  filter_upwards [compactLipschitzDerivativeLp_ae hC hf,hC.ae_differentiableAt (μ :=
    volume)] with x hx hd
  rw [hx]
  exact hd.hasFDerivAt

theorem compactLipschitzSobolevJet_value (hC : LipschitzWith C f) (hf : HasCompactSupport f) :
    WeakSobolevJet.value (compactLipschitzSobolevJet hC hf) = compactLipschitzLp hC hf :=
  lipschitzGlobalJet_value _ _ _ _ _

end Papers.arxiv_2610_02983
