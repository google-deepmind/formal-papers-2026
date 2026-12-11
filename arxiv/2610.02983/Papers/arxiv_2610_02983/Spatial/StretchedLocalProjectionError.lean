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

public import Papers.arxiv_2610_02983.Spatial.StretchedProjectionAffine
public import Papers.arxiv_2610_02983.Spatial.SubdomainContinuity

/-! Local second-order approximation by the actual normalized physical moment projection. -/
public noncomputable section
open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

private theorem combine_bounds {h A B D H V W X Y P G : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hX : X ≤ A * (B * h ^ 2 * H)) (hY : Y ≤ D * h ^ 2 * (P + G))
    (hP : P ≤ V + B * h ^ 2 * H) (hG : G ≤ W + B * h * H) :
    X+Y ≤ (A*B+D*(1+2*B))*h^2*(H+W+V) := by
  let T := H+W+V
  have hHT : H ≤ T := by dsimp only [T]; linarith
  have hs : h^2 ≤ 1 := by nlinarith only [mul_nonneg hh (sub_nonneg.mpr hh1),hh1]
  have hP' : P ≤ V+B*H :=
    hP.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hs hB).trans_eq (mul_one B)) hH))
  have hG' : G ≤ W+B*H :=
    hG.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hh1 hB).trans_eq (mul_one B)) hH))
  have hb' : P+G ≤ (1+2*B)*T := by
    have hb := mul_le_mul_of_nonneg_left hHT hB
    dsimp only [T] at hb ⊢
    linarith only [hP',hG',hb,hH]
  apply (add_le_add hX hY).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hHT (mul_nonneg hB (sq_nonneg _))) hA)
    (mul_le_mul_of_nonneg_left hb' (mul_nonneg hD (sq_nonneg _)))).trans_eq
  dsimp only [T]
  ring

private theorem residual_bound {d : ℕ} (G : TensorGrid d) {a b : Fin d → ℝ}
    (inc : openCoordinateBox a b ⊆ G.domain)
    (u : WeakSobolevJet d 2 (volume.restrict G.domain) G.domain)
    (q : AffineCoefficients d) (P : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain)
    (hP : WeakSobolevJet.value P =ᵐ[volume.restrict G.domain] affineCoefficientPolynomial q)
    (h B : ℝ) :
    let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) u
    let Z := WeakSobolevJet.truncate (by decide : 1 ≤ 2) (WeakSobolevJet.restrictSubdomain inc u)
    let r := Z-affineBoxJet a b q
    let μ := volume.restrict (openCoordinateBox a b)
    ‖WeakSobolevJet.value r‖ + h*‖WeakSobolevJet.field 1 r‖ ≤
      B*h^2*‖subdomainLp inc (WeakSobolevJet.field 2 u)‖ →
    bochnerL2Norm μ (WeakSobolevJet.value (U-P)) + h*bochnerL2Norm μ (WeakSobolevJet.field 1 (U-P))
      ≤ B*h^2*bochnerL2Norm μ (WeakSobolevJet.field 2 u) := by
  intro U Z r μ hres
  let M := WeakSobolevJet.restrictSubdomainLinearMap (m := 1) inc
  have hpoly : M P = affineBoxJet a b q := G.restrict_affine_jet inc q P hP
  have heq : M (U-P) = r := (M.map_sub U P).trans (congrArg₂ (·-·) (rfl : M U = Z) hpoly)
  have hvEq : bochnerL2Norm μ (WeakSobolevJet.value (U-P)) =
      ‖WeakSobolevJet.value (M (U-P))‖ :=
    (subdomainLp_norm_eq_bochner inc _).symm.trans
      (congrArg norm (WeakSobolevJet.restrictSubdomain_value inc (U-P)).symm)
  have hgEq : bochnerL2Norm μ (WeakSobolevJet.field 1 (U-P)) =
      ‖WeakSobolevJet.field 1 (M (U-P))‖ := (subdomainLp_norm_eq_bochner inc _).symm
  rw [hvEq,hgEq,heq]
  exact hres.trans_eq (congrArg (B*h^2*·) (subdomainLp_norm_eq_bochner inc _))

private theorem combine_errors {d : ℕ} (G : TensorGrid d) (l : CartesianCellIndex G.count)
    {h : ℝ} (hh : 0 ≤ h) (U P : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain) :
    G.elementSize l h (G.projectionError U) ≤ G.elementSize l h (G.projectionError (U-P)) +
      G.elementSize l h (G.projectionError P) := by
  have he := congrArg (· + G.projectionError P) (G.projectionError_sub U P)
  rw [sub_add_cancel] at he
  exact (congrArg (G.elementSize l h) he.symm).trans_le (G.elementSize_add l hh _ _)

private theorem physical_patch_decomposition {d : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ B > (0:ℝ), ∀ (G : TensorGrid (d+1)) (l : CartesianCellIndex G.count) (h : ℝ), 0 < h →
    (∀ j (k : Fin (G.count j)), h/κ ≤ G.width j k.val) →
    (∀ j (k : Fin (G.count j)), G.width j k.val ≤ h) →
    ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict G.domain) G.domain,
    WeakSobolevJet.value u ∈ dirichletSubspace G.domain →
    let μ := volume.restrict (G.clippedPatch l.1)
    let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) u
    let H := bochnerL2Norm μ (WeakSobolevJet.field 2 u)
    ∃ (q : AffineCoefficients (d+1))
      (P : WeakSobolevJet (d+1) 1 (volume.restrict G.domain) G.domain),
      (WeakSobolevJet.value P =ᵐ[volume.restrict G.domain] affineCoefficientPolynomial q) ∧
      (∀ x ∈ G.partition.cell l, x ∉ G.domain → affineCoefficientPolynomial q x = 0) ∧
      bochnerL2Norm μ (WeakSobolevJet.value (U-P)) +
        h*bochnerL2Norm μ (WeakSobolevJet.field 1 (U-P)) ≤ B*h^2*H ∧
      ‖affineBoxValueMap (G.patchLower l.1) (G.patchUpper l.1) q‖ ≤
        bochnerL2Norm μ (WeakSobolevJet.value u)+B*h^2*H ∧
      ‖affineBoxGradientMap (G.patchLower l.1) (G.patchUpper l.1) q‖ ≤
        bochnerL2Norm μ (WeakSobolevJet.field 1 u)+B*h*H := by
  have approx := TensorGrid.clippedPatch_h2_affine d κ hκ
  refine ⟨approx.choose,approx.choose_spec.1,?_⟩
  intro G l h hh hlo hup u hu μ U H
  have hit := approx.choose_spec.2 G l h hh hlo hup u hu
  let q := hit.choose
  let P : WeakSobolevJet (d+1) 1 (volume.restrict G.domain) G.domain :=
    affineBoxJet (fun j => G.coord j 0) (fun j => G.coord j (G.count j)) q
  have hP : WeakSobolevJet.value P =ᵐ[volume.restrict G.domain] affineCoefficientPolynomial q := by
    change WeakSobolevJet.value (affineBoxJet _ _ q) =ᵐ[_] affineCoefficientPolynomial q
    rw [affineBoxJet_value]
    exact affineBoxValueMap_ae _ _ q
  let inc : openCoordinateBox (G.patchLower l.1) (G.patchUpper l.1) ⊆ G.domain :=
    G.clippedPatch_subset_domain l.1
  refine ⟨q,P,hP,hit.choose_spec.2.1,?_,?_,?_⟩
  · exact residual_bound G inc u q P hP h approx.choose hit.choose_spec.2.2.1
  · have hb := hit.choose_spec.2.2.2.1
    exact hb.trans_eq (congrArg₂ (·+·) (subdomainLp_norm_eq_bochner inc _)
      (congrArg (approx.choose*h^2*·) (subdomainLp_norm_eq_bochner inc _)))
  · have hb := hit.choose_spec.2.2.2.2
    exact hb.trans_eq (congrArg₂ (·+·) (subdomainLp_norm_eq_bochner inc _)
      (congrArg (approx.choose*h*·) (subdomainLp_norm_eq_bochner inc _)))

/-- The real mass-normalized moment projection of every Dirichlet H² state obeys
the uniform h² value plus scaled weak-gradient bound on every physical cell,
including all cells meeting the boundary. -/
theorem physical_local_projection_error {d : ℕ} (F : ChartFamily (d + 1)) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ C > (0:ℝ), ∀ (N : Fin (d+1) → ℕ) (l : CartesianCellIndex N) (h : ℝ), 0 < h → h ≤ 1 →
      (∀ j (k : Fin (N j)), h/κ ≤ step (F.coord j) (N j) k.val) →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict G.domain) G.domain,
      WeakSobolevJet.value u ∈ dirichletSubspace G.domain →
      let μ := volume.restrict (G.clippedPatch l.1)
      G.elementSize l h (G.projectionError (WeakSobolevJet.truncate (by decide : 1 ≤ 2) u)) ≤
        C*h^2*(bochnerL2Norm μ (WeakSobolevJet.field 2 u) +
          bochnerL2Norm μ (WeakSobolevJet.field 1 u) +
          bochnerL2Norm μ (WeakSobolevJet.value u)) := by
  have st := TensorGrid.local_projection_error_stability (d := d+1) κ (zero_lt_one.trans_le hκ)
  have ap := physical_patch_decomposition (d := d) hκ
  have de := F.affine_projection_patch_error (zero_lt_one.trans_le hκ)
  let A := st.choose
  let B := ap.choose
  let D := de.choose
  have hA : 0 < A := st.choose_spec.1
  have hB : 0 < B := ap.choose_spec.1
  have hD : 0 < D := de.choose_spec.1
  refine ⟨A*B+D*(1+2*B),by positivity,?_⟩
  intro N l h hh hh1 hlo hup G u hu μ
  let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) u
  have hlow j (k : Fin (N j)) : h/κ ≤ G.width j (k.val:ℤ) :=
    (hlo j k).trans_eq (F.width_nat N j k).symm
  have hupp j (k : Fin (N j)) : G.width j (k.val:ℤ) ≤ h := (F.width_nat N j k).trans_le (hup j k)
  have hit := ap.choose_spec.2 G l h hh hlow hupp u hu
  let q := hit.choose
  let P := hit.choose_spec.choose
  have hp := hit.choose_spec.choose_spec
  have hP := hp.1
  have hbd := hp.2.1
  have hdraw := hp.2.2.1
  have hpv := hp.2.2.2.1
  have hpg := hp.2.2.2.2
  have h1 := (st.choose_spec.2 G l h hh hlow (U-P)).trans (mul_le_mul_of_nonneg_left hdraw hA.le)
  have h2 := de.choose_spec.2 N l h hh hlo hup P q hP hbd
  apply (combine_errors G l hh.le U P).trans
  exact combine_bounds hA.le hB.le hD.le (bochnerL2Norm_nonneg _) (bochnerL2Norm_nonneg _)
    (bochnerL2Norm_nonneg _) hh.le hh1 h1 h2 hpv hpg

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
