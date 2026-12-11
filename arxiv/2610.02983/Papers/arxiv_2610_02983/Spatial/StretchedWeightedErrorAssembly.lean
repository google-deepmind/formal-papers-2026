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

public import Papers.arxiv_2610_02983.Geometry.StretchedPatchOverlap
public import Papers.arxiv_2610_02983.Spatial.StretchedPatchSupport
public import Papers.arxiv_2610_02983.Spatial.WeakProjectionResidual
public import Papers.arxiv_2610_02983.Spatial.WeightedMeasureAnchor
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnErrorAssembly

/-! Assemble local errors against the actual multiplicity of physically clipped patches. -/
public noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

private theorem three_field_assembly {ι : Type*} [Fintype ι]
    (x y a b c : ι → ℝ) {X Y K M R : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hXsq : X ^ 2 ≤ ∑ i, x i ^ 2) (hYsq : Y ^ 2 ≤ ∑ i, y i ^ 2)
    (hAsq : ∑ i, a i ^ 2 ≤ M * R ^ 2) (hBsq : ∑ i, b i ^ 2 ≤ M * R ^ 2)
    (hCsq : ∑ i, c i ^ 2 ≤ M * R ^ 2)
    (hlocal : ∀ i, x i + y i ≤ K * (a i + b i + c i)) :
    X + Y ≤ Real.sqrt (18 * M) * K * R := by
  have cell i : x i ^ 2 + y i ^ 2 ≤ 3 * K ^ 2 * (a i ^ 2 + b i ^ 2 + c i ^ 2) := by
    have lhs : x i ^ 2 + y i ^ 2 ≤ (x i + y i) ^ 2 := by nlinarith [mul_nonneg (hx i) (hy i)]
    have rhs : (a i + b i + c i) ^ 2 ≤ 3 * (a i ^ 2 + b i ^ 2 + c i ^ 2) := by
      nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i - c i), sq_nonneg (b i - c i)]
    calc
      _ ≤ (x i + y i) ^ 2 := lhs
      _ ≤ (K * (a i + b i + c i)) ^ 2 :=
        (sq_le_sq₀ (add_nonneg (hx i) (hy i))
          (mul_nonneg hK (add_nonneg (add_nonneg (ha i) (hb i)) (hc i)))).mpr (hlocal i)
      _ = K ^ 2 * (a i + b i + c i) ^ 2 := mul_pow ..
      _ ≤ K ^ 2 * (3 * (a i ^ 2 + b i ^ 2 + c i ^ 2)) :=
        mul_le_mul_of_nonneg_left rhs (sq_nonneg K)
      _ = _ := by ring
  have sums := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cell i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sums
  have three := add_le_add (add_le_add hAsq hBsq) hCsq
  have bound := (add_le_add hXsq hYsq).trans (sums.trans
    (mul_le_mul_of_nonneg_left three (by positivity)))
  apply (sq_le_sq₀ (add_nonneg hX hY) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [bound, sq_nonneg (X - Y)]

variable {d : ℕ} (G : TensorGrid d)

private theorem norm_sq_le_cell_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 (volume.restrict G.domain)) :
    ‖f‖ ^ 2 ≤ ∑ i, bochnerL2Norm (volume.restrict (G.partition.cell i)) f ^ 2 := by
  let A := fun i : CartesianCellIndex G.count => G.partition.cell i ∩ G.domain
  have hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
  have hA i : MeasurableSet (A i) :=
    (simplicialCell_measurable (G.partition.simplex i).points).inter hS.measurableSet
  have hAS i : A i ⊆ G.domain := inter_subset_right
  have hcover : ∀ᵐ x ∂volume.restrict G.domain, ∃ i, x ∈ A i := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (G.partition.cover hx)
    exact ⟨i, hi, hx⟩
  have μ i : volume.restrict (A i) = volume.restrict (G.partition.cell i) := by
    have eq := G.partition.cell_restrict_domain hS (openCoordinateBox_convex _ _) i
    rwa [Measure.restrict_restrict (simplicialCell_measurable (G.partition.simplex i).points)] at eq
  simpa only [subdomainLp_norm_eq_bochner, μ] using subdomainLp_sq_finite_cover A hA hAS hcover f

private theorem patch_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 (volume.restrict G.domain)) {R : ℝ} (hR : ‖f‖ ≤ R) :
    ∑ i : CartesianCellIndex G.count,
        bochnerL2Norm (volume.restrict (G.clippedPatch i.1)) f ^ 2 ≤
      (3 ^ d * d.factorial : ℕ) * R ^ 2 := by
  have overlap := G.clippedPatch_l2_overlap f
  simp only [subdomainLp_norm_eq_bochner] at overlap
  exact overlap.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hR)).mpr hR) (by positivity))

/-- The weighted local value and gradient estimates imply both global approximation orders. -/
theorem weighted_patch_error_bounds
    (σ : BoundedMultiplier (volume.restrict G.domain))
    (u : WeakSobolevJet d 2 (volume.restrict G.domain) G.domain)
    (e : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain)
    {q C h : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hh : 0 < h) (hqh : h * q ≤ 1)
    (hlocal : ∀ i : CartesianCellIndex G.count,
      let K := volume.restrict (G.partition.cell i)
      let P := volume.restrict (G.clippedPatch i.1)
      bochnerL2Norm K (σ.map (WeakSobolevJet.value e)) +
          h * bochnerL2Norm K (σ.map (WeakSobolevJet.field 1 e)) ≤
        C * h ^ 2 * (bochnerL2Norm P (σ.map (WeakSobolevJet.field 2 u)) +
          bochnerL2Norm P (σ.map (WeakSobolevJet.field 1 u)) +
          bochnerL2Norm P (σ.map (WeakSobolevJet.value u)))) :
    let B := Real.sqrt (18 * (3 ^ d * d.factorial : ℕ)) * C
    σ.seminorm (WeakSobolevJet.value e) ≤ B * h ^ 2 * WeakSobolevJet.weightedNorm q σ u ∧
    WeakSobolevJet.weightedNorm q σ e ≤ B * h * WeakSobolevJet.weightedNorm q σ u := by
  let R := WeakSobolevJet.weightedNorm q σ u
  let X := σ.map (WeakSobolevJet.value e)
  let Y := σ.map (WeakSobolevJet.field 1 e)
  let F := σ.map (WeakSobolevJet.field 2 u)
  let I := σ.map (WeakSobolevJet.field 1 u)
  let V := σ.map (WeakSobolevJet.value u)
  let k := fun i : CartesianCellIndex G.count => volume.restrict (G.partition.cell i)
  let p := fun i : CartesianCellIndex G.count => volume.restrict (G.clippedPatch i.1)
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hF : ‖F‖ ≤ R := by
    have bound := WeakSobolevJet.weighted_component_le hq0 σ u (2 : Fin 3)
    change q ^ 0 * ‖F‖ ≤ R at bound
    simpa only [pow_zero, one_mul] using bound
  have hI : ‖I‖ ≤ R := by
    have bound := WeakSobolevJet.weighted_component_le hq0 σ u (1 : Fin 3)
    change q ^ 1 * ‖I‖ ≤ R at bound
    exact (le_mul_of_one_le_left (norm_nonneg I) hq).trans (by simpa only [pow_one] using bound)
  have hV : ‖V‖ ≤ R := by
    have bound := WeakSobolevJet.weighted_value_le hq0 σ u
    exact (le_mul_of_one_le_left (norm_nonneg V) (one_le_pow₀ hq)).trans bound
  have hY : (h * ‖Y‖) ^ 2 ≤ ∑ i, (h * bochnerL2Norm (k i) Y) ^ 2 := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (G.norm_sq_le_cell_sum Y) (sq_nonneg h)
  have assembled := three_field_assembly
    (fun i => bochnerL2Norm (k i) X) (fun i => h * bochnerL2Norm (k i) Y)
    (fun i => bochnerL2Norm (p i) F) (fun i => bochnerL2Norm (p i) I)
    (fun i => bochnerL2Norm (p i) V)
    (fun _ => bochnerL2Norm_nonneg _) (fun _ => mul_nonneg hh.le (bochnerL2Norm_nonneg _))
    (fun _ => bochnerL2Norm_nonneg _) (fun _ => bochnerL2Norm_nonneg _)
    (fun _ => bochnerL2Norm_nonneg _) (norm_nonneg X) (mul_nonneg hh.le (norm_nonneg Y))
    (mul_nonneg hC (sq_nonneg h)) (by positivity : 0 ≤ ((3 ^ d * d.factorial : ℕ) : ℝ))
    (WeakSobolevJet.weightedNorm_nonneg q σ u) (G.norm_sq_le_cell_sum X) hY
    (G.patch_sq_le F hF) (G.patch_sq_le I hI) (G.patch_sq_le V hV) hlocal
  let B := Real.sqrt (18 * ((3 ^ d * d.factorial : ℕ) : ℝ)) * C
  have sum_bound : ‖X‖ + h * ‖Y‖ ≤ B * h ^ 2 * R := assembled.trans_eq (by dsimp [B]; ring)
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg hh.le (norm_nonneg Y))).trans sum_bound
  · apply le_of_mul_le_mul_left (a := h) _ hh
    calc
      h * WeakSobolevJet.weightedNorm q σ e ≤ h * (q * ‖X‖ + ‖Y‖) :=
        mul_le_mul_of_nonneg_left (WeakSobolevJet.heat_weightedNorm_le_fields hq0 σ e) hh.le
      _ = h * q * ‖X‖ + h * ‖Y‖ := by ring
      _ ≤ ‖X‖ + h * ‖Y‖ := add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hqh (norm_nonneg X)) le_rfl
      _ ≤ B * h ^ 2 * R := sum_bound
      _ = _ := by ring

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
