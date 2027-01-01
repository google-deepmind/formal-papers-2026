/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.FiniteCornerInteraction
public import Papers.HeineShephard.VolumePolynomial.FiniteRepresentedPolygons
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.GeometricCornerInterpolation

namespace Papers.HeineShephard

@[expose] public section FiniteCapLowerWitness

/-! # A continuous range of actual finite caps with a logarithmic interaction gap

All sets and areas in the theorem are literal convex sets and Lebesgue areas.
Identification of the interaction cap with the mixed-volume functional remains
a separate geometric assertion about the interaction body.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal MeasureTheory

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

theorem edgeWeight_smul (t : ℝ≥0) {v : Plane}
    (_hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    edgeWeight ((t : ℝ) • v) = t * edgeWeight v := by
  apply NNReal.eq
  change Real.sqrt ((t * v.1) * (-(t * v.2))) =
    (t : ℝ) * Real.sqrt (v.1 * (-v.2))
  rw [show (t * v.1) * (-(t * v.2)) =
    (t : ℝ) ^ 2 * (v.1 * (-v.2)) by ring,
    Real.sqrt_mul (sq_nonneg (t : ℝ)), Real.sqrt_sq t.coe_nonneg]

theorem edgeMeasure_pos_smul (t : ℝ≥0) (ht : t ≠ 0) {v : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    edgeMeasure ((t : ℝ) • v) = t • edgeMeasure v := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  rw [edgeMeasure, edgeWeight_smul t hv, edgeSlope_pos_smul htpos, mul_smul]
  rfl

theorem cornerMeasure_pos_smul (t : ℝ≥0) (ht : t ≠ 0) {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerMeasure (vs.map (fun v => (t : ℝ) • v)) = t • cornerMeasure vs := by
  induction vs with
  | nil => simp [cornerMeasure]
  | cons v vs ih =>
      rw [List.map_cons, cornerMeasure, cornerMeasure,
        ih (fun w hw => hv w (List.mem_cons_of_mem v hw)),
        edgeMeasure_pos_smul t ht (hv v List.mem_cons_self), smul_add]

theorem cornerMeasure_interpolated {t : ℝ} (ht : 0 < t) {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerMeasure (interpolatedGenerators t vs) =
      (NNReal.mk t ht.le) • cornerMeasure vs := by
  have htne : (NNReal.mk t ht.le) ≠ 0 := by
    intro h
    have he := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact ht.ne' he
  simp only [interpolatedGenerators, cornerMeasure]
  have hhorizontal : edgeMeasure (1 - t, 0) = 0 := by simp [edgeMeasure, edgeWeight]
  have hvertical : edgeMeasure (0, -(1 - t)) = 0 := by simp [edgeMeasure, edgeWeight]
  rw [hhorizontal, hvertical, add_zero, add_zero]
  exact cornerMeasure_pos_smul (NNReal.mk t ht.le) htne hv

theorem cornerMean_nnreal_smul (t : ℝ≥0) (μ : Measure ℝ) :
    cornerMean (t • μ) = (t : ℝ) • cornerMean μ := by
  simp only [cornerMean, integral_smul_nnreal_measure, NNReal.smul_def]

theorem self_convolution_energy_nnreal_smul (t : ℝ≥0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖cornerMean ((t • μ) ∗ (t • μ))‖ ^ 2 =
      (t : ℝ) ^ 4 * ‖cornerMean (μ ∗ μ)‖ ^ 2 := by
  rw [conv_nnreal_smul, cornerMean_nnreal_smul, norm_smul]
  simp only [NNReal.coe_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg t.coe_nonneg t.coe_nonneg)]
  ring

theorem area_interpolated_self_interaction {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    volume.real (cap (interactionGenerators
      (interpolatedGenerators t (geometricGenerators n))
      (interpolatedGenerators t (geometricGenerators n)))) =
        1 / 2 - t ^ 4 * geometricConvolutionDeficit n := by
  rw [area_self_interaction_cap
      (interpolatedGenerators_signed ⟨ht.1.le, ht.2⟩ (geometricGenerators_signed hn))
      (interpolatedGenerators_sum t (geometricGenerators_sum hn)),
    cornerMeasure_interpolated ht.1 (geometricGenerators_signed hn),
    self_convolution_energy_nnreal_smul]
  dsimp only [geometricConvolutionDeficit, NNReal.coe_mk]
  ring

/-- A full interval of target deficits, with a single positive absolute lower
constant. Both the input and interaction are explicit finite caps. -/
theorem finite_caps_logarithmic_lower_gap {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ vs : List Plane,
      (∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) ∧ vs.sum = (1, -1) ∧
      volume.real (cap vs) = 1 / 2 - δ ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤
        1 / 2 - volume.real (cap (interactionGenerators vs vs)) := by
  obtain ⟨n, hn, hδn, hcross⟩ := exists_geometricDeficit_crossing hδ hδhalf
  let t := Real.sqrt (δ / geometricDeficit n)
  have hdn : 0 < geometricDeficit n := lt_of_lt_of_le hδ hδn
  have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hδ hdn)
  obtain ⟨ht, hscale⟩ := geometric_interpolation_parameter hδ hn hδn
  refine ⟨interpolatedGenerators t (geometricGenerators n),
    interpolatedGenerators_signed ht (geometricGenerators_signed hn),
    interpolatedGenerators_sum t (geometricGenerators_sum hn), ?_, ?_⟩
  · rw [area_interpolated_cap ht (geometricGenerators_signed hn) (geometricGenerators_sum hn),
      area_geometricCap hn]
    nlinarith
  · rw [area_interpolated_self_interaction hn ⟨htpos, ht.2⟩]
    have hη := mul_le_mul_of_nonneg_left (geometricConvolutionDeficit_lower hn)
      (by positivity : 0 ≤ t ^ 4)
    have hsquare : t ^ 4 * geometricDeficit n ^ 2 = δ ^ 2 := by
      have hs := congrArg (fun x : ℝ => x ^ 2) hscale
      dsimp only [t] at *
      nlinarith
    have hlog := mul_le_mul_of_nonneg_left (logarithm_le_crossing_index hδ hn hcross)
      (sq_nonneg δ)
    nlinarith

end VolumePolynomials.HalfZonotope

end
end FiniteCapLowerWitness

@[expose] public section LowerInteractionWitness

/-! # Actual mixed-volume witnesses for the logarithmic lower gap

A finite decreasing chain is closed by its diagonal edge. The balanced-edge
construction produces an actual body with that finite mixed-area
representation. Its interaction body is therefore identified by
the mixed-volume identity. Its area equals the finite convolution energy.
-/

noncomputable section
open Set MeasureTheory Matrix
open scoped Topology Pointwise BigOperators ComplexConjugate NNReal

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092
open HalfZonotope

/-- Edge list completed by the closing vector (−1,1). -/
def closedChainEdges (vs : List Plane) : Sum (Fin vs.length) (Fin 1) → Plane :=
  Sum.elim vs.get (fun _ => (-1, 1))

theorem sum_get_map {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → β) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn, List.ofFn_comp', List.ofFn_get]

theorem closedChainEdges_balanced {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1)) :
    (∑ i, max (closedChainEdges vs i).1 0) = 1 ∧
    (∑ i, max (-(closedChainEdges vs i).1) 0) = 1 ∧
    (∑ i, max (closedChainEdges vs i).2 0) = 1 ∧
    (∑ i, max (-(closedChainEdges vs i).2) 0) = 1 := by
  have hx (i : Fin vs.length) : 0 ≤ (vs.get i).1 := (hv _ (List.get_mem _ _)).1
  have hy (i : Fin vs.length) : (vs.get i).2 ≤ 0 := (hv _ (List.get_mem _ _)).2
  have hsum : (∑ i : Fin vs.length, vs.get i) = vs.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  have hsx : (∑ i : Fin vs.length, (vs.get i).1) = 1 := by
    rw [← Prod.fst_sum, hsum, hs]
  have hsy : (∑ i : Fin vs.length, (vs.get i).2) = -1 := by
    rw [← Prod.snd_sum, hsum, hs]
  simp only [closedChainEdges, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_one, max_eq_left (hx _), max_eq_right (neg_nonpos.mpr (hx _)),
    max_eq_right (hy _), max_eq_left (neg_nonneg.mpr (hy _)), Finset.sum_const_zero,
    Finset.sum_neg_distrib, hsx, hsy]
  norm_num

theorem slopeAtom_eq_edgeMeasure {v : Plane} (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeAtom v = edgeMeasure v := by
  simp only [slopeAtom, atomWeight, atomSlope, edgeMeasure, edgeWeight, edgeSlope,
    abs_of_nonneg hv.1, abs_of_nonpos hv.2]

theorem cornerAtom_decreasing {v : Plane} (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (i j : Fin 2) :
    cornerAtom v i j = if i = 0 ∧ j = 1 then edgeMeasure v else 0 := by
  by_cases hx : v.1 = 0
  · rw [cornerAtom_axis (Or.inl hx)]
    simp [edgeMeasure, edgeWeight, hx]
  by_cases hy : v.2 = 0
  · rw [cornerAtom_axis (Or.inr hy)]
    simp [edgeMeasure, edgeWeight, hy]
  have hyneg : v.2 < 0 := lt_of_le_of_ne hv.2 hy
  simp only [cornerAtom, signIndex, ite_eq_left hv.1, ite_eq_right (not_le_of_gt hyneg),
    slopeAtom_eq_edgeMeasure hv, eq_comm]

theorem cornerMeasure_eq_sum (vs : List Plane) :
    cornerMeasure vs = (vs.map edgeMeasure).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [cornerMeasure, List.map_cons, List.sum_cons, ih, add_comm]

/-- A two-by-two matrix with zero diagonal and the specified off-diagonal entries. -/
def offDiagonalPair {α : Type*} [Zero α] (x y : α) : Matrix (Fin 2) (Fin 2) α :=
  fun i j => if i = j then 0 else if i = 0 then x else y

theorem closedChain_cornerMatrix {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerMatrix (closedChainEdges vs) =
      offDiagonalPair (cornerMeasure vs) (Measure.dirac 0) := by
  apply Matrix.ext
  intro i j
  simp only [cornerMatrix, closedChainEdges, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]
  simp_rw [cornerAtom_decreasing (hv _ (List.get_mem _ _))]
  have hsum : (∑ k : Fin vs.length, edgeMeasure (vs.get k)) = cornerMeasure vs := by
    rw [sum_get_map, cornerMeasure_eq_sum]
  fin_cases i <;> fin_cases j <;>
    simp [cornerAtom, signIndex, slopeAtom, atomWeight, atomSlope, cornerMeasure_eq_sum,
      offDiagonalPair]

theorem closedChain_secondMoment {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeSecondMoment (cornerMatrix (closedChainEdges vs)) =
      1 + ‖cornerMean (cornerMeasure vs)‖ ^ 2 := by
  let : ∀ i j : Fin 2,
      IsFiniteMeasure (offDiagonalPair (cornerMeasure vs) (Measure.dirac 0) i j) := by
    intro i j
    unfold offDiagonalPair
    split_ifs <;> infer_instance
  rw [closedChain_cornerMatrix hv, slopeSecondMoment_eq_entry_energies]
  simp [offDiagonalPair, Fin.sum_univ_two, cornerMean, norm_cornerFeature]; ring

theorem matrixSecondTrace_offDiagonal_self (z : ℂ) :
    matrixSecondTrace ((offDiagonalPair z 1)ᴴ * offDiagonalPair z 1) =
      1 + Complex.normSq (z * z) := by
  simp [offDiagonalPair, matrixSecondTrace_eq_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring

theorem closedChain_interactionMoment {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeInteractionMoment (cornerMatrix (closedChainEdges vs))
        (cornerMatrix (closedChainEdges vs)) =
      1 + ‖cornerMean (cornerMeasure vs ∗ cornerMeasure vs)‖ ^ 2 := by
  have hf (ξ : ℝ) : slopeFourierMatrix (cornerMatrix (closedChainEdges vs)) ξ =
      offDiagonalPair (charFun (cornerMeasure vs) ξ) 1 := by
    rw [closedChain_cornerMatrix hv]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [slopeFourierMatrix, offDiagonalPair, charFun_apply_real]
  have htrace (ξ : ℝ) :
      matrixSecondTrace ((slopeFourierMatrix (cornerMatrix (closedChainEdges vs)) ξ)ᴴ *
        slopeFourierMatrix (cornerMatrix (closedChainEdges vs)) ξ) =
      1 + Complex.normSq (charFun (cornerMeasure vs ∗ cornerMeasure vs) ξ) := by
    rw [hf, matrixSecondTrace_offDiagonal_self, charFun_conv]
  simp only [slopeInteractionMoment, htrace]
  rw [integral_add (integrable_const 1)
    (integrable_spectral_normSq (cornerMeasure vs ∗ cornerMeasure vs)), corner_spectral_energy]
  simp

theorem closedChain_body_area {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1))
    {B : ConvexBody Plane} (hB : Represents B (closedChainEdges vs))
    (hw : width B = 1) (hh : height B = 1) :
    volume.real (B : Set Plane) = volume.real (cap vs) := by
  have h := hB.unit_second_moment hw hh
  rw [closedChain_secondMoment hv] at h
  rw [area_unit_cap hs, cornerEnergy_eq_mean_norm hv]
  linarith

theorem closedChain_interaction_area {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1))
    {Q : ConvexBody Plane}
    (hQ : Represents Q (completedEdges (productEdges (closedChainEdges vs) (closedChainEdges vs))))
    (hw : width Q = 1) (hh : height Q = 1) :
    volume.real (Q : Set Plane) = volume.real (cap (interactionGenerators vs vs)) := by
  have h := hQ.unit_second_moment hw hh
  rw [productEdge_secondMoment, closedChain_interactionMoment hv] at h
  rw [area_self_interaction_cap hv hs]
  linarith

/-- The lower bound for the logarithmic gap is attained by inputs and their
actual three-dimensional mixed-volume interaction, for every real deficit
in the stated interval. It is not restricted to a sequence of deficits. -/
theorem logarithmic_lower_interaction_witness {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ B Q : ConvexBody Plane, width B = 1 ∧ height B = 1 ∧
      volume.real (B : Set Plane) = 1 / 2 - δ ∧ IsInteraction B B Q ∧
      (1 / 2 - δ ≤ volume.real (Q : Set Plane)) ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤ 1 / 2 - volume.real (Q : Set Plane) := by
  obtain ⟨vs, hv, hs, harea, hgap⟩ := finite_caps_logarithmic_lower_gap hδ hδhalf
  have hbal := closedChainEdges_balanced hv hs
  obtain ⟨B, hB, hBw, hBh⟩ := exists_body_of_balanced_edges (closedChainEdges vs)
    hbal.1 hbal.2.1 hbal.2.2.1 hbal.2.2.2
  obtain ⟨Q, hQw, hQh, hQV, hQa, hQrep⟩ := finite_interaction_body hB hB hBw hBh hBw hBh
  have hBa := (closedChain_body_area hv hs hB hBw hBh).trans harea
  have hQarea := closedChain_interaction_area hv hs hQrep hQw hQh
  refine ⟨B, Q, hBw, hBh, hBa, ⟨hQw, hQh, hQV⟩, ?_, ?_⟩
  · simpa only [max_self, hBa] using hQa
  · rw [hQarea]
    exact hgap

theorem logarithmic_lower_polygon_interaction_witness {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ B Q : ConvexBody Plane,
      PolytopeGeometry.IsFiniteHull (B : Set Plane) ∧
      PolytopeGeometry.IsFiniteHull (Q : Set Plane) ∧
      width B = 1 ∧ height B = 1 ∧ volume.real (B : Set Plane) = 1 / 2 - δ ∧
      IsInteraction B B Q ∧ (1 / 2 - δ ≤ volume.real (Q : Set Plane)) ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤ 1 / 2 - volume.real (Q : Set Plane) := by
  obtain ⟨vs, hv, hs, harea, hgap⟩ := finite_caps_logarithmic_lower_gap hδ hδhalf
  have hbal := closedChainEdges_balanced hv hs
  obtain ⟨B, hB, hBw, hBh⟩ := exists_body_of_balanced_edges (closedChainEdges vs)
    hbal.1 hbal.2.1 hbal.2.2.1 hbal.2.2.2
  obtain ⟨Q, hQw, hQh, hQV, hQa, hQrep⟩ := finite_interaction_body hB hB hBw hBh hBw hBh
  have hBa := (closedChain_body_area hv hs hB hBw hBh).trans harea
  have hQarea := closedChain_interaction_area hv hs hQrep hQw hQh
  refine ⟨B, Q, hB.finiteHull_of_unit_widths hBw hBh,
    hQrep.finiteHull_of_unit_widths hQw hQh, hBw, hBh, hBa,
    ⟨hQw, hQh, hQV⟩, ?_, ?_⟩
  · simpa only [max_self, hBa] using hQa
  · rw [hQarea]
    exact hgap

end VolumePolynomials.PlanarInteraction

end
end LowerInteractionWitness

@[expose] public section ThresholdScalar

/-!
# Exact scalar optimization in the logarithmic slice

These are identities and inequalities for the scalar slice bound
and its completed square. Their assumptions are stated explicitly. No
geometric statement about mixed volumes is built into their definitions.
-/

namespace VolumePolynomials

/-- The larger root in the comparison quadratic. -/
noncomputable def comparisonRoot (s : ℝ) : ℝ :=
  (1 + s + Real.sqrt (1 + s ^ 2)) / 2

/-- The comparison area deficit. -/
noncomputable def comparisonDeficit (s : ℝ) : ℝ :=
  s / (4 * comparisonRoot s ^ 2)

/-- The scalar lower bound after normalizing the three planar bodies. -/
noncomputable def sliceLowerBound (s δ η : ℝ) : ℝ :=
  (1 + s - Real.sqrt (4 * s * δ * (1 + 2 * η))) / (1 - 2 * δ)

theorem comparisonRoot_quadratic (s : ℝ) :
    comparisonRoot s ^ 2 - (1 + s) * comparisonRoot s + s / 2 = 0 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  dsimp [comparisonRoot]
  nlinarith

theorem comparisonRoot_ge_one {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ comparisonRoot s := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  have hnonneg := Real.sqrt_nonneg (1 + s ^ 2)
  have hge : 1 ≤ Real.sqrt (1 + s ^ 2) := by nlinarith [sq_nonneg s]
  dsimp [comparisonRoot]
  linarith

theorem comparisonRoot_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < comparisonRoot s := lt_of_lt_of_le zero_lt_one (comparisonRoot_ge_one hs)

theorem comparisonRoot_le_one_add {s : ℝ} (hs : 0 ≤ s) :
    comparisonRoot s ≤ 1 + s := by
  have hsqrt : Real.sqrt (1 + s ^ 2) ≤ 1 + s := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith
  dsimp [comparisonRoot]
  linarith

theorem comparisonDeficit_pos {s : ℝ} (hs : 0 < s) :
    0 < comparisonDeficit s := by
  dsimp [comparisonDeficit]
  exact div_pos hs (mul_pos (by norm_num) (sq_pos_of_pos (comparisonRoot_pos hs.le)))

theorem comparisonDeficit_le_quarter {s : ℝ} (hs : 0 ≤ s) :
    comparisonDeficit s ≤ s / 4 := by
  have hr := comparisonRoot_ge_one hs
  have hr2 : 1 ≤ comparisonRoot s ^ 2 := by nlinarith
  dsimp [comparisonDeficit]
  apply div_le_div_of_nonneg_left hs (by norm_num)
  nlinarith

theorem comparisonDeficit_ge_sixteenth {s : ℝ} (hs : 0 ≤ s) (hsle : s ≤ 1) :
    s / 16 ≤ comparisonDeficit s := by
  have hrpos := comparisonRoot_pos hs
  have hr := comparisonRoot_le_one_add hs
  have hr2 : comparisonRoot s ^ 2 ≤ 4 := by nlinarith
  dsimp [comparisonDeficit]
  apply div_le_div_of_nonneg_left hs (by positivity)
  nlinarith

/-- The completed square for the comparison quadratic. -/
theorem comparison_completed_square {s r δ : ℝ} (hr : r ≠ 0) :
    (s / (2 * r) + 2 * r * δ) ^ 2 - 4 * s * δ =
      4 * r ^ 2 * (δ - s / (4 * r ^ 2)) ^ 2 := by
  field_simp [hr]
  ring

/-- The exact gap expression, prior to any square-root estimate. -/
theorem root_sub_sliceLowerBound {s r δ η : ℝ}
    (hr : r ≠ 0) (hδ : 1 - 2 * δ ≠ 0)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0) :
    r - sliceLowerBound s δ η =
      (Real.sqrt (4 * s * δ * (1 + 2 * η)) -
        (s / (2 * r) + 2 * r * δ)) / (1 - 2 * δ) := by
  have hbase : s / (2 * r) = 1 + s - r := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hr)).mpr
    nlinarith [hroot]
  dsimp [sliceLowerBound]
  apply (eq_div_iff hδ).mpr
  rw [sub_mul, div_mul_cancel₀ _ hδ, hbase]
  ring

/-- With zero interaction deficit, the comparison value is a lower bound. -/
theorem comparison_le_sliceLowerBound_zero {s r δ : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0) :
    r ≤ sliceLowerBound s δ 0 := by
  have hden : 0 < 1 - 2 * δ := by linarith
  have hw : 0 ≤ s / (2 * r) + 2 * r * δ := by positivity
  have hcomplete := comparison_completed_square (s := s) (δ := δ) hr.ne'
  have hupper : Real.sqrt (4 * s * δ) ≤ s / (2 * r) + 2 * r * δ := by
    apply (Real.sqrt_le_left hw).mpr
    have hnonneg : 0 ≤ 4 * r ^ 2 * (δ - s / (4 * r ^ 2)) ^ 2 := by positivity
    linarith
  have heq := root_sub_sliceLowerBound (s := s) (r := r) (δ := δ) (η := 0)
    hr.ne' hden.ne' hroot
  simp only [mul_zero, add_zero, mul_one] at heq
  have : r - sliceLowerBound s δ 0 ≤ 0 := by
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hupper) hden.le
  linarith

/-- An improving candidate must have positive interaction deficit. -/
theorem positive_interaction_of_improvement {s r δ η : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0)
    (himprove : sliceLowerBound s δ η < r) : 0 < η := by
  by_contra hn
  have hη : η ≤ 0 := le_of_not_gt hn
  have hden : 0 < 1 - 2 * δ := by linarith
  have hprod : 4 * s * δ * (1 + 2 * η) ≤ 4 * s * δ := by
    have hterm : s * δ * η ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hδ) hη
    nlinarith
  have hmono := Real.sqrt_le_sqrt hprod
  have hbound : sliceLowerBound s δ 0 ≤ sliceLowerBound s δ η := by
    dsimp [sliceLowerBound]
    simp only [mul_zero, add_zero, mul_one]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  exact (not_lt_of_ge ((comparison_le_sliceLowerBound_zero hs hr hδ hδlt hroot).trans
    hbound)) himprove

/-- Localization inequality for the logarithmic gap. -/
theorem completed_square_lt_of_improvement {s r δ η : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2)
    (hroot : r ^ 2 - (1 + s) * r + s / 2 = 0)
    (himprove : sliceLowerBound s δ η < r) :
    (δ - s / (4 * r ^ 2)) ^ 2 < 8 * (s / (4 * r ^ 2)) * δ * η := by
  have hη := positive_interaction_of_improvement hs hr hδ hδlt hroot himprove
  have hden : 0 < 1 - 2 * δ := by linarith
  have heq := root_sub_sliceLowerBound hr.ne' hden.ne' hroot (η := η)
  have hgap : 0 < Real.sqrt (4 * s * δ * (1 + 2 * η)) -
      (s / (2 * r) + 2 * r * δ) := by
    exact (div_pos_iff_of_pos_right hden).mp (by rw [← heq]; linarith)
  have hw : 0 ≤ s / (2 * r) + 2 * r * δ := by positivity
  have hsqrt := Real.sq_sqrt
    (show 0 ≤ 4 * s * δ * (1 + 2 * η) by positivity)
  have hsquare : (s / (2 * r) + 2 * r * δ) ^ 2 <
      4 * s * δ * (1 + 2 * η) := by
    nlinarith [Real.sqrt_nonneg (4 * s * δ * (1 + 2 * η))]
  have hcomplete := comparison_completed_square (s := s) (δ := δ) hr.ne'
  have hscaled : 4 * r ^ 2 * (δ - s / (4 * r ^ 2)) ^ 2 < 8 * s * δ * η := by
    nlinarith [hsquare, hcomplete]
  apply (mul_lt_mul_iff_right₀ (show 0 < 4 * r ^ 2 by positivity)).mp
  calc
    (4 * r ^ 2) * (δ - s / (4 * r ^ 2)) ^ 2
        < 8 * s * δ * η := hscaled
    _ = (4 * r ^ 2) * (8 * (s / (4 * r ^ 2)) * δ * η) := by
      field_simp [hr.ne']

/-- A purely scalar form of the small-deficit localization. -/
theorem deficit_lt_twice_reference {δ η t : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) (htsmall : t < 1 / 32)
    (hη : η ≤ δ) (hsquare : (δ - t) ^ 2 < 8 * t * δ * η) :
    δ < 2 * t := by
  by_contra hn
  have hhalf : δ / 2 ≤ δ - t := by linarith
  have hnonneg : 0 ≤ δ - t := by linarith
  have hlower : δ ^ 2 / 4 ≤ (δ - t) ^ 2 := by nlinarith
  have hprod : δ * η ≤ δ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hη hδ.le]
  have hupper : 8 * t * δ * η ≤ (8 * t) * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8 * t by positivity)
    nlinarith
  have hstrict : (8 * t) * δ ^ 2 < δ ^ 2 / 4 := by
    have := mul_lt_mul_of_pos_right (show 8 * t < 1 / 4 by linarith) (sq_pos_of_pos hδ)
    nlinarith
  linarith

/-- Every scalar candidate improving the reference curve lies in the small
deficit regime needed for the logarithmic energy estimate. -/
theorem improving_deficit_localization {s δ η : ℝ}
    (hs : 0 < s) (hssmall : s < 1 / 8)
    (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2) (hηδ : η ≤ δ)
    (himprove : sliceLowerBound s δ η < comparisonRoot s) :
    0 < δ ∧ 0 < η ∧ δ < 2 * comparisonDeficit s ∧ δ ≤ s / 2 := by
  have hr := comparisonRoot_pos hs.le
  have hroot := comparisonRoot_quadratic s
  have hη := positive_interaction_of_improvement hs.le hr hδ hδlt hroot himprove
  have hsq := completed_square_lt_of_improvement hs.le hr hδ hδlt hroot himprove
  change (δ - comparisonDeficit s) ^ 2 < 8 * comparisonDeficit s * δ * η at hsq
  have hδpos : 0 < δ := lt_of_lt_of_le hη hηδ
  have htpos := comparisonDeficit_pos hs
  have htbound := comparisonDeficit_le_quarter hs.le
  have htsmall : comparisonDeficit s < 1 / 32 := by linarith
  have hlocal := deficit_lt_twice_reference hδpos htpos.le htsmall hηδ hsq
  exact ⟨hδpos, hη, hlocal, by linarith⟩

/-- The square root appearing at the exact comparison deficit. -/
theorem sqrt_at_comparisonDeficit {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (4 * s * comparisonDeficit s) = s / comparisonRoot s := by
  have hr := comparisonRoot_pos hs
  apply (Real.sqrt_eq_iff_eq_sq (by
    have hδ : 0 ≤ comparisonDeficit s := by
      dsimp [comparisonDeficit]
      positivity
    positivity) (by positivity)).mpr
  dsimp [comparisonDeficit]
  field_simp [hr.ne']

/-- The algebraic reference minimum is attained at exactly the stated deficit. -/
theorem sliceLowerBound_at_comparisonDeficit {s : ℝ}
    (hs : 0 ≤ s) (hslt : s < 1) :
    sliceLowerBound s (comparisonDeficit s) 0 = comparisonRoot s := by
  have hr := comparisonRoot_pos hs
  have hδ := comparisonDeficit_le_quarter hs
  have hden : 1 - 2 * comparisonDeficit s ≠ 0 := by linarith
  have heq := root_sub_sliceLowerBound (s := s) (r := comparisonRoot s)
    (δ := comparisonDeficit s) (η := 0) hr.ne' hden (comparisonRoot_quadratic s)
  simp only [mul_zero, add_zero, mul_one, sqrt_at_comparisonDeficit hs] at heq
  have hz : s / comparisonRoot s -
      (s / (2 * comparisonRoot s) + 2 * comparisonRoot s * comparisonDeficit s) = 0 := by
    dsimp [comparisonDeficit]
    field_simp [hr.ne']
    ring
  rw [hz, zero_div] at heq
  linarith

/-- The exact improvement at the algebraic comparison deficit. -/
theorem root_sub_sliceLowerBound_at_comparisonDeficit {s η : ℝ}
    (hs : 0 ≤ s) (hslt : s < 1) :
    comparisonRoot s - sliceLowerBound s (comparisonDeficit s) η =
      (s / comparisonRoot s) * (Real.sqrt (1 + 2 * η) - 1) /
        (1 - 2 * comparisonDeficit s) := by
  have hr := comparisonRoot_pos hs
  have hδnonneg : 0 ≤ comparisonDeficit s := by
    dsimp [comparisonDeficit]
    positivity
  have hδ := comparisonDeficit_le_quarter hs
  have hden : 1 - 2 * comparisonDeficit s ≠ 0 := by linarith
  rw [root_sub_sliceLowerBound hr.ne' hden (comparisonRoot_quadratic s),
    Real.sqrt_mul (by positivity), sqrt_at_comparisonDeficit hs]
  congr 1
  dsimp [comparisonDeficit]
  field_simp [hr.ne']
  ring

theorem sqrt_one_add_twice_sub_one_upper {η : ℝ} (hη : 0 ≤ η) :
    Real.sqrt (1 + 2 * η) - 1 ≤ η := by
  have hupper : Real.sqrt (1 + 2 * η) ≤ 1 + η := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith [sq_nonneg η]
  linarith

theorem sqrt_one_add_twice_sub_one_lower {η : ℝ} (hη : 0 ≤ η) (hηle : η ≤ 1) :
    η / 2 ≤ Real.sqrt (1 + 2 * η) - 1 := by
  have hlower : 1 + η / 2 ≤ Real.sqrt (1 + 2 * η) := by
    apply (Real.le_sqrt (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg hη (show 0 ≤ 1 - η by linarith)]
  linarith

/-- The improvement at the reference deficit is uniformly comparable to `s*η`.
Both constants are explicit. -/
theorem reference_improvement_bounds {s η : ℝ}
    (hs : 0 ≤ s) (hsle : s ≤ 1 / 2) (hη : 0 ≤ η) (hηle : η ≤ 1) :
    s * η / 4 ≤ comparisonRoot s - sliceLowerBound s (comparisonDeficit s) η ∧
    comparisonRoot s - sliceLowerBound s (comparisonDeficit s) η ≤ 2 * s * η := by
  have hrpos := comparisonRoot_pos hs
  have hrlo := comparisonRoot_ge_one hs
  have hrhi : comparisonRoot s ≤ 2 := by
    have := comparisonRoot_le_one_add hs
    linarith
  have hδnonneg : 0 ≤ comparisonDeficit s := by
    dsimp [comparisonDeficit]
    positivity
  have hδhi := comparisonDeficit_le_quarter hs
  have hdenlo : 1 / 2 ≤ 1 - 2 * comparisonDeficit s := by linarith
  have hdenhi : 1 - 2 * comparisonDeficit s ≤ 1 := by linarith
  have hdenpos : 0 < 1 - 2 * comparisonDeficit s := by linarith
  have hratio_lo : s / 2 ≤ s / comparisonRoot s :=
    div_le_div_of_nonneg_left hs hrpos hrhi
  have hratio_hi : s / comparisonRoot s ≤ s := by
    simpa using div_le_div_of_nonneg_left hs (show (0 : ℝ) < 1 by norm_num) hrlo
  have hglo := sqrt_one_add_twice_sub_one_lower hη hηle
  have hghi := sqrt_one_add_twice_sub_one_upper hη
  have hgpos : 0 ≤ Real.sqrt (1 + 2 * η) - 1 := by linarith
  rw [root_sub_sliceLowerBound_at_comparisonDeficit hs (by linarith)]
  constructor
  · apply (le_div_iff₀ hdenpos).mpr
    have hprod := mul_le_mul hratio_lo hglo (show 0 ≤ η / 2 by positivity)
      (show 0 ≤ s / comparisonRoot s by positivity)
    have hscale := mul_le_mul_of_nonneg_left hdenhi (show 0 ≤ s * η / 4 by positivity)
    nlinarith
  · apply (div_le_iff₀ hdenpos).mpr
    have hprod := mul_le_mul hratio_hi hghi hgpos hs
    have hscale := mul_le_mul_of_nonneg_left hdenlo (show 0 ≤ 2 * s * η by positivity)
    nlinarith

/-- After localization, every improvement is bounded above by `4*s*η`. -/
theorem improvement_le_four_mul {s δ η : ℝ}
    (hs : 0 < s) (hssmall : s < 1 / 8)
    (hδ : 0 ≤ δ) (hδlt : δ < 1 / 2) (hηδ : η ≤ δ)
    (himprove : sliceLowerBound s δ η < comparisonRoot s) :
    comparisonRoot s - sliceLowerBound s δ η ≤ 4 * s * η := by
  obtain ⟨hδpos, hηpos, hlocal, hδbound⟩ :=
    improving_deficit_localization hs hssmall hδ hδlt hηδ himprove
  have hr := comparisonRoot_pos hs.le
  have hden : 0 < 1 - 2 * δ := by linarith
  have hdenhalf : 1 / 2 ≤ 1 - 2 * δ := by linarith
  have hvpos : 0 ≤ 4 * s * δ := by positivity
  have hrootupper : Real.sqrt (4 * s * δ) ≤ 2 * s := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hδbound hs.le]
  have hw : 0 ≤ s / (2 * comparisonRoot s) + 2 * comparisonRoot s * δ := by positivity
  have hcomplete := comparison_completed_square (s := s) (δ := δ) hr.ne'
  have hrootle : Real.sqrt (4 * s * δ) ≤
      s / (2 * comparisonRoot s) + 2 * comparisonRoot s * δ := by
    apply (Real.sqrt_le_left hw).mpr
    have hnonneg : 0 ≤ 4 * comparisonRoot s ^ 2 *
        (δ - s / (4 * comparisonRoot s ^ 2)) ^ 2 := by positivity
    linarith
  rw [root_sub_sliceLowerBound hr.ne' hden.ne' (comparisonRoot_quadratic s),
    Real.sqrt_mul hvpos]
  apply (div_le_iff₀ hden).mpr
  have hnum : Real.sqrt (4 * s * δ) * Real.sqrt (1 + 2 * η) -
      (s / (2 * comparisonRoot s) + 2 * comparisonRoot s * δ) ≤ 2 * s * η := by
    calc
      _ ≤ Real.sqrt (4 * s * δ) * (Real.sqrt (1 + 2 * η) - 1) := by nlinarith
      _ ≤ Real.sqrt (4 * s * δ) * η :=
        mul_le_mul_of_nonneg_left (sqrt_one_add_twice_sub_one_upper hηpos.le)
          (Real.sqrt_nonneg _)
      _ ≤ 2 * s * η := mul_le_mul_of_nonneg_right hrootupper hηpos.le
  have hscale := mul_le_mul_of_nonneg_left hdenhalf (show 0 ≤ 4 * s * η by positivity)
  nlinarith

end VolumePolynomials

end ThresholdScalar

end Papers.HeineShephard
