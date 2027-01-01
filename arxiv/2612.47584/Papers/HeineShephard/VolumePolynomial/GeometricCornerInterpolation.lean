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

public import Papers.HeineShephard.VolumePolynomial.CauchySpectralMeasure
public import Papers.HeineShephard.VolumePolynomial.FiniteCornerMeasures
public import Papers.HeineShephard.VolumePolynomial.FiniteRepresentedPolygons
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import TauCeti.Analysis.SpecialFunctions.Log.Bounds

namespace Papers.HeineShephard

@[expose] public section GeneralInteractionGap

/-! # The upper logarithmic interaction deficit for arbitrary convex bodies

Separate polygon deficits are retained throughout approximation. They converge
to the prescribed common deficit, so no exact-area approximation theorem is
silently assumed.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092 PolytopeGeometry

theorem polygon_interaction_with_deficits (B C : ConvexBody Plane)
    (hB : IsFiniteHull (B : Set Plane)) (hC : IsFiniteHull (C : Set Plane))
    (hBa : 0 < volume.real (B : Set Plane)) (hCa : 0 < volume.real (C : Set Plane))
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, IsInteraction B C Q ∧
      ∀ δB δC : ℝ, 0 < δB → 0 < δC →
        2 * δB ≤ min (1 / 64) (Real.exp (-1)) →
        2 * δC ≤ min (1 / 64) (Real.exp (-1)) →
        volume.real (B : Set Plane) = 1 / 2 - δB →
        volume.real (C : Set Plane) = 1 / 2 - δC →
        1 / 2 - volume.real (Q : Set Plane) ≤
          2176 * (δB ^ 2 * Real.log (1 / δB) + δC ^ 2 * Real.log (1 / δC)) := by
  obtain ⟨m, b, hb⟩ := exists_representation B hB hBa
  obtain ⟨n, c, hc⟩ := exists_representation C hC hCa
  obtain ⟨Q, hQw, hQh, hQV, _, hQrep⟩ := finite_interaction_body hb hc hBw hBh hCw hCh
  refine ⟨Q, ⟨hQw, hQh, hQV⟩, ?_⟩
  intro δB δC hδB hδC hsmallB hsmallC hareaB hareaC
  exact productEdge_body_logarithmic_deficits hb hc hBw hBh hCw hCh hQrep hQw hQh
    hδB hδC hsmallB hsmallC hareaB hareaC

theorem tendsto_deficit_log_square {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 δ)) :
    Tendsto (fun n => d n ^ 2 * Real.log (1 / d n)) atTop
      (𝓝 (δ ^ 2 * Real.log (1 / δ))) := by
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hd hδ.ne'
  have hlog := (Real.continuousAt_log (by positivity : (1 : ℝ) / δ ≠ 0)).tendsto.comp hinv
  exact (hd.pow 2).mul hlog

/-- A logarithmic gap with an explicit absolute constant. It holds for every
interaction body satisfying the already proved geometric identity, since
that identity determines its area uniquely. -/
theorem interaction_area_lower_bound {B C Q : ConvexBody Plane}
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1)
    (hQ : IsInteraction B C Q) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ < min (1 / 64) (Real.exp (-1)))
    (hBa : volume.real (B : Set Plane) = 1 / 2 - δ)
    (hCa : volume.real (C : Set Plane) = 1 / 2 - δ) :
    1 / 2 - volume.real (Q : Set Plane) ≤ 4352 * δ ^ 2 * Real.log (1 / δ) := by
  have hδhalf : δ < 1 / 2 := by
    have hs := hsmall.trans_le (min_le_left (1 / 64 : ℝ) (Real.exp (-1)))
    linarith
  have hBpos : 0 < volume.real (B : Set Plane) := by rw [hBa]; linarith
  have hCpos : 0 < volume.real (C : Set Plane) := by rw [hCa]; linarith
  obtain ⟨Bn, hBn, hBlim⟩ := exists_unit_polygon_sequence B hBpos hBw hBh
  obtain ⟨Cn, hCn, hClim⟩ := exists_unit_polygon_sequence C hCpos hCw hCh
  have hp (n : ℕ) := polygon_interaction_with_deficits (Bn n) (Cn n)
    (hBn n).1 (hCn n).1 (hBn n).2.2.2.2 (hCn n).2.2.2.2
    (hBn n).2.2.1 (hBn n).2.2.2.1 (hCn n).2.2.1 (hCn n).2.2.2.1
  choose R hRI hRbound using hp
  choose p hpR using fun n => (R n).nonempty
  let S : ℕ → ConvexBody Plane := fun n => translateBody (-(p n)) (R n)
  have hSI (n : ℕ) : IsInteraction (Bn n) (Cn n) (S n) := (hRI n).translate _
  have hSc (n : ℕ) : S n ∈ centeredUnitBodies :=
    ⟨zero_mem_translateBody_neg (hpR n), (hSI n).1, (hSI n).2.1⟩
  have hSa (n : ℕ) : volume.real (S n : Set Plane) = volume.real (R n : Set Plane) :=
    area_translate _ _
  obtain ⟨L, hLc, φ, hφ, hLlim⟩ := isCompact_centeredUnitBodies.tendsto_subseq hSc
  have hB' := hBlim.comp hφ.tendsto_atTop
  have hC' := hClim.comp hφ.tendsto_atTop
  have hLI : IsInteraction B C L := by
    refine ⟨hLc.2.1, hLc.2.2, ?_⟩
    intro A
    have hleft := (tendsto_const_nhds (x := (6 : ℝ))).mul
      ((continuous_triple A).continuousAt.tendsto.comp (hB'.prodMk_nhds hC'))
    have hright := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((continuous_mixedArea_right A).continuousAt.tendsto.comp hLlim)
    exact (isClosed_eq continuous_fst continuous_snd).mem_of_tendsto
      (hleft.prodMk_nhds hright) (Filter.Eventually.of_forall (fun n => (hSI (φ n)).2.2 A))
  have harea := interaction_area_unique hQ hLI
  rw [harea]
  let dB : ℕ → ℝ := fun n => 1 / 2 - volume.real (Bn (φ n) : Set Plane)
  let dC : ℕ → ℝ := fun n => 1 / 2 - volume.real (Cn (φ n) : Set Plane)
  have hdB : Tendsto dB atTop (𝓝 δ) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hB')
    simpa only [Function.comp_apply, hBa, sub_sub_cancel, dB] using h
  have hdC : Tendsto dC atTop (𝓝 δ) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hC')
    simpa only [Function.comp_apply, hCa, sub_sub_cancel, dC] using h
  have heB := hdB.eventually (Ioi_mem_nhds hδ)
  have heC := hdC.eventually (Ioi_mem_nhds hδ)
  have hsB := ((tendsto_const_nhds (x := (2 : ℝ))).mul hdB).eventually (Iio_mem_nhds hsmall)
  have hsC := ((tendsto_const_nhds (x := (2 : ℝ))).mul hdC).eventually (Iio_mem_nhds hsmall)
  have hbound : ∀ᶠ n in atTop,
      1 / 2 - volume.real (S (φ n) : Set Plane) ≤
        2176 * (dB n ^ 2 * Real.log (1 / dB n) + dC n ^ 2 * Real.log (1 / dC n)) := by
    filter_upwards [heB, heC, hsB, hsC] with n hb hc hsb hsc
    rw [hSa]
    exact hRbound (φ n) (dB n) (dC n) hb hc hsb.le hsc.le (by dsimp [dB]; ring)
      (by dsimp [dC]; ring)
  have hleft := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
    ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hLlim)
  have hright := (tendsto_const_nhds (x := (2176 : ℝ))).mul
    ((tendsto_deficit_log_square hδ hdB).add (tendsto_deficit_log_square hδ hdC))
  have h := le_of_tendsto_of_tendsto hleft hright hbound
  nlinarith

end VolumePolynomials.PlanarInteraction

end
end GeneralInteractionGap

@[expose] public section GeometricCornerFamily

/-! # An unbounded finite family with geometrically separated corner slopes -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

/-- Linear map scaling only the horizontal coordinate by t. -/
def stretchHorizontal (t : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v := (t * v.1, v.2)
  map_add' := by intro x y; ext <;> simp; ring
  map_smul' := by intro a x; ext <;> simp; ring

@[simp] theorem stretchHorizontal_apply (t : ℝ) (v : Plane) :
    stretchHorizontal t v = (t * v.1, v.2) := rfl

theorem cornerInteraction_stretch {t : ℝ} (ht : 0 ≤ t) (v w : Plane) :
    cornerInteraction (stretchHorizontal t v) (stretchHorizontal t w) =
      t * cornerInteraction v w := by
  simp only [cornerInteraction, stretchHorizontal_apply, mul_assoc]
  exact (mul_min_of_nonneg _ _ ht).symm

theorem cornerEnergy_stretch {t : ℝ} (ht : 0 ≤ t) (vs : List Plane) :
    cornerEnergy (vs.map (stretchHorizontal t)) = t * cornerEnergy vs := by
  induction vs with
  | nil => simp [cornerEnergy]
  | cons v vs ih =>
      simp only [List.map_cons, cornerEnergy, ih, List.map_map, Function.comp_def]
      simp only [cornerInteraction_stretch ht]
      rw [List.sum_map_mul_left]
      simp only [stretchHorizontal_apply]
      ring

/-- The list consists of `(4^i,-4^(n-1-i))` for `0≤i<n`; the recursive
definition avoids truncated natural subtraction in subsequent proofs. -/
def rawGeometricGenerators : ℕ → List Plane
  | 0 => []
  | n + 1 => (1, -(4 : ℝ) ^ n) ::
      (rawGeometricGenerators n).map (stretchHorizontal 4)

@[simp] theorem rawGeometricGenerators_length (n : ℕ) :
    (rawGeometricGenerators n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rawGeometricGenerators, ih]

theorem rawGeometricGenerators_sum (n : ℕ) :
    (rawGeometricGenerators n).sum =
      (((4 : ℝ) ^ n - 1) / 3, -((4 : ℝ) ^ n - 1) / 3) := by
  induction n with
  | zero => ext <;> norm_num [rawGeometricGenerators]
  | succ n ih =>
      rw [rawGeometricGenerators, List.sum_cons, ← map_list_sum, ih]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, stretchHorizontal_apply, pow_succ] <;>
        ring

theorem rawGeometricGenerators_bounds (n : ℕ) :
    ∀ v ∈ rawGeometricGenerators n,
      1 ≤ v.1 ∧ 1 ≤ -v.2 ∧ v.1 ≤ (4 : ℝ) ^ n ∧ -v.2 ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => simp [rawGeometricGenerators]
  | succ n ih =>
      intro v hv
      have hp : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      simp only [rawGeometricGenerators, List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | ⟨w, hw, rfl⟩
      · simp only [neg_neg, pow_succ]
        exact ⟨le_rfl, hp, by nlinarith, by nlinarith⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih w hw
        simp only [stretchHorizontal_apply, pow_succ]
        exact ⟨by linarith, h2, by linarith, by nlinarith⟩

theorem rawGeometricGenerators_signed (n : ℕ) :
    ∀ v ∈ rawGeometricGenerators n, 0 ≤ v.1 ∧ v.2 ≤ 0 := by
  intro v hv
  have h := rawGeometricGenerators_bounds n v hv
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

theorem sum_neg_snd (vs : List Plane) :
    (vs.map (fun v => -v.2)).sum = -vs.sum.2 := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih, add_comm]

theorem raw_corner_cross_sum (n : ℕ) :
    (((rawGeometricGenerators n).map (stretchHorizontal 4)).map
      (cornerInteraction (1, -(4 : ℝ) ^ n))).sum = ((4 : ℝ) ^ n - 1) / 3 := by
  have heq : ((rawGeometricGenerators n).map (stretchHorizontal 4)).map
      (cornerInteraction (1, -(4 : ℝ) ^ n)) =
        (rawGeometricGenerators n).map (fun v => -v.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    obtain ⟨h1, h2, h3, h4⟩ := rawGeometricGenerators_bounds n v hv
    have hp : (0 : ℝ) ≤ 4 ^ n := pow_nonneg (by norm_num) n
    have hprod := mul_nonneg (by linarith : 0 ≤ 4 * v.1 - 1) hp
    simp only [Function.comp_apply, cornerInteraction, stretchHorizontal_apply,
      one_mul, neg_neg]
    exact min_eq_left (by nlinarith)
  rw [heq, sum_neg_snd, rawGeometricGenerators_sum]
  ring

theorem raw_cornerEnergy_succ (n : ℕ) :
    cornerEnergy (rawGeometricGenerators (n + 1)) =
      4 * cornerEnergy (rawGeometricGenerators n) + (4 : ℝ) ^ n +
        2 * (((4 : ℝ) ^ n - 1) / 3) := by
  rw [rawGeometricGenerators, cornerEnergy, cornerEnergy_stretch (by norm_num),
    raw_corner_cross_sum]
  simp

/-- Bounds valid for every index, including zero. -/
theorem raw_cornerEnergy_bounds (n : ℕ) :
    (n : ℝ) * (4 : ℝ) ^ n ≤ 4 * cornerEnergy (rawGeometricGenerators n) ∧
      4 * cornerEnergy (rawGeometricGenerators n) ≤
        (5 / 3) * (n : ℝ) * (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [rawGeometricGenerators, cornerEnergy]
  | succ n ih =>
      have hp : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      rw [raw_cornerEnergy_succ]
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      constructor <;> nlinarith [ih.1, ih.2]

/-- Scale factor normalizing the geometric sequence of corner generators. -/
def geometricNormalizer (n : ℕ) : ℝ := 3 / ((4 : ℝ) ^ n - 1)

/-- List of geometric corner generators after rescaling. -/
def geometricGenerators (n : ℕ) : List Plane :=
  (rawGeometricGenerators n).map (fun v => geometricNormalizer n • v)

theorem geometricNormalizer_pos {n : ℕ} (hn : 0 < n) : 0 < geometricNormalizer n := by
  apply div_pos (by norm_num)
  exact sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) hn.ne')

theorem geometricNormalizer_identity {n : ℕ} (hn : 0 < n) :
    geometricNormalizer n * ((4 : ℝ) ^ n - 1) = 3 := by
  unfold geometricNormalizer
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr
    (ne_of_gt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) hn.ne')))

theorem geometricGenerators_sum {n : ℕ} (hn : 0 < n) :
    (geometricGenerators n).sum = (1, -1) := by
  rw [geometricGenerators, ← List.smul_sum, rawGeometricGenerators_sum]
  have h := geometricNormalizer_identity hn
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> nlinarith

theorem geometricGenerators_signed {n : ℕ} (hn : 0 < n) :
    ∀ v ∈ geometricGenerators n, 0 ≤ v.1 ∧ v.2 ≤ 0 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  have h := rawGeometricGenerators_signed n w hw
  exact ⟨mul_nonneg (geometricNormalizer_pos hn).le h.1,
    mul_nonpos_of_nonneg_of_nonpos (geometricNormalizer_pos hn).le h.2⟩

/-- Half the corner energy of the normalized geometric generator list. -/
def geometricDeficit (n : ℕ) : ℝ := cornerEnergy (geometricGenerators n) / 2

theorem geometricDeficit_formula (n : ℕ) :
    geometricDeficit n = geometricNormalizer n ^ 2 *
      cornerEnergy (rawGeometricGenerators n) / 2 := by
  rw [geometricDeficit, geometricGenerators, cornerEnergy_smul]

theorem geometricDeficit_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ geometricDeficit n :=
  div_nonneg (cornerEnergy_nonneg (geometricGenerators_signed hn)) (by norm_num)

/-- The deficit is that of the actual unit-width compact convex cap. -/
theorem area_geometricCap {n : ℕ} (hn : 0 < n) :
    volume.real (cap (geometricGenerators n)) = 1 / 2 - geometricDeficit n := by
  exact area_unit_cap (geometricGenerators_sum hn)

theorem geometricDeficit_weighted_bounds (n : ℕ) :
    geometricNormalizer n ^ 2 * (n : ℝ) * (4 : ℝ) ^ n / 8 ≤ geometricDeficit n ∧
      geometricDeficit n ≤ 5 * geometricNormalizer n ^ 2 * (n : ℝ) * (4 : ℝ) ^ n / 24 := by
  have h := raw_cornerEnergy_bounds n
  have hlow := mul_le_mul_of_nonneg_left h.1 (sq_nonneg (geometricNormalizer n))
  have hupp := mul_le_mul_of_nonneg_left h.2 (sq_nonneg (geometricNormalizer n))
  rw [geometricDeficit_formula]
  constructor <;> nlinarith

theorem geometricNormalizer_scaled_bounds {n : ℕ} (hn : 0 < n) :
    3 ≤ geometricNormalizer n * (4 : ℝ) ^ n ∧
      geometricNormalizer n * (4 : ℝ) ^ n ≤ 4 := by
  have hk := geometricNormalizer_pos hn
  have hidentity := geometricNormalizer_identity hn
  have hpow : (4 : ℝ) ≤ 4 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
  have hk1 : geometricNormalizer n ≤ 1 := by
    unfold geometricNormalizer
    apply (div_le_one (by linarith : 0 < (4 : ℝ) ^ n - 1)).mpr
    linarith
  constructor <;> nlinarith

/-- Exponential lower control needed to turn the first crossing into a
logarithmic bound; no monotonicity of the deficit sequence is assumed. -/
theorem geometricDeficit_bounds {n : ℕ} (hn : 0 < n) :
    ((4 : ℝ) ^ n)⁻¹ ≤ geometricDeficit n ∧
      geometricDeficit n ≤ (10 / 3) * (n : ℝ) / (4 : ℝ) ^ n := by
  have hp : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk := geometricNormalizer_scaled_bounds hn
  have hweight := geometricDeficit_weighted_bounds n
  have hsqlo : 9 ≤ (geometricNormalizer n * (4 : ℝ) ^ n) ^ 2 := by nlinarith
  have hsqup : (geometricNormalizer n * (4 : ℝ) ^ n) ^ 2 ≤ 16 := by nlinarith
  have hlo := mul_le_mul_of_nonneg_right hweight.1 hp.le
  have hup := mul_le_mul_of_nonneg_right hweight.2 hp.le
  have hnl := mul_le_mul_of_nonneg_left hsqlo hn0
  have hnu := mul_le_mul_of_nonneg_left hsqup hn0
  constructor
  · apply (inv_le_iff_one_le_mul₀ hp).mpr
    nlinarith
  · apply (le_div_iff₀ hp).mpr
    nlinarith

theorem geometricDeficit_tendsto_zero : Tendsto geometricDeficit atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ => (10 / 3 : ℝ) * (n : ℝ) / (4 : ℝ) ^ n)
      atTop (𝓝 0) := by
    simpa [pow_one, mul_div_assoc] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)).const_mul
        (10 / 3 : ℝ)
  apply squeeze_zero' _ _ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact geometricDeficit_nonneg hn
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (geometricDeficit_bounds hn).2

end VolumePolynomials.HalfZonotope

end
end GeometricCornerFamily

@[expose] public section CompactKernelMass

/-! # The exact compact-support mass test used by the lower witnesses -/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace MeasureTheory

namespace VolumePolynomials

theorem inner_cornerMean_test_eq_mass {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    ⟪cornerMean μ, cornerMean (cornerTestMeasure R)⟫_ℝ = μ.real univ := by
  rw [real_inner_comm]
  change ⟪cornerMean (cornerTestMeasure R), ∫ x, cornerFeature x ∂μ⟫_ℝ = _
  rw [← integral_inner (integrable_cornerFeature μ)]
  calc
    _ = ∫ _x, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hSupport] with x hx
      rw [real_inner_comm, inner_cornerFeature_mean, integral_cornerTestMeasure hR]
      exact cornerTestPotential_inside hx.1 hx.2
    _ = μ.real univ := by simp

/-- A measure supported on an interval has energy at least its squared mass
divided by the exact energy of the test measure. -/
theorem compact_mass_sq_le_energy {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    (μ.real univ) ^ 2 ≤ (1 + R / 2) * ‖cornerMean μ‖ ^ 2 := by
  have hCS := abs_real_inner_le_norm (cornerMean μ) (cornerMean (cornerTestMeasure R))
  have hsq := (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hCS
  rw [inner_cornerMean_test_eq_mass hR μ hSupport, sq_abs, mul_pow,
    norm_cornerMean_test_sq hR] at hsq
  simpa only [mul_comm] using hsq

theorem convolution_real_mass (μ ν : Measure ℝ) [IsFiniteMeasure ν] :
    (μ ∗ ν).real univ = μ.real univ * ν.real univ := by
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  simp only [Measure.conv, measureReal_def, Measure.map_apply hadd MeasurableSet.univ,
    preimage_univ]
  rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]

theorem convolution_interval_support {R S : ℝ} (μ ν : Measure ℝ)
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hν : ∀ᵐ y ∂ν, y ∈ Icc (-S) S) :
    ∀ᵐ z ∂(μ ∗ ν), z ∈ Icc (-(R + S)) (R + S) := by
  rw [Measure.conv]
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  apply (ae_map_iff (μ := μ.prod ν) (f := fun p : ℝ × ℝ => p.1 + p.2)
    (p := fun z : ℝ => z ∈ Icc (-(R + S)) (R + S))
    hadd.aemeasurable measurableSet_Icc).mpr
  apply (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := ν)
    (measurableSet_Icc.preimage hadd)).mpr
  filter_upwards [hμ] with x hx
  filter_upwards [hν] with y hy
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The convolution lower bound used in Proposition5.4, for every finite
positive measure supported in the stated interval. -/
theorem compact_convolution_mass_fourth_le_energy {R : ℝ} (hR : 0 ≤ R)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    (μ.real univ) ^ 4 ≤ (1 + R) * ‖cornerMean (μ ∗ μ)‖ ^ 2 := by
  have h := compact_mass_sq_le_energy (add_nonneg hR hR) (μ ∗ μ)
    (convolution_interval_support μ μ hSupport hSupport)
  rw [convolution_real_mass] at h
  convert h using 1 <;> ring

end VolumePolynomials

end CompactKernelMass

@[expose] public section GeometricCornerMeasure

/-! # The actual measures of the geometrically separated finite caps -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal MeasureTheory

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

theorem rawGeometricGenerators_product (n : ℕ) :
    ∀ v ∈ rawGeometricGenerators n,
      4 * (v.1 * (-v.2)) = (4 : ℝ) ^ n := by
  induction n with
  | zero => simp [rawGeometricGenerators]
  | succ n ih =>
      intro v hv
      simp only [rawGeometricGenerators, List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | ⟨w, hw, rfl⟩
      · simp [pow_succ, mul_comm]
      · have h := ih w hw
        simp only [stretchHorizontal_apply, pow_succ]
        nlinarith

/-- Common atom weight for the normalized geometric example. -/
def geometricWeight (n : ℕ) : ℝ :=
  geometricNormalizer n * Real.sqrt ((4 : ℝ) ^ n) / 2

theorem geometricWeight_nonneg {n : ℕ} (hn : 0 < n) :
    0 ≤ geometricWeight n := by
  exact div_nonneg (mul_nonneg (geometricNormalizer_pos hn).le (Real.sqrt_nonneg _))
    (by norm_num)

theorem geometricWeight_sq (n : ℕ) :
    geometricWeight n ^ 2 = geometricNormalizer n ^ 2 * (4 : ℝ) ^ n / 4 := by
  simp only [geometricWeight, div_pow, mul_pow,
    Real.sq_sqrt (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n)]
  norm_num

theorem edgeWeight_geometric {n : ℕ} (hn : 0 < n)
    {v : Plane} (hv : v ∈ geometricGenerators n) :
    (edgeWeight v : ℝ) = geometricWeight n := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  have hs := rawGeometricGenerators_signed n w hw
  have hp := rawGeometricGenerators_product n w hw
  have hprod : 0 ≤ (geometricNormalizer n • w).1 *
      (-(geometricNormalizer n • w).2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact mul_nonneg (mul_nonneg (geometricNormalizer_pos hn).le hs.1)
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (geometricNormalizer_pos hn).le hs.2))
  have hsq : (edgeWeight (geometricNormalizer n • w) : ℝ) ^ 2 =
      geometricWeight n ^ 2 := by
    change (Real.sqrt ((geometricNormalizer n • w).1 *
      (-(geometricNormalizer n • w).2))) ^ 2 = _
    rw [Real.sq_sqrt hprod, geometricWeight_sq]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [congrArg (geometricNormalizer n ^ 2 * ·) hp]
  exact (sq_eq_sq₀ (edgeWeight _).coe_nonneg (geometricWeight_nonneg hn)).mp hsq

@[simp] theorem edgeMeasure_real_univ (v : Plane) :
    (edgeMeasure v).real univ = (edgeWeight v : ℝ) := by
  simp [edgeMeasure]

theorem cornerMeasure_real_univ (vs : List Plane) :
    (cornerMeasure vs).real univ = (vs.map (fun v => (edgeWeight v : ℝ))).sum := by
  induction vs with
  | nil => simp [cornerMeasure]
  | cons v vs ih => simp [cornerMeasure, measureReal_add_apply, ih, add_comm]

theorem geometric_cornerMeasure_mass {n : ℕ} (hn : 0 < n) :
    (cornerMeasure (geometricGenerators n)).real univ = (n : ℝ) * geometricWeight n := by
  rw [cornerMeasure_real_univ]
  have he : (geometricGenerators n).map (fun v => (edgeWeight v : ℝ)) =
      (geometricGenerators n).map (fun _ => geometricWeight n) := by
    apply List.map_congr_left
    intro v hv
    exact edgeWeight_geometric hn hv
  rw [he, List.map_const', List.sum_replicate]
  simp [geometricGenerators, nsmul_eq_mul]

theorem edgeSlope_pos_smul {t : ℝ} (ht : 0 < t) (v : Plane) :
    edgeSlope (t • v) = edgeSlope v := by
  unfold edgeSlope
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [neg_mul_eq_mul_neg, mul_div_mul_left _ _ ht.ne']

theorem rawGeometricGenerators_slope_bounds {n : ℕ}
    {v : Plane} (hv : v ∈ rawGeometricGenerators n) :
    edgeSlope v ∈ Icc (-(n : ℝ) * Real.log 4) ((n : ℝ) * Real.log 4) := by
  obtain ⟨ha, hb, hA, hB⟩ := rawGeometricGenerators_bounds n v hv
  have hpow : (0 : ℝ) < 4 ^ n := pow_pos (by norm_num) n
  have hapos : 0 < v.1 := by linarith
  have hbpos : 0 < -v.2 := by linarith
  have hpowone : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hrlo : 1 / (4 : ℝ) ^ n ≤ (-v.2) / v.1 := by
    apply (div_le_div_iff₀ hpow hapos).mpr
    nlinarith
  have hrhi : (-v.2) / v.1 ≤ (4 : ℝ) ^ n := by
    apply (div_le_iff₀ hapos).mpr
    nlinarith
  have hlo := Real.log_le_log (div_pos (by norm_num) hpow) hrlo
  have hhi := Real.log_le_log (div_pos hbpos hapos) hrhi
  rw [Real.log_div one_ne_zero hpow.ne', Real.log_one, Real.log_pow] at hlo
  rw [Real.log_pow] at hhi
  exact ⟨by simpa [edgeSlope] using hlo, by simpa [edgeSlope] using hhi⟩

theorem geometricGenerators_slope_bounds {n : ℕ} (hn : 0 < n)
    {v : Plane} (hv : v ∈ geometricGenerators n) :
    edgeSlope v ∈ Icc (-(n : ℝ) * Real.log 4) ((n : ℝ) * Real.log 4) := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  rw [edgeSlope_pos_smul (geometricNormalizer_pos hn)]
  exact rawGeometricGenerators_slope_bounds hw

theorem cornerMeasure_support {vs : List Plane} {s : Set ℝ}
    (hs : MeasurableSet s) (hvs : ∀ v ∈ vs, edgeSlope v ∈ s) :
    ∀ᵐ x ∂cornerMeasure vs, x ∈ s := by
  induction vs with
  | nil => simp [cornerMeasure]
  | cons v vs ih =>
      rw [cornerMeasure, ae_add_measure_iff]
      refine ⟨ih (fun w hw => hvs w (List.mem_cons_of_mem v hw)), ?_⟩
      apply Measure.ae_smul_measure _ (edgeWeight v)
      exact (ae_dirac_iff hs).mpr (hvs v List.mem_cons_self)

theorem geometric_cornerMeasure_support {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂cornerMeasure (geometricGenerators n),
      x ∈ Icc (-((n : ℝ) * Real.log 4)) ((n : ℝ) * Real.log 4) := by
  apply cornerMeasure_support measurableSet_Icc
  intro v hv
  simpa only [neg_mul] using geometricGenerators_slope_bounds hn hv

/-- Half the squared corner-mean norm of the self-convolved geometric measure. -/
def geometricConvolutionDeficit (n : ℕ) : ℝ :=
  ‖cornerMean (cornerMeasure (geometricGenerators n) ∗
    cornerMeasure (geometricGenerators n))‖ ^ 2 / 2

theorem geometricConvolutionDeficit_nonneg (n : ℕ) :
    0 ≤ geometricConvolutionDeficit n := div_nonneg (sq_nonneg _) (by norm_num)

theorem geometricConvolution_mass_bound {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) * geometricWeight n) ^ 4 ≤
      2 * (1 + (n : ℝ) * Real.log 4) * geometricConvolutionDeficit n := by
  have hR : 0 ≤ (n : ℝ) * Real.log 4 :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num))
  have h := compact_convolution_mass_fourth_le_energy hR
    (cornerMeasure (geometricGenerators n)) (geometric_cornerMeasure_support hn)
  rw [geometric_cornerMeasure_mass hn] at h
  dsimp only [geometricConvolutionDeficit]
  nlinarith

theorem geometricDeficit_weight_bounds (n : ℕ) :
    (n : ℝ) * geometricWeight n ^ 2 / 2 ≤ geometricDeficit n ∧
      geometricDeficit n ≤ (5 / 6) * (n : ℝ) * geometricWeight n ^ 2 := by
  have h := geometricDeficit_weighted_bounds n
  rw [geometricWeight_sq]
  constructor <;> nlinarith

/-- A bound of logarithmic size on the full unbounded finite family. The
quantity on the left is the genuine exponential-kernel convolution energy. -/
theorem geometricConvolutionDeficit_lower {n : ℕ} (hn : 0 < n) :
    (6 / 25) * (n : ℝ) * geometricDeficit n ^ 2 ≤ geometricConvolutionDeficit n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ := geometricDeficit_nonneg hn
  have hη := geometricConvolutionDeficit_nonneg n
  have hw := geometricWeight_nonneg hn
  have hupper := (geometricDeficit_weight_bounds n).2
  have hsq : geometricDeficit n ^ 2 ≤
      ((5 / 6) * (n : ℝ) * geometricWeight n ^ 2) ^ 2 := by
    exact (sq_le_sq₀ hδ (by positivity)).mpr hupper
  have hmass := geometricConvolution_mass_bound hn
  have hlog : 1 + (n : ℝ) * Real.log 4 ≤ 3 * n := by
    nlinarith [mul_le_mul_of_nonneg_left Real.log_four_le_two hn0.le]
  have hηbound : ((n : ℝ) * geometricWeight n) ^ 4 ≤
      6 * n * geometricConvolutionDeficit n := by
    nlinarith [mul_le_mul_of_nonneg_right hlog hη]
  have hsquared := mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))
  have hfinal : (n : ℝ) * ((6 / 25) * n * geometricDeficit n ^ 2) ≤
      (n : ℝ) * geometricConvolutionDeficit n := by
    nlinarith
  exact Iff.mp (mul_le_mul_iff_right₀ hn0) hfinal

end VolumePolynomials.HalfZonotope

end
end GeometricCornerMeasure

@[expose] public section GeometricCornerInterpolation

/-! # Every small deficit is attained by an explicit finite cap -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology MeasureTheory

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

@[simp] theorem geometricDeficit_one : geometricDeficit 1 = 1 / 2 := by
  norm_num [geometricDeficit, geometricGenerators, geometricNormalizer,
    rawGeometricGenerators, cornerEnergy]

/-- A first crossing, not an assumption of monotonicity, selects a finite
member for every positive deficit at most one half. -/
theorem exists_geometricDeficit_crossing {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧ δ ≤ geometricDeficit n ∧ geometricDeficit (n + 1) < δ := by
  have hevent : ∀ᶠ n : ℕ in atTop, geometricDeficit n < δ :=
    (tendsto_order.mp geometricDeficit_tendsto_zero).2 δ hδ
  have hex : ∃ n : ℕ, 0 < n ∧ geometricDeficit n < δ := by
    obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (1 : ℕ)).and hevent).exists
    exact ⟨n, hn, hlt⟩
  let N := Nat.find hex
  have hN : 0 < N ∧ geometricDeficit N < δ := Nat.find_spec hex
  have hN1 : N ≠ 1 := by
    intro heq
    have h := hN.2
    rw [heq, geometricDeficit_one] at h
    linarith
  have hN2 : 2 ≤ N := by omega
  refine ⟨N - 1, by omega, ?_, ?_⟩
  · by_contra h
    have hp : 0 < N - 1 ∧ geometricDeficit (N - 1) < δ :=
      ⟨by omega, lt_of_not_ge h⟩
    exact Nat.find_min hex (by omega : N - 1 < Nat.find hex) hp
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ N)] using hN.2

theorem logarithm_le_crossing_index {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hcross : geometricDeficit (n + 1) < δ) :
    Real.log (1 / δ) ≤ 4 * n := by
  have hA : (0 : ℝ) < 4 ^ (n + 1) := pow_pos (by norm_num) _
  have hlo : 1 / (4 : ℝ) ^ (n + 1) < δ := by
    simpa only [one_div] using
      lt_of_le_of_lt (geometricDeficit_bounds (Nat.succ_pos n)).1 hcross
  have hmul : 1 < δ * (4 : ℝ) ^ (n + 1) := (div_lt_iff₀ hA).mp hlo
  have hdiv : 1 / δ ≤ (4 : ℝ) ^ (n + 1) :=
    (div_le_iff₀ hδ).mpr (by nlinarith)
  have hlog := Real.log_le_log (div_pos (by norm_num) hδ) hdiv
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound := mul_le_mul_of_nonneg_left Real.log_four_le_two
    (by positivity : (0 : ℝ) ≤ n + 1)
  nlinarith

/-- The square-root interpolation parameter is in the entire interval `[0,1]`
and attains the desired deficit exactly. -/
theorem geometric_interpolation_parameter {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (_hn : 0 < n) (hδn : δ ≤ geometricDeficit n) :
    Real.sqrt (δ / geometricDeficit n) ∈ Icc (0 : ℝ) 1 ∧
      Real.sqrt (δ / geometricDeficit n) ^ 2 * geometricDeficit n = δ := by
  have hdn : 0 < geometricDeficit n := lt_of_lt_of_le hδ hδn
  have hq : 0 ≤ δ / geometricDeficit n := (div_pos hδ hdn).le
  have hq1 : δ / geometricDeficit n ≤ 1 := (div_le_one hdn).mpr hδn
  have hsquare := Real.sq_sqrt hq
  refine ⟨⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · nlinarith [Real.sqrt_nonneg (δ / geometricDeficit n)]
  · rw [hsquare]
    exact div_mul_cancel₀ δ hdn.ne'

/-- All positive sufficiently small deficits occur in actual finite compact
convex unit-width caps; this is not merely a sequence of finite examples. -/
theorem exists_cap_with_exact_deficit {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ (n : ℕ) (t : ℝ), 0 < n ∧ t ∈ Icc (0 : ℝ) 1 ∧
      volume.real (cap (interpolatedGenerators t (geometricGenerators n))) = 1 / 2 - δ ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤
        t ^ 4 * geometricConvolutionDeficit n := by
  obtain ⟨n, hn, hδn, hcross⟩ := exists_geometricDeficit_crossing hδ hδhalf
  let t := Real.sqrt (δ / geometricDeficit n)
  obtain ⟨ht, hscale⟩ := geometric_interpolation_parameter hδ hn hδn
  have harea : volume.real (cap (interpolatedGenerators t (geometricGenerators n))) =
      1 / 2 - δ := by
    rw [area_interpolated_cap ht (geometricGenerators_signed hn) (geometricGenerators_sum hn),
      area_geometricCap hn]
    nlinarith
  refine ⟨n, t, hn, ht, harea, ?_⟩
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
end GeometricCornerInterpolation

end Papers.HeineShephard
