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

public import Papers.HeineShephard.Four.LiftPlane

/-!
# Averaging a line or plane of sections

In dimension one the length of an average is the average length.
In dimension two the comparison of areas uses the sharp second-moment
bound for the square root of the fibre area.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.QuadraticLift

open ConvexFibers PlanarExtrusion HigherLift
open PlanarInteraction (fiber_area_integrable fiber_functional_integrable
  planar_average_coordinates)

variable {e k : ℕ}

/-- A single replacement body works for every horizontal summand.
The common constant `r` includes the change of variables. -/
def Replaces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (e : ℕ) (C : ConvexBody (E × Space k)) (A : ConvexBody E) (τ : ℝ) : Prop :=
  ∀ (D : ConvexBody (E × Space e)) (r g h j : ℝ),
    (∀ x : ℝ, 0 < x → g + x * h + correction k * x ^ 2 * j =
      r * ∫ y in projection C, sliceVolume D (fiberBody C y) x) →
    ∀ x : ℝ, 0 ≤ x → r * volume.real (projection C) * sliceVolume D A x =
      g + x * h + τ * x ^ 2 * j

theorem length_add (P A : Body 1) {x : ℝ} (hx : 0 ≤ x) :
    bodyVolume (P + x • A) = bodyVolume P + x * bodyVolume A := by
  have hd : finrank ℝ (Space 1) = 0 + 1 := by simp [Space]
  let φ := mixedVolumeFunctional volume (fun _ : Fin 0 => P) hd
  have he (B : Body 1) : bodyVolume B = φ B := by
    change volume.real (B : Set (Space 1)) =
      mixedVolume volume (Fin.cons B (fun _ : Fin 0 => P) : Fin 1 → Body 1)
    rw [← mixedVolume_diagonal volume hd]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [he, he, he, φ.map_add, φ.map_nonneg_smul x hx]

theorem line_expansion (D : ConvexBody (Space 1 × Space e)) (A : Body 1)
    {x : ℝ} (hx : 0 ≤ x) :
    sliceVolume D A x = volume.real (D : Set (Space 1 × Space e)) +
      volume.real (projection D) * (x * bodyVolume A) := by
  have hi : IntegrableOn (fun y => bodyVolume (fiberBody D y)) (projection D) := by
    apply (FiberVolume.integrable_fiber_realVolume D).integrableOn.congr_fun
      (hs := (projection_compact D).measurableSet)
    intro y hy
    simp only [bodyVolume, coe_fiberBody D hy]
  have hc : IntegrableOn (fun _ : Space e => x * bodyVolume A) (projection D) :=
    integrableOn_const (projection_compact D).measure_ne_top
  rw [horizontal_integral, volume_over_projection D]
  change (∫ y in projection D, bodyVolume (fiberBody D y + x • A)) =
    (∫ y in projection D, bodyVolume (fiberBody D y)) + _
  simp_rw [length_add _ A hx]
  rw [integral_add hi hc, setIntegral_const, smul_eq_mul]

theorem line_average (e : ℕ) (C : ConvexBody (Space 1 × Space k))
    (hp : 0 < volume.real (projection C)) :
    ∃ A : Body 1, Replaces e C A 1 := by
  let Z := projection C
  let a := (∫ y in Z, bodyVolume (fiberBody C y)) / volume.real Z
  have ha : 0 ≤ a := div_nonneg
    (integral_nonneg (fun _ => bodyVolume_nonneg _)) hp.le
  obtain ⟨A, hA⟩ := exists_body_of_volume (d := 1) zero_lt_one ha
  have he : (∫ y in Z, bodyVolume (fiberBody C y)) = volume.real Z * bodyVolume A := by
    rw [hA]
    exact (mul_div_cancel₀ _ hp.ne').symm
  have hi : IntegrableOn (fun y => bodyVolume (fiberBody C y)) Z := by
    apply (FiberVolume.integrable_fiber_realVolume C).integrableOn.congr_fun
      (hs := (projection_compact C).measurableSet)
    intro y hy
    simp only [bodyVolume, coe_fiberBody C hy]
  refine ⟨A, ?_⟩
  intro D r g h j hD x hx
  let V := volume.real (D : Set (Space 1 × Space e))
  let p := volume.real (projection D)
  have hc : IntegrableOn (fun _ : Space k => V) Z :=
    integrableOn_const (projection_compact C).measure_ne_top
  have hs (z : ℝ) (hz : 0 < z) :
      g + z * h + z ^ 2 * (correction k * j) =
        r * volume.real Z * V + z * (r * volume.real Z * p * bodyVolume A) + z ^ 2 * 0 := by
    have hu := hD z hz
    simp_rw [line_expansion _ _ hz.le] at hu
    rw [integral_add hc ((hi.const_mul z).const_mul p), setIntegral_const, smul_eq_mul,
      integral_const_mul, integral_const_mul, he] at hu
    change g + z * h + correction k * z ^ 2 * j =
      r * (volume.real Z * V + p * (z * (volume.real Z * bodyVolume A))) at hu
    linarith
  obtain ⟨hg, hh, hj⟩ := compare_quadratics hs
  have hj' := (mul_eq_zero.mp hj).resolve_left (correction_pos k).ne'
  rw [line_expansion _ _ hx, hg, hh, hj']
  dsimp only [V, p, Z]
  ring

theorem positive_area_integral (C : ConvexBody (Plane × Space k))
    (hC : (0 : Plane × Space k) ∈ C) (hfull : linearHull C = ⊤) :
    0 < ∫ y in projection C, volume.real (fiberBody C y : Set Plane) := by
  rw [← volume_over_projection C]
  have ha : affineSpan ℝ (C : Set (Plane × Space k)) = ⊤ := by
    rw [affineSpan_eq_linearHull hC, hfull]
    rfl
  have hp := (C.convex.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mpr ha
  exact ENNReal.toReal_pos hp.ne' C.isCompact.measure_ne_top

open PlanarMixedForm

/-- The two-body polynomial on page 20. The average A is tested against
itself to identify the linear coefficient. -/
theorem average_expansion (C : ConvexBody (Plane × Space k))
    (hp : 0 < volume.real (projection C)) (A : ConvexBody Plane)
    (hA : ∀ φ : MinkowskiFunctional Plane,
      φ A = uniformAverage (projection C) (fun y => φ (fiberBody C y)))
    {s : ℝ} (hs : 0 ≤ s) :
    let a := uniformAverage (projection C) (fun y => volume.real (fiberBody C y : Set Plane))
    let b := volume.real (A : Set Plane)
    sliceVolume C A s = volume.real (projection C) * (a + 2 * b * s + b * s ^ 2) := by
  have hh := hA (mixedVolumeFunctional volume (fun _ : Fin 1 => A) plane_rank)
  simp_rw [← area_test, mixedArea_diagonal volume plane_rank,
    mixedArea_symm volume _ A, uniformAverage] at hh
  have he := (eq_div_iff hp.ne').mp hh
  dsimp only [uniformAverage]
  rw [plane_expansion C A hs, volume_over_projection C, linearTerm, integral_const_mul, ← he]
  field_simp

/-- The sharp area comparison in the equivalent form of the first
binary mixed-volume inequality, with the binomial coefficient explicit. -/
theorem average_inequality {a b : ℝ} (ha : 0 < a) (hb : a / correction k ≤ b) :
    0 < b ∧ (2 * b / (k + 2 : ℝ)) ^ 2 ≥ a * b / ((k + 2).choose 2 : ℝ) := by
  have hpos := (div_pos ha (correction_pos k)).trans_le hb
  refine ⟨hpos, ?_⟩
  have h := (div_le_iff₀ (correction_pos k)).mp hb
  rw [correction, ← mul_div_assoc] at h
  have hc := (le_div_iff₀ (by positivity)).mp h
  rw [Nat.cast_choose_two ℝ (k + 2)]
  push_cast
  rw [show (k : ℝ) + 2 - 1 = k + 1 by ring]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hc hpos.le, hc]

theorem plane_average (e : ℕ) (C : ConvexBody (Plane × Space k))
    (hp : 0 < volume.real (projection C)) (hC : (0 : Plane × Space k) ∈ C)
    (hfull : linearHull C = ⊤) :
    ∃ (A : ConvexBody Plane) (τ : ℝ), 1 ≤ τ ∧ Replaces e C A τ := by
  obtain ⟨A, hA, harea, _⟩ := planar_average_coordinates k C hp
  let Z := projection C
  let a := uniformAverage Z (fun y => volume.real (fiberBody C y : Set Plane))
  let b := volume.real (A : Set Plane)
  have ha : 0 < a := div_pos (positive_area_integral C hC hfull) hp
  have hb : a / correction k ≤ b := harea
  let τ := b * correction k / a
  have hτ : 1 ≤ τ := (one_le_div ha).mpr ((div_le_iff₀ (correction_pos k)).mp hb)
  have hτ' : τ * a = b * correction k := div_mul_cancel₀ _ ha.ne'
  have he : (∫ y in Z, volume.real (fiberBody C y : Set Plane)) = volume.real Z * a :=
    (mul_div_cancel₀ _ hp.ne').symm
  refine ⟨A, τ, hτ, ?_⟩
  intro D r g h j hD x hx
  let V := volume.real (D : Set (Plane × Space e))
  let p := volume.real (projection D)
  let m := linearTerm D A
  have hm : (∫ y in Z, linearTerm D (fiberBody C y)) = volume.real Z * m := by
    have hh := hA (linearTest D)
    change m = (∫ y in Z, linearTerm D (fiberBody C y)) / volume.real Z at hh
    rw [hh, mul_div_cancel₀ _ hp.ne']
  have hi : IntegrableOn (fun y => linearTerm D (fiberBody C y)) Z :=
    fiber_functional_integrable C (linearTest D)
  have hc : IntegrableOn (fun _ : Space k => V) Z :=
    integrableOn_const (projection_compact C).measure_ne_top
  have hs (z : ℝ) (hz : 0 < z) :
      g + z * h + z ^ 2 * (correction k * j) =
        r * volume.real Z * V + z * (r * volume.real Z * m) +
          z ^ 2 * (r * volume.real Z * a * p) := by
    have hu := hD z hz
    simp_rw [plane_expansion _ _ hz.le] at hu
    rw [integral_add (f := fun y => V + z * linearTerm D (fiberBody C y))
      (hc.add (hi.const_mul z)) (((fiber_area_integrable C).const_mul (z ^ 2)).mul_const p),
      integral_add hc (hi.const_mul z), setIntegral_const, smul_eq_mul,
      integral_const_mul, integral_mul_const, integral_const_mul, he, hm] at hu
    linarith
  obtain ⟨hg, hh, hj⟩ := compare_quadratics hs
  have hj' : τ * j = r * volume.real Z * b * p := by
    apply mul_right_cancel₀ (correction_pos k).ne'
    calc
      _ = τ * (correction k * j) := by ring
      _ = (r * volume.real Z * p) * (τ * a) := by rw [hj]; ring
      _ = _ := by rw [hτ']; ring
  rw [plane_expansion _ _ hx, hg, hh]
  change r * volume.real Z * (V + x * m + x ^ 2 * b * p) = _
  rw [mul_right_comm τ (x ^ 2) j, hj']
  ring

end VolumePolynomials.QuadraticLift

end

end

end Papers.HeineShephard
