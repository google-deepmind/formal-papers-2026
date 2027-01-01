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

public import Papers.HeineShephard.VolumePolynomial.FiniteBodyApproximation
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.MixedFacetIdentity
public import Papers.HeineShephard.VolumePolynomial.PlanarMixedForm
public import Papers.HeineShephard.VolumePolynomial.PyramidVolume

namespace Papers.HeineShephard

@[expose] public section MixedVolumeMonotonicity

/-! # Monotonicity of genuine mixed volume for arbitrary convex bodies

The finite-polytope first-variation formula is extended first by a positive
finite-simplex thickening, then by finite-hull approximation and continuity.
All reference bodies and approximations are constructed in the actual space.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_finiteHull_with_zero_interior :
    ∃ P : ConvexBody E, IsFiniteHull (P : Set E) ∧ (0 : E) ∈ interior (P : Set E) := by
  classical
  let b := Module.finBasis ℝ E
  let V : Set E := insert 0 (Set.range b)
  have hV : V.Finite := (Set.finite_range b).insert 0
  have hVne : V.Nonempty := ⟨0, Set.mem_insert _ _⟩
  let Q := finiteHullBody V hV hVne
  have hspan : affineSpan ℝ (Q : Set E) = ⊤ := by
    change affineSpan ℝ (convexHull ℝ (insert 0 (Set.range b))) = ⊤
    rw [affineSpan_convexHull, affineSpan_insert_zero, b.span_eq]
    ext x; rfl
  obtain ⟨q, hq⟩ := Q.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  refine ⟨translateBody (-q) Q,
    isFiniteHull_translateBody (finiteHullBody_isFiniteHull V hV hVne) (-q), ?_⟩
  rw [coe_translateBody, interior_vadd]
  exact ⟨q, hq, neg_add_cancel q⟩

section Measure

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_mono_first_finite_background {n : ℕ}
    (K : Fin n → ConvexBody E) (hn : 0 < n)
    (hK : ∀ i, IsFiniteHull (K i : Set E))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  classical
  let : MeasureSpace E := ⟨μ⟩
  let : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure μ)
  choose p hp using fun i => (K i).nonempty
  let L : Fin n → ConvexBody E := fun i => translateBody (-p i) (K i)
  have hL0 : ∀ i, (0 : E) ∈ L i := fun i => zero_mem_translateBody_neg (hp i)
  have hLpoly : ∀ i, IsFiniteHull (L i : Set E) :=
    fun i => isFiniteHull_translateBody (hK i) (-p i)
  obtain ⟨P, hPpoly, hPint⟩ := exists_finiteHull_with_zero_interior (E := E)
  have hP0 : (0 : E) ∈ P := interior_subset hPint
  let Q : ℝ → Fin n → ConvexBody E := fun r i => L i + r • P
  have hQ0 (r : ℝ) (i : Fin n) : (0 : E) ∈ Q r i :=
    ⟨0, hL0 i, 0, ⟨0, hP0, by simp⟩, zero_add 0⟩
  have hQpoly (r : ℝ) (i : Fin n) : IsFiniteHull (Q r i : Set E) :=
    (hLpoly i).add (hPpoly.smul r)
  have hQint {r : ℝ} (hr : 0 < r) :
      (0 : E) ∈ interior (∑ i, (Q r i : Set E)) := by
    have hsmall : (0 : E) ∈ interior (r • (P : Set E)) := by
      rw [interior_smul₀ hr.ne']
      exact ⟨0, hPint, by simp⟩
    have hsub : r • (P : Set E) ⊆ (↑(∑ i, Q r i) : Set E) := by
      intro x hx
      apply body_le_sum_of_zero_mem (Q r) (hQ0 r) (⟨0, hn⟩ : Fin n)
      exact ⟨0, hL0 _, x, hx, zero_add x⟩
    simpa only [coe_sum_body] using interior_mono hsub hsmall
  have hmono : ∀ᶠ r : ℝ in 𝓝[>] 0,
      mixedVolume μ (Fin.cons A (Q r)) ≤ mixedVolume μ (Fin.cons B (Q r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mixedVolume_mono_first_of_finite_polytopes (Q r) (hQpoly r)
      (hQ0 r) (hQint hr) A B hAB
  have hcont (C : ConvexBody E) :
      Continuous (fun r : ℝ => mixedVolume μ (Fin.cons C (Q r))) := by
    apply (continuous_mixedVolume μ (n + 1)).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : ℝ => C))
    · simp only [Fin.cons_succ, Q]
      fun_prop
  have hlim (C : ConvexBody E) :
      Tendsto (fun r : ℝ => mixedVolume μ (Fin.cons C (Q r)))
        (𝓝[>] 0) (𝓝 (mixedVolume μ (Fin.cons C L))) := by
    simpa only [Q, body_zero_smul, add_zero] using
      ((hcont C).tendsto 0).mono_left nhdsWithin_le_nhds
  have hL := le_of_tendsto_of_tendsto (hlim A) (hlim B) hmono
  have htranslate (C : ConvexBody E) :
      mixedVolume μ (Fin.cons C L) = mixedVolume μ (Fin.cons C K) := by
    have h := mixedVolume_translate μ (Fin.cons C K) (Fin.cons (0 : E) (fun i => -p i))
    have he : (fun i : Fin (n + 1) =>
        (translateBody ((Fin.cons (0 : E) (fun j : Fin n => -p j) :
            Fin (n + 1) → E) i)
          ((Fin.cons C K : Fin (n + 1) → ConvexBody E) i) : ConvexBody E)) =
        (Fin.cons C L : Fin (n + 1) → ConvexBody E) := by
      funext i
      refine Fin.cases ?_ (fun j => rfl) i
      simp only [Fin.cons_zero, translateBody_zero]
    rwa [he] at h
  simpa only [htranslate] using hL

/-- Monotonicity in a genuine argument of dimension-matched mixed volume.
There is no full-dimensional, polytope, smoothness, or centering restriction
on any of the bodies. The background is nonempty, as in every dimension at
least two. -/
theorem mixedVolume_mono_first {n : ℕ}
    (K : Fin n → ConvexBody E) (hn : 0 < n) (_hdim : finrank ℝ E = n + 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  let S : Set (Fin n → ConvexBody E) :=
    {L | mixedVolume μ (Fin.cons A L) ≤ mixedVolume μ (Fin.cons B L)}
  have hcont (C : ConvexBody E) :
      Continuous (fun L : Fin n → ConvexBody E => mixedVolume μ (Fin.cons C L)) := by
    apply (continuous_mixedVolume μ (n + 1)).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact continuous_apply j
  have hclosed : IsClosed S := isClosed_le (hcont A) (hcont B)
  have hsub : {L : Fin n → ConvexBody E | ∀ i, IsFiniteHull (L i : Set E)} ⊆ S := by
    intro L hL
    exact mixedVolume_mono_first_finite_background μ L hn hL A B hAB
  exact closure_minimal hsub hclosed (dense_finiteHullBodyTuples (E := E) n K)

/-- The dimension-matched monotonicity theorem also includes the one-dimensional
case, where there are no background bodies and mixed volume is ordinary Haar
length. -/
theorem mixedVolume_mono_first_all {n : ℕ}
    (K : Fin n → ConvexBody E) (hdim : finrank ℝ E = n + 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Fin.cons A K) ≤ mixedVolume μ (Fin.cons B K) := by
  cases n with
  | zero =>
      have hcons (C : ConvexBody E) : Fin.cons C K = fun _ : Fin 1 => C := by
        funext i
        exact Fin.cases rfl (fun j => Fin.elim0 j) i
      rw [hcons A, hcons B, mixedVolume_diagonal μ hdim A,
        mixedVolume_diagonal μ hdim B]
      exact measureReal_mono hAB B.isCompact.measure_ne_top
  | succ n =>
      exact mixedVolume_mono_first μ K (Nat.succ_pos n) hdim A B hAB

end Measure
end VolumePolynomials

end
end MixedVolumeMonotonicity

@[expose] public section MixedVolumeMultilinearMap

noncomputable section

/-! The actual mixed-volume functional as a multilinear map over `ℝ≥0`.
Mathlib's convex bodies form a module over this semiring, so no formal
differences of convex bodies and no negative dilations are introduced. -/

open MeasureTheory Module
open scoped NNReal BigOperators Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Mixed volume as a multilinear map over the nonnegative real scalars. -/
def mixedVolumeMultilinear (d : ℕ) :
    MultilinearMap (RingHom.id ℝ≥0) (fun _ : Fin d => ConvexBody E) ℝ :=
  MultilinearMap.mk' (mixedVolume μ)
    (fun K i A B => mixedVolume_add μ K i A B)
    (fun K i r A => by
      change mixedVolume μ (Function.update K i ((r : ℝ) • A)) =
        (r : ℝ) * mixedVolume μ (Function.update K i A)
      exact mixedVolume_smul μ K i A r.coe_nonneg)

@[simp] theorem mixedVolumeMultilinear_apply {d : ℕ} (K : Fin d → ConvexBody E) :
    mixedVolumeMultilinear μ d K = mixedVolume μ K := rfl

theorem mixedVolume_independent_smul {d : ℕ} (K : Fin d → ConvexBody E)
    (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i) :
    mixedVolume μ (fun i => r i • K i) = (∏ i, r i) * mixedVolume μ K := by
  let c : Fin d → ℝ≥0 := fun i => ⟨r i, hr i⟩
  have h := MultilinearMap.map_smul_univ (mixedVolumeMultilinear μ d) c K
  have hprod : ((∏ i, c i : ℝ≥0) : ℝ) = ∏ i, r i :=
    NNReal.coe_prod Finset.univ c
  change mixedVolume μ (fun i => r i • K i) =
    ((∏ i, c i : ℝ≥0) : ℝ) * mixedVolume μ K at h
  rw [hprod] at h
  exact h

theorem mixedVolume_add_all {d : ℕ} (K L : Fin d → ConvexBody E) :
    mixedVolume μ (fun i => K i + L i) =
      ∑ s : Finset (Fin d), mixedVolume μ (s.piecewise K L) := by
  have h := MultilinearMap.map_add_univ (mixedVolumeMultilinear μ d) K L
  change mixedVolume μ (K + L) =
    ∑ s : Finset (Fin d), mixedVolume μ (s.piecewise K L) at h
  have he : K + L = (fun i => K i + L i) := rfl
  rw [he] at h
  exact h

end VolumePolynomials

end
end MixedVolumeMultilinearMap

@[expose] public section CrossPlaneVolume
noncomputable section

/-!
# Volumes of sums in two transverse planes

The two planar sets share the first coordinate axis. A fiber of their sum
is the sum of the two corresponding compact intervals. Tonelli therefore
expresses the three-dimensional volume as area times transverse width in
each of the two directions. All measures here are actual Lebesgue measures.
-/

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace VolumePolynomials.CrossPlaneVolume

open PlanarExtrusion

/-- Real coordinate plane in the pair of intersecting planes. -/
abbrev Plane := ℝ × ℝ
/-- Product coordinates on three-space with a common line and two transverse axes. -/
abbrev ThreeSpace := ℝ × (ℝ × ℝ)

/-- Embed the plane using the common line and the first transverse axis. -/
def firstPlane : Plane →L[ℝ] ThreeSpace where
  toFun p := (p.1, (p.2, 0))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

/-- Embed the plane using the common line and the second transverse axis. -/
def secondPlane : Plane →L[ℝ] ThreeSpace where
  toFun p := (p.1, (0, p.2))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

/-- Minkowski sum of the sets placed in the two intersecting planes. -/
def planeSum (A B : Set Plane) : Set ThreeSpace := firstPlane '' A + secondPlane '' B

theorem planeSum_compact {A B : Set Plane} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (planeSum A B) :=
  (hA.image firstPlane.continuous).add (hB.image secondPlane.continuous)

theorem fiber_planeSum (A B : Set Plane) (y z : ℝ) :
    fiber (planeSum A B) (y, z) = fiber A y + fiber B z := by
  ext x
  constructor
  · rintro ⟨a, ⟨⟨u, v⟩, huv, rfl⟩, b, ⟨⟨r, s⟩, hrs, rfl⟩, heq⟩
    have hv : v = y := by
      simpa [firstPlane, secondPlane] using
        (congrArg (fun p : ThreeSpace => p.2.1) heq)
    have hs : s = z := by
      simpa [firstPlane, secondPlane] using
        (congrArg (fun p : ThreeSpace => p.2.2) heq)
    subst v
    subst s
    exact ⟨u, huv, r, hrs, by
      simpa [firstPlane, secondPlane] using congrArg Prod.fst heq⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨firstPlane (u, y), ⟨(u, y), hu, rfl⟩,
      secondPlane (v, z), ⟨(v, z), hv, rfl⟩, ?_⟩
    ext <;> simp [firstPlane, secondPlane, huv]

theorem length_add_nonempty_intervals {I J : Set ℝ}
    (hI : IsCompact I) (hJ : IsCompact J) (hcI : Convex ℝ I) (hcJ : Convex ℝ J)
    (hneI : I.Nonempty) (hneJ : J.Nonempty) :
    volume (I + J) = volume I + volume J := by
  have hreprI : I = Icc (sInf I) (sSup I) :=
    eq_Icc_of_connected_compact ⟨hneI, Real.convex_iff_isPreconnected.mp hcI⟩ hI
  have hreprJ : J = Icc (sInf J) (sSup J) :=
    eq_Icc_of_connected_compact ⟨hneJ, Real.convex_iff_isPreconnected.mp hcJ⟩ hJ
  have hi : sInf I ≤ sSup I := csInf_le_csSup hneI hI.bddBelow hI.bddAbove
  have hj : sInf J ≤ sSup J := csInf_le_csSup hneJ hJ.bddBelow hJ.bddAbove
  rw [hreprI, hreprJ, Icc_add_Icc hi hj, Real.volume_Icc, Real.volume_Icc,
    Real.volume_Icc]
  rw [show sSup I + sSup J - (sInf I + sInf J) =
    (sSup I - sInf I) + (sSup J - sInf J) by ring]
  exact ENNReal.ofReal_add (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)

theorem fiber_measure_planeSum {A B : Set Plane}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B)
    (y z : ℝ) :
    volume (fiber (planeSum A B) (y, z)) =
      volume (fiber A y) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) z +
      (projection A).indicator (fun _ => (1 : ℝ≥0∞)) y * volume (fiber B z) := by
  classical
  rw [fiber_planeSum]
  by_cases hy : y ∈ projection A
  · by_cases hz : z ∈ projection B
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hz, mul_one, one_mul]
      exact length_add_nonempty_intervals (fiber_compact hA y) (fiber_compact hB z)
        (fiber_convex hcA y) (fiber_convex hcB z)
        ((fiber_nonempty_iff A y).mpr hy) ((fiber_nonempty_iff B z).mpr hz)
    · have hempty : fiber B z = ∅ := Set.not_nonempty_iff_eq_empty.mp
        (fun h => hz ((fiber_nonempty_iff B z).mp h))
      simp [hempty, Set.indicator_of_notMem hz]
  · have hempty : fiber A y = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun h => hy ((fiber_nonempty_iff A y).mp h))
    simp [hempty, Set.indicator_of_notMem hy]

/-- The exact product-volume identity, including empty and degenerate sets. -/
theorem volume_planeSum {A B : Set Plane}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B) :
    volume (planeSum A B) =
      volume A * volume (projection B) + volume (projection A) * volume B := by
  have ha : Measurable (fun y => volume (fiber A y)) :=
    measurable_measure_prodMk_right hA.measurableSet
  have hb : Measurable (fun z => volume (fiber B z)) :=
    measurable_measure_prodMk_right hB.measurableSet
  have hpA : IsCompact (projection A) := hA.image continuous_snd
  have hpB : IsCompact (projection B) := hB.image continuous_snd
  have hia : Measurable ((projection A).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hpA.measurableSet
  have hib : Measurable ((projection B).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hpB.measurableSet
  have hvolA : (∫⁻ y : ℝ, volume (fiber A y)) = volume A :=
    (Measure.prod_apply_symm hA.measurableSet).symm
  have hvolB : (∫⁻ z : ℝ, volume (fiber B z)) = volume B :=
    (Measure.prod_apply_symm hB.measurableSet).symm
  calc
    volume (planeSum A B) = ∫⁻ p : Plane, volume (fiber (planeSum A B) p) :=
      Measure.prod_apply_symm (planeSum_compact hA hB).measurableSet
    _ = ∫⁻ p : Plane,
        volume (fiber A p.1) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) p.2 +
        (projection A).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * volume (fiber B p.2) :=
      lintegral_congr (fun p => fiber_measure_planeSum hA hB hcA hcB p.1 p.2)
    _ = (∫⁻ p : Plane,
        volume (fiber A p.1) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) p.2) +
        ∫⁻ p : Plane,
        (projection A).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * volume (fiber B p.2) :=
      lintegral_add_left ((ha.comp measurable_fst).mul (hib.comp measurable_snd)) _
    _ = (∫⁻ y, volume (fiber A y)) *
        (∫⁻ z, (projection B).indicator (fun _ => (1 : ℝ≥0∞)) z) +
        (∫⁻ y, (projection A).indicator (fun _ => (1 : ℝ≥0∞)) y) *
        ∫⁻ z, volume (fiber B z) := by
      rw [Measure.volume_eq_prod, lintegral_prod_mul ha.aemeasurable hib.aemeasurable,
        lintegral_prod_mul hia.aemeasurable hb.aemeasurable]
    _ = volume A * volume (projection B) + volume (projection A) * volume B := by
      rw [hvolA, hvolB,
        lintegral_indicator_const hpA.measurableSet,
        lintegral_indicator_const hpB.measurableSet, one_mul, one_mul]

theorem realVolume_planeSum {A B : Set Plane}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B) :
    volume.real (planeSum A B) =
      volume.real A * volume.real (projection B) + volume.real (projection A) * volume.real B := by
  have hpA : IsCompact (projection A) := hA.image continuous_snd
  have hpB : IsCompact (projection B) := hB.image continuous_snd
  have h := congrArg ENNReal.toReal (volume_planeSum hA hB hcA hcB)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hA.measure_ne_top hpB.measure_ne_top)
      (ENNReal.mul_ne_top hpA.measure_ne_top hB.measure_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  exact h

theorem projection_smul (r : ℝ) (A : Set Plane) :
    projection (r • A) = r • projection A := by
  ext y
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, hpy⟩
    exact ⟨q.2, ⟨q, hq, rfl⟩, hpy⟩
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨r • p, ⟨p, hp, rfl⟩, rfl⟩

theorem realVolume_smul_plane (A : Set Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • A) = r ^ 2 * volume.real A := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  simp only [measureReal_def,
    Measure.addHaar_smul_of_nonneg (volume : Measure Plane) hr A,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  simp

theorem realVolume_smul_line (A : Set ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • A) = r * volume.real A := by
  simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr A,
    Module.finrank_self, pow_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]

/-- Repeated coefficients for two transverse planar summands, derived from
the volume of every nonnegative weighted sum. -/
theorem realVolume_planeSum_smul {A B : Set Plane}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    volume.real (planeSum (s • A) (t • B)) =
      (volume.real A * volume.real (projection B)) * s ^ 2 * t +
      (volume.real (projection A) * volume.real B) * s * t ^ 2 := by
  rw [realVolume_planeSum (hA.smul s) (hB.smul t) (hcA.smul s) (hcB.smul t),
    projection_smul, projection_smul,
    realVolume_smul_plane A hs, realVolume_smul_plane B ht,
    realVolume_smul_line (projection A) hs, realVolume_smul_line (projection B) ht]
  ring

/-- The cyclic-product cancellation used when all three planes share a line.
The two angular factors occur once on each side. This algebraic lemma is
kept separate from the geometric task of deriving its six coefficients. -/
theorem cyclic_product
    (A₀ A₁ A₂ w₀ w₁ w₂ a b : ℝ) :
    (A₀ * w₁) * (|a| * A₁ * w₂) * (|b| * w₀ * A₂) =
      (|b| * A₀ * w₂) * (w₀ * A₁) * (|a| * w₁ * A₂) := by
  ring

end VolumePolynomials.CrossPlaneVolume

end
end CrossPlaneVolume

@[expose] public section ExponentialKernel

/-!
# A Hilbert-space realization of the corner-energy kernel

The feature function `1_{t ≤ x} exp ((t-x)/2)` is an actual element of real L².
Its inner product with the feature at `y` is exactly `exp (-|x-y|/2)`.
This provides positivity and Cauchy–Schwarz for the kernel without assuming
a Fourier-transform formula.
-/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials

/-- Exponential kernel of half the absolute difference of logarithmic slopes. -/
noncomputable def cornerKernel (x y : ℝ) : ℝ := Real.exp (-|x - y| / 2)

theorem cornerKernel_of_le {x y : ℝ} (hxy : x ≤ y) :
    cornerKernel x y = Real.exp ((x - y) / 2) := by
  unfold cornerKernel
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  congr 1
  ring

theorem cornerKernel_of_ge {x y : ℝ} (hyx : y ≤ x) :
    cornerKernel x y = Real.exp ((y - x) / 2) := by
  unfold cornerKernel
  rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  congr 1
  ring

theorem cornerKernel_pos (x y : ℝ) : 0 < cornerKernel x y := Real.exp_pos _

theorem cornerKernel_le_one (x y : ℝ) : cornerKernel x y ≤ 1 := by
  unfold cornerKernel
  apply Real.exp_le_one_iff.mpr
  linarith [abs_nonneg (x - y)]

theorem continuous_cornerKernel (x : ℝ) : Continuous (cornerKernel x) := by
  unfold cornerKernel
  fun_prop

theorem integrable_cornerKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (cornerKernel x) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_cornerKernel x).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  simpa only [Real.norm_eq_abs, abs_of_pos (cornerKernel_pos x y)] using
    cornerKernel_le_one x y

/-- One-sided exponential profile ending at the chosen logarithmic slope. -/
noncomputable def cornerFeatureFn (x : ℝ) : ℝ → ℝ :=
  (Iic x).indicator (fun t => Real.exp ((t - x) / 2))

theorem cornerFeatureFn_sq (x t : ℝ) :
    cornerFeatureFn x t ^ 2 = (Iic x).indicator (fun z => Real.exp (z - x)) t := by
  by_cases ht : t ≤ x
  · simp only [cornerFeatureFn, indicator_of_mem (show t ∈ Iic x from ht)]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  · simp [cornerFeatureFn, ht]

theorem cornerFeatureFn_measurable (x : ℝ) : Measurable (cornerFeatureFn x) := by
  apply Measurable.indicator _ measurableSet_Iic
  fun_prop

theorem cornerFeatureFn_memLp (x : ℝ) : MemLp (cornerFeatureFn x) 2 := by
  apply (memLp_two_iff_integrable_sq (cornerFeatureFn_measurable x).aestronglyMeasurable).mpr
  have hi : IntegrableOn (fun t : ℝ => Real.exp (t - x)) (Iic x) := by
    change Integrable (fun t : ℝ => Real.exp (t - x)) (volume.restrict (Iic x))
    apply Integrable.congr ((integrableOn_exp_Iic x).mul_const (Real.exp x)⁻¹)
    exact Filter.Eventually.of_forall fun t => by
      dsimp only
      rw [Real.exp_sub, div_eq_mul_inv]
  simpa only [cornerFeatureFn_sq] using hi.integrable_indicator measurableSet_Iic

/-- Element of L² representing the corner kernel at the chosen slope. -/
noncomputable def cornerFeature (x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (cornerFeatureFn_memLp x).toLp (cornerFeatureFn x)

theorem cornerFeature_coe (x : ℝ) :
    (cornerFeature x : ℝ → ℝ) =ᵐ[volume] cornerFeatureFn x :=
  (cornerFeatureFn_memLp x).coeFn_toLp

theorem cornerFeatureFn_mul (x y t : ℝ) :
    cornerFeatureFn x t * cornerFeatureFn y t =
      (Iic (min x y)).indicator
        (fun z => Real.exp (-(x + y) / 2) * Real.exp z) t := by
  by_cases hx : t ≤ x <;> by_cases hy : t ≤ y
  · simp only [cornerFeatureFn, indicator_of_mem (show t ∈ Iic x from hx),
      indicator_of_mem (show t ∈ Iic y from hy),
      indicator_of_mem (show t ∈ Iic (min x y) from le_min hx hy)]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · have hn : ¬t ≤ min x y := fun h => hy (h.trans (min_le_right _ _))
    simp [cornerFeatureFn, hx, hy, hn]
  · have hn : ¬t ≤ min x y := fun h => hx (h.trans (min_le_left _ _))
    simp [cornerFeatureFn, hx, hy, hn]
  · have hn : ¬t ≤ min x y := fun h => hx (h.trans (min_le_left _ _))
    simp [cornerFeatureFn, hx, hy, hn]

theorem integral_cornerFeatureFn_mul (x y : ℝ) :
    (∫ t : ℝ, cornerFeatureFn x t * cornerFeatureFn y t) = cornerKernel x y := by
  simp_rw [cornerFeatureFn_mul]
  rw [integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_Iic,
    ← Real.exp_add]
  unfold cornerKernel
  congr 1
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

theorem inner_cornerFeature (x y : ℝ) :
    ⟪cornerFeature x, cornerFeature y⟫_ℝ = cornerKernel x y := by
  rw [L2.inner_def]
  apply Eq.trans _ (integral_cornerFeatureFn_mul x y)
  apply integral_congr_ae
  filter_upwards [cornerFeature_coe x, cornerFeature_coe y] with t hx hy
  simp only [Real.inner_apply, hx, hy]

theorem norm_cornerFeature (x : ℝ) : ‖cornerFeature x‖ = 1 := by
  have hsquare : ‖cornerFeature x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_cornerFeature]
    simp [cornerKernel]
  nlinarith [norm_nonneg (cornerFeature x)]

theorem norm_sub_cornerFeature (x y : ℝ) :
    ‖cornerFeature x - cornerFeature y‖ =
      Real.sqrt (2 - 2 * cornerKernel x y) := by
  rw [← Real.sqrt_sq (norm_nonneg (cornerFeature x - cornerFeature y)),
    norm_sub_sq_real, norm_cornerFeature, norm_cornerFeature, inner_cornerFeature]
  congr 1
  ring

theorem continuous_cornerFeature : Continuous cornerFeature := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [norm_sub_cornerFeature]
  have hcont : Continuous (fun y : ℝ => Real.sqrt (2 - 2 * cornerKernel y x)) := by
    unfold cornerKernel
    fun_prop
  simpa [cornerKernel] using hcont.tendsto x

theorem integrable_cornerFeature (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable cornerFeature μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    continuous_cornerFeature.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (norm_cornerFeature x).le

/-- Integral of the corner features against the given measure. -/
noncomputable def cornerMean (μ : Measure ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  ∫ x, cornerFeature x ∂μ

theorem inner_cornerFeature_mean (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ⟪cornerFeature x, cornerMean μ⟫_ℝ = ∫ y, cornerKernel x y ∂μ := by
  rw [cornerMean, ← integral_inner (integrable_cornerFeature μ)]
  simp_rw [inner_cornerFeature]

/-- The nonnegative Hilbert energy is the actual double integral of the kernel. -/
theorem norm_cornerMean_sq (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖cornerMean μ‖ ^ 2 = ∫ x, ∫ y, cornerKernel x y ∂μ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, cornerMean, ← integral_inner (integrable_cornerFeature μ)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [real_inner_comm]
  exact inner_cornerFeature_mean μ x

end VolumePolynomials

end ExponentialKernel

@[expose] public section SlopeAtomKernel

/-! # Exact weighted exponential kernels for arbitrary nonnegative atom data -/

noncomputable section

namespace VolumePolynomials.HalfZonotope

theorem exponential_half_log_sq {q : ℝ} (hq : 0 < q) :
    Real.exp (Real.log q / 2) ^ 2 = q := by
  rw [pow_two, ← Real.exp_add]
  have h : Real.log q / 2 + Real.log q / 2 = Real.log q := by ring
  rw [h, Real.exp_log hq]

theorem atom_exponential_moments {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) * Real.exp (-Real.log (b / a) / 2) = a ∧
      Real.sqrt (a * b) * Real.exp (Real.log (b / a) / 2) = b := by
  have hab : 0 ≤ a * b := (mul_pos ha hb).le
  have hplus : Real.sqrt (a * b) * Real.exp (Real.log (b / a) / 2) = b := by
    have hsquare : (Real.sqrt (a * b) * Real.exp (Real.log (b / a) / 2)) ^ 2 = b ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hab, exponential_half_log_sq (div_pos hb ha)]
      field_simp [ha.ne']
    have hnonneg := mul_nonneg (Real.sqrt_nonneg (a * b))
      (Real.exp_pos (Real.log (b / a) / 2)).le
    nlinarith
  refine ⟨?_, hplus⟩
  have hproduct :
      (Real.sqrt (a * b) * Real.exp (-Real.log (b / a) / 2)) *
        (Real.sqrt (a * b) * Real.exp (Real.log (b / a) / 2)) = a * b := by
    calc
      _ = Real.sqrt (a * b) ^ 2 *
          Real.exp (-Real.log (b / a) / 2 + Real.log (b / a) / 2) := by
        rw [Real.exp_add]
        ring
      _ = a * b := by
        rw [Real.sq_sqrt hab,
          show -Real.log (b / a) / 2 + Real.log (b / a) / 2 = 0 by ring,
          Real.exp_zero, mul_one]
  rw [hplus] at hproduct
  exact mul_right_cancel₀ hb.ne' hproduct

theorem weighted_cornerKernel_of_positive {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.sqrt (a * b) * Real.sqrt (c * d) *
        cornerKernel (Real.log (b / a)) (Real.log (d / c)) = min (a * d) (c * b) := by
  have hm := atom_exponential_moments ha hb
  have hn := atom_exponential_moments hc hd
  rcases le_total (Real.log (b / a)) (Real.log (d / c)) with hxy | hyx
  · have hratio : b / a ≤ d / c := by
      simpa only [Real.exp_log (div_pos hb ha), Real.exp_log (div_pos hd hc)] using
        Real.exp_le_exp.mpr hxy
    have hmin : c * b ≤ a * d := by
      have h := (div_le_div_iff₀ ha hc).mp hratio
      nlinarith
    rw [min_eq_right hmin, cornerKernel_of_le hxy]
    have he : Real.exp ((Real.log (b / a) - Real.log (d / c)) / 2) =
        Real.exp (Real.log (b / a) / 2) * Real.exp (-Real.log (d / c) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (Real.sqrt (a * b) * Real.exp (Real.log (b / a) / 2)) *
          (Real.sqrt (c * d) * Real.exp (-Real.log (d / c) / 2)) := by
        rw [he]
        ring
      _ = c * b := by rw [hm.2, hn.1]; ring
  · have hratio : d / c ≤ b / a := by
      simpa only [Real.exp_log (div_pos hd hc), Real.exp_log (div_pos hb ha)] using
        Real.exp_le_exp.mpr hyx
    have hmin : a * d ≤ c * b := by
      have h := (div_le_div_iff₀ hc ha).mp hratio
      nlinarith
    rw [min_eq_left hmin, cornerKernel_of_ge hyx]
    have he : Real.exp ((Real.log (d / c) - Real.log (b / a)) / 2) =
        Real.exp (-Real.log (b / a) / 2) * Real.exp (Real.log (d / c) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (Real.sqrt (a * b) * Real.exp (-Real.log (b / a) / 2)) *
          (Real.sqrt (c * d) * Real.exp (Real.log (d / c) / 2)) := by
        rw [he]
        ring
      _ = a * d := by rw [hm.1, hn.2]

theorem weighted_cornerKernel {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a * b) * Real.sqrt (c * d) *
        cornerKernel (Real.log (b / a)) (Real.log (d / c)) = min (a * d) (c * b) := by
  by_cases ha0 : a = 0
  · subst a
    simp [mul_nonneg hc hb]
  by_cases hb0 : b = 0
  · subst b
    simp [mul_nonneg ha hd]
  by_cases hc0 : c = 0
  · subst c
    simp [mul_nonneg ha hd]
  by_cases hd0 : d = 0
  · subst d
    simp [mul_nonneg hc hb]
  exact weighted_cornerKernel_of_positive (lt_of_le_of_ne ha (Ne.symm ha0))
    (lt_of_le_of_ne hb (Ne.symm hb0)) (lt_of_le_of_ne hc (Ne.symm hc0))
    (lt_of_le_of_ne hd (Ne.symm hd0))

end VolumePolynomials.HalfZonotope

end
end SlopeAtomKernel

end Papers.HeineShephard
