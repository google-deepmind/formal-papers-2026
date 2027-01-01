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

public import Papers.HeineShephard.Decidability.PolytopeSearch.VertexBound

/-!
# Finite certificates for the volume of a polytope

Instead of choosing a triangulation, recursively cut the body into pyramids
from an interior point and give a halfspace description at each step. The
same bound limits the number of inequalities at every node. Empty interior
in positive dimension gives a separate, zero-volume certificate.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.PolytopeSearch
open VolumePolynomials PolytopeGeometry MeasureTheory Set Matrix
open scoped Pointwise

variable {d m : ℕ}

/-- The linear functional with the specified coordinate coefficients. -/
def normal (a : Space d) : Space d →L[ℝ] ℝ :=
  ∑ j, a j • ContinuousLinearMap.proj j

theorem normal_apply (a x : Space d) : normal a x = ∑ j, a j * x j := by
  simp [normal]

theorem normal_injective : Function.Injective (normal (d := d)) := by
  intro a b h
  ext i
  have he := congrArg (fun l : Space d →L[ℝ] ℝ => l (Pi.single i 1)) h
  simpa [normal_apply, Pi.single_apply] using he

theorem normal_surjective : Function.Surjective (normal (d := d)) := by
  intro l
  refine ⟨fun i => l (Pi.single i 1), ?_⟩
  ext x
  have h : ∑ i, x i • (Pi.single i (1 : ℝ) : Space d) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa [normal_apply, mul_comm] using congrArg l h

/-- Drop the coordinate solved for by the supporting equation. -/
def dropAxis (i : Fin (d + 1)) : Space (d + 1) →ₗ[ℝ] Space d :=
  LinearMap.pi fun j => LinearMap.proj (i.succAbove j)

/-- In these coordinates the pyramid formula needs just one scalar Jacobian. -/
theorem pyramid {S : Set (Space (d + 1))} (h : IsCompact S)
    (a : Space (d + 1)) (hu : ∀ x ∈ S, normal a x = 1) (i : Fin (d + 1)) :
    volume.real (dropAxis i '' S) =
      (d + 1 : ℕ) * |a i| * volume.real (PyramidVolume.radialHull S) := by
  let I : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := 1
  let T := (I.updateRow i a).mulVecLin
  have hdet : LinearMap.det T = a i := by
    have he : ∑ j, a j • I j = a := by
      ext k
      simp [I, Finset.sum_apply, Matrix.one_apply]
    have hm := Matrix.det_updateRow_sum I i a
    rw [he] at hm
    simpa [T, I] using hm
  let U := (Comparison.splitAxis i).toContinuousLinearEquiv
  have hp (x : Space (d + 1)) (hx : x ∈ T '' S) : (U x).1 = 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    change (I.updateRow i a i) ⬝ᵥ y = 1
    rw [Matrix.updateRow_self]
    exact (normal_apply a y).symm.trans (hu _ hy)
  have he (x : Space (d + 1)) : (U (T x)).2 = dropAxis i x := by
    ext j
    change (I.updateRow i a (i.succAbove j)) ⬝ᵥ x = x (i.succAbove j)
    rw [Matrix.updateRow_ne (Fin.succAbove_ne i j)]
    exact congrFun (Matrix.one_mulVec x) _
  have hm : Prod.snd '' (U '' (T '' S)) = dropAxis i '' S := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => he x
  have hvol := PyramidVolume.realVolume_radialHull_of_frame U
    (Comparison.splitAxis_preserving i) (h.image T.continuous_of_finiteDimensional) hp
  rw [hm, ← PyramidVolume.image_radialHull] at hvol
  have htr := congrArg ENNReal.toReal
    (Measure.addHaar_image_linearMap volume T (PyramidVolume.radialHull S))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), hdet] at htr
  change volume.real (T '' PyramidVolume.radialHull S) =
    |a i| * volume.real (PyramidVolume.radialHull S) at htr
  rw [htr, Module.finrank_pi, Fintype.card_fin, abs_one] at hvol
  rw [mul_assoc, hvol]
  have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

open HalfspacePyramids PyramidVolume

/-- A finite system of normalized inequalities. -/
def region (a : Fin m → Space d) : Set (Space d) := body (normal ∘ a)

/-- The face where the indicated inequality is tight. -/
def panel (a : Fin m → Space d) (i : Fin m) : Set (Space d) := face (normal ∘ a) i

private theorem panel_exposed {a : Fin m → Space d}
    (i : Fin m) (hi : (panel a i).Nonempty) :
    panel a i = (normal (a i)).toExposed (region a) := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨hx, fun y hy => (hy i).trans (ge_of_eq hx')⟩
  · rintro ⟨hx, hmax⟩
    obtain ⟨y, hy, he⟩ := hi
    exact ⟨hx, le_antisymm (hx i) (ge_of_eq he |>.trans (hmax y hy))⟩

/-- Certificate of volume y with at most m+1 supporting hyperplanes at each node. -/
def Cert : {d : ℕ} → ℕ → Set (Space d) → ℝ → Prop
  | 0, _, _, y => y = 1
  | d + 1, m, S, y =>
    (interior S = ∅ ∧ y = 0) ∨
    ∃ t ≤ m, ∃ (b : Space (d + 1)) (a : Fin (t + 1) → Space (d + 1))
        (c : Fin (t + 1) → ℝ),
      {b} + S = region a ∧ Function.Injective a ∧ y = ∑ i, c i ∧
      ∀ i, (panel a i).Nonempty ∧ ∃ j, a i j ≠ 0 ∧
        Cert m (dropAxis j '' panel a i) ((d + 1 : ℕ) * |a i j| * c i)

private theorem translation (b : Space d) (S : Set (Space d)) :
    volume.real ({b} + S) = volume.real S := by
  rw [Set.singleton_add, measureReal_def, Set.image_add_left, measure_preimage_add]
  rfl

theorem Cert.sound {S : Set (Space d)} (hs : IsFiniteHull S) (hn : S.Nonempty)
    {y : ℝ} (hc : Cert m S y) : y = volume.real S := by
  induction d generalizing y with
  | zero =>
    have hu : S = Set.univ := by
      obtain ⟨x, hx⟩ := hn
      exact Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    simp [Cert] at hc
    simp [hu, measureReal_def, volume_pi, hc]
  | succ d ih =>
    rw [Cert] at hc
    rcases hc with ⟨he, rfl⟩ | ⟨t, _, b, a, c, he, hj, rfl, h⟩
    · rw [measureReal_def, volume_eq_zero_of_empty_interior hs.convex he, ENNReal.toReal_zero]
    have hf : IsFiniteHull (region a) := he ▸ (IsFiniteHull.singleton b).add hs
    rw [← translation b, he, region, realVolume_body_eq_sum_radialHull _
      hf.isCompact (normal_injective.comp hj)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hne, j, hne', hc⟩ := h i
    have hh : IsFiniteHull (panel a i) := by
      rw [panel_exposed i hne]
      exact hf.exposed _
    have hv := ih (hh.linear_image (dropAxis j)) (hne.image _) hc
    rw [pyramid hh.isCompact (a i) (fun _ hx => hx.2) j] at hv
    exact mul_left_cancel₀ (by positivity) hv

private theorem region_description {n : ℕ} {S : Set (Space (d + 1))} (hV : VertexBound S n)
    (hi : 0 ∈ interior S) :
    ∃ t ≤ 2 ^ n, ∃ a : Fin (t + 1) → Space (d + 1),
      S = region a ∧ Function.Injective a ∧ ∀ i, (panel a i).Nonempty := by
  have hs := hV.finite
  let A := fun _ : Fin 1 => S
  let t := fun _ : Fin 1 => (1 : ℝ)
  have ht (j) : 0 < t j := zero_lt_one
  have hn : S.Nonempty := ⟨0, interior_subset hi⟩
  have hint : 0 ∈ interior (∑ j, A j) := by simpa [A] using hi
  obtain ⟨D⟩ := exists_fixedFacets A (fun _ => hs) (fun _ => hn) ⟨0, hint⟩
  have hh := D.height_pos (fun _ => hs.isCompact) (fun _ => interior_subset hi) hint t ht
  have hb : body (D.normalized t) = S := by simpa [A, t] using D.normalized_body t ht hh
  have hf (i) : (face (D.normalized t) i).Nonempty := by
    rw [D.normalized_face (fun _ => hs.isCompact) (fun _ => hn) t ht hh]
    simpa [A, t] using PolytopeFaces.exposed_nonempty (D.normal i) hs.isCompact hn
  have hp : 0 < D.count := by
    by_contra! h
    have he : S = Set.univ := by
      rw [← hb]
      exact Set.eq_univ_of_forall fun _ i => (Nat.not_lt_of_ge
        (h.trans (Nat.zero_le i.val)) i.isLt).elim
    exact hs.isCompact.ne_univ he
  have hc : D.count ≤ 2 ^ n := by
    refine hV.faces (f := D.normal) ?_
    intro i j he
    obtain ⟨x, hx, hx'⟩ := D.strict_face_point i
    have hhx : x ∈ S := by
      have hh' : x ∈ ∑ j, t j • A j := by
        rw [D.body_eq t ht]
        intro k
        by_cases hk : k = i
        · simpa only [hk, t, one_mul] using hx.le
        · simpa only [t, one_mul] using (hx' k hk).le
      simpa [t, A] using hh'
    have hxi : x ∈ (D.normal i).toExposed S := by
      rw [exposed_eq_support_level hs.isCompact hn]
      exact ⟨hhx, by simpa [A] using hx⟩
    dsimp only at he
    rw [he, exposed_eq_support_level hs.isCompact hn] at hxi
    by_contra hij
    exact (hx' j (Ne.symm hij)).ne (by simpa [A] using hxi.2)
  choose a ha using fun i => normal_surjective (D.normalized t i)
  have he : normal ∘ a = D.normalized t := funext ha
  have hu : ∃ a : Fin D.count → Space (d + 1), S = region a ∧ Function.Injective a ∧
      ∀ i, (panel a i).Nonempty := by
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [region, he, hb]
    · exact Function.Injective.of_comp (he.symm ▸ D.normalized_injective t hh)
    · simpa only [panel, he] using hf
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hq] at hu hc
  exact ⟨q, (Nat.le_succ q).trans hc, hu⟩

/-- For a hull with at most n vertices, a single budget of 2ⁿ inequalities
at every node of the recursive certificate always suffices. -/
theorem Cert.bounded {n : ℕ} {S : Set (Space d)} (hV : VertexBound S n)
    (hn : S.Nonempty) (hm : 2 ^ n ≤ m) : Cert m S (volume.real S) := by
  induction d with
  | zero =>
    have hu : S = Set.univ := by
      obtain ⟨x, hx⟩ := hn
      exact Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    simp [Cert, hu, measureReal_def, volume_pi]
  | succ d ih =>
    rw [Cert]
    rcases (interior S).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact .inl ⟨he, by rw [measureReal_def, volume_eq_zero_of_empty_interior hV.finite.convex he,
        ENNReal.toReal_zero]⟩
    have h0 : 0 ∈ interior ({-x} + S) := by
      rw [Set.singleton_add]
      change 0 ∈ interior (Homeomorph.addLeft (-x) '' S)
      rw [← Homeomorph.image_interior]
      exact ⟨x, hx, neg_add_cancel x⟩
    have hf : VertexBound ({-x} + S) n := by
      simpa only [one_mul] using (VertexBound.singleton (-x)).add hV
    obtain ⟨t, ht, a, he, hj, hp⟩ := region_description hf h0
    rw [he] at hf
    refine .inr ⟨t, ht.trans hm, -x, a,
      fun i => volume.real (radialHull (panel a i)), he, hj, ?_, fun i => ⟨hp i, ?_⟩⟩
    · rw [← translation (-x), he]
      exact realVolume_body_eq_sum_radialHull _ hf.finite.isCompact (normal_injective.comp hj)
    · have hne : ∃ j, a i j ≠ 0 := by
        by_contra! h
        obtain ⟨y, _, hy⟩ := hp i
        change normal (a i) y = 1 at hy
        simp [normal_apply, h] at hy
      obtain ⟨j, hj⟩ := hne
      refine ⟨j, hj, ?_⟩
      have hu : VertexBound (panel a i) n := by
        rw [panel_exposed i (hp i)]
        exact hf.exposed _
      rw [← pyramid hu.finite.isCompact (a i) (fun _ hx => hx.2)]
      exact ih (hu.image _) ((hp i).image _)

theorem Cert.complete {S : Set (Space d)} (hs : IsFiniteHull S) (hn : S.Nonempty) :
    ∃ k, ∀ m ≥ k, Cert m S (volume.real S) :=
  ⟨2 ^ (S.extremePoints ℝ).ncard, fun _ hm => Cert.bounded ⟨hs, le_rfl⟩ hn hm⟩

end Papers.HeineShephard.PolytopeSearch

end
