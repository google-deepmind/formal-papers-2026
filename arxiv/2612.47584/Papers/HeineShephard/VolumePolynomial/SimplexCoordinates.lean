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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import TauCeti.LinearAlgebra.AffineSpace.Span

namespace Papers.HeineShephard

@[expose] public section ExplicitNormalization

/-!
# The explicit normalization box

The maximal-simplex coordinates bound the image by the unit cube. The coordinate
simplex contains the cube of side `1/d`; its elementary product volume suffices
to obtain an outer radius `d`, without needing a simplex-volume formula.
-/

noncomputable section
open Set MeasureTheory Finset Metric
open scoped Pointwise BigOperators ENNReal

namespace VolumePolynomials

/-- Affine coordinate map omitting the first barycentric coordinate. -/
def droppedCoordinateMap {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) :
    Space d →ᵃ[ℝ] Space d := AffineMap.pi (fun i => b.coord i.succ)

@[simp] theorem droppedCoordinateMap_apply {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) (x : Space d) (i : Fin d) :
    droppedCoordinateMap b x i = b.coord i.succ x := rfl

theorem droppedCoordinateMap_bijective {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) :
    Function.Bijective (droppedCoordinateMap b) := by
  constructor
  · intro x y hxy
    apply b.ext_elem
    intro i
    cases i using Fin.cases with
    | zero =>
        have hx := b.sum_coord_apply_eq_one x
        have hy := b.sum_coord_apply_eq_one y
        rw [Fin.sum_univ_succ] at hx hy
        have hh : (∑ j : Fin d, b.coord j.succ x) = ∑ j : Fin d, b.coord j.succ y := by
          apply Finset.sum_congr rfl
          intro j _
          exact congrFun hxy j
        linarith
    | succ j => exact congrFun hxy j
  · intro y
    let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y
    have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
    refine ⟨Finset.univ.affineCombination ℝ b w, ?_⟩
    funext i
    exact (b.coord_apply_combination_of_mem (Finset.mem_univ i.succ) hw).trans
      (by simp [w])

/-- Affine equivalence obtained by dropping the first barycentric coordinate. -/
def droppedCoordinateEquiv {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) :
    Space d ≃ᵃ[ℝ] Space d := AffineEquiv.ofBijective (droppedCoordinateMap_bijective b)

@[simp] theorem droppedCoordinateEquiv_apply {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) (x : Space d) (i : Fin d) :
    droppedCoordinateEquiv b x i = b.coord i.succ x := rfl

@[simp] theorem droppedCoordinateEquiv_zero_vertex {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) : droppedCoordinateEquiv b (b 0) = 0 := by
  funext i
  simp [b.coord_apply_ne i.succ_ne_zero]

theorem smallCube_subset_coordinate_image {d : ℕ} (hd : 0 < d) (K : Body d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Space d)) (hb : ∀ i, b i ∈ K) :
    Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹) ⊆ droppedCoordinateEquiv b '' (K : Set (Space d)) := by
  classical
  intro y hy
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : ∑ i, y i ≤ 1 := by
    calc
      ∑ i, y i ≤ ∑ _i : Fin d, (d : ℝ)⁻¹ := Finset.sum_le_sum (fun i _ => hy.2 i)
      _ = 1 := by simp [hdpos.ne']
  let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, y i) y
  have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w i := by
    intro i _
    cases i using Fin.cases with
    | zero => exact sub_nonneg.mpr hsum
    | succ i => exact hy.1 i
  let x := Finset.univ.affineCombination ℝ b w
  have hx : x ∈ K := (convexHull_min (Set.range_subset_iff.mpr hb) K.convex)
    (affineCombination_mem_convexHull hw0 hw)
  refine ⟨x, hx, ?_⟩
  funext i
  exact (b.coord_apply_combination_of_mem (Finset.mem_univ i.succ) hw).trans
    (by simp [w])

/-- Affine normalization with a common determinant-one
linear map and the bound on the whole Minkowski sum. -/
theorem explicit_normalization {n d : ℕ} (hd : 0 < d) (K : Fin n → Body d)
    (hvol : bodyVolume (∑ i, K i) = 1) :
    ∃ (g : Space d →L[ℝ] Space d) (p : Fin n → Space d),
      |LinearMap.det g.toLinearMap| = 1 ∧ (∀ i, p i ∈ K i) ∧
      let L : Fin n → Body d := fun i => mapBody g (translateBody (-p i) (K i))
      (∀ i, (0 : Space d) ∈ L i) ∧
        ((∑ i, L i : Body d) : Set (Space d)) ⊆
          Icc (fun _ => -(d : ℝ)) (fun _ => (d : ℝ)) := by
  classical
  let S : Body d := ∑ i, K i
  have hSpos : 0 < volume (S : Set (Space d)) := by
    have ht : 0 < (volume (S : Set (Space d))).toReal := by
      change 0 < bodyVolume S
      rw [show bodyVolume S = 1 from hvol]
      exact zero_lt_one
    exact (ENNReal.toReal_pos_iff.mp ht).1
  have hspan : affineSpan ℝ (S : Set (Space d)) = ⊤ :=
    (S.convex.addHaar_pos_iff_affineSpan_eq_top (μ := volume)).mp hSpos
  obtain ⟨b, hb, hcoord⟩ := S.isCompact.exists_affineBasis_abs_coord_le_one
    (ι := Fin (d + 1)) hspan (by simp)
  let T : Space d ≃ᵃ[ℝ] Space d := droppedCoordinateEquiv b
  let f : Space d →L[ℝ] Space d := T.linear.toContinuousLinearEquiv.toContinuousLinearMap
  let D : ℝ := |LinearMap.det f.toLinearMap|
  have hTD : volume.real (T '' (S : Set (Space d))) = D := by
    rw [bodyVolume_affine_image, show bodyVolume S = 1 from hvol, mul_one]
    rfl
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow : ((d : ℝ)⁻¹) ^ d ≤ D := by
    rw [← hTD]
    have h := measureReal_mono (smallCube_subset_coordinate_image hd S b hb)
      (show volume (T '' (S : Set (Space d))) ≠ ∞ from by
        rw [affine_image_eq_translate_linear_image]
        exact (translateBody (T 0) (mapBody f S)).isCompact.measure_lt_top.ne)
    have hcube : volume.real (Icc (0 : Space d) (fun _ => (d : ℝ)⁻¹)) =
        ((d : ℝ)⁻¹) ^ d := by
      rw [measureReal_def, Real.volume_Icc_pi_toReal
        (show (0 : Space d) ≤ (fun _ => (d : ℝ)⁻¹) from
          fun _ => inv_nonneg.mpr hdpos.le)]
      simp
    rwa [hcube] at h
  have hD : 0 < D := (pow_pos (inv_pos.mpr hdpos) d).trans_le hlow
  let a : ℝ := D ^ (-((d : ℝ)⁻¹))
  have ha : 0 < a := Real.rpow_pos_of_pos hD _
  have hapow : a ^ d = D⁻¹ := by
    dsimp [a]
    rw [Real.rpow_neg hD.le, inv_pow, Real.rpow_inv_natCast_pow hD.le hd.ne']
  have had : a ≤ d := by
    apply (pow_le_pow_iff_left₀ ha.le hdpos.le hd.ne').mp
    rw [hapow]
    have hinv := (inv_le_inv₀ hD (pow_pos (inv_pos.mpr hdpos) d)).mpr hlow
    simpa only [inv_pow, inv_inv] using hinv
  let g : Space d →L[ℝ] Space d := a • f
  have hg : |LinearMap.det g.toLinearMap| = 1 := by
    change |LinearMap.det (a • f.toLinearMap)| = 1
    rw [LinearMap.det_smul, abs_mul, abs_pow, abs_of_pos ha]
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    rw [hdim]
    change a ^ d * D = 1
    rw [hapow, inv_mul_cancel₀ hD.ne']
  obtain ⟨p, hp, hpsum⟩ := (mem_sum_body K (b 0)).mp (hb 0)
  let P : Fin n → Body d := fun i => translateBody (-p i) (K i)
  have hP0 : ∀ i, (0 : Space d) ∈ P i := by
    intro i
    simpa [P, mem_translateBody] using hp i
  have hPsum : ∑ i, P i = translateBody (-(b 0)) S := by
    simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib, hpsum, P, S] using
      weightedSum_translate K (fun i => -p i) (fun _ => 1)
  refine ⟨g, p, hg, hp, ?_⟩
  constructor
  · intro i
    exact ⟨0, hP0 i, map_zero g⟩
  · intro y hy
    have hmapsum : (∑ i, mapBody g (P i)) = mapBody g (∑ i, P i) :=
      (map_sum (mapBodyHom g) P Finset.univ).symm
    change y ∈ ∑ i, mapBody g (P i) at hy
    rw [hmapsum] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [hPsum] at hu
    change u ∈ translateBody (-(b 0)) S at hu
    rw [mem_translateBody, sub_neg_eq_add] at hu
    have hfu : f u = T (u + b 0) := by
      change T.linear u = T (u + b 0)
      have h := T.map_vadd (b 0) u
      simpa only [vadd_eq_add, T, droppedCoordinateEquiv_zero_vertex, add_zero] using h.symm
    have hbound : ∀ j, |g u j| ≤ d := by
      intro j
      have hc : |f u j| ≤ 1 := by
        rw [hfu]
        exact hcoord (u + b 0) hu j.succ
      change |a * f u j| ≤ d
      rw [abs_mul, abs_of_pos ha]
      exact (mul_le_of_le_one_right ha.le hc).trans had
    exact ⟨fun j => (abs_le.mp (hbound j)).1, fun j => (abs_le.mp (hbound j)).2⟩

end VolumePolynomials

end
end ExplicitNormalization

@[expose] public section PolytopeFaces

/-!
# Exposed faces and the fixed direction spaces of positive Minkowski sums

These lemmas concern the literal exposed set of a continuous linear functional.
They are valid for arbitrary nonempty compact sets where indicated; no abstract
face lattice, polytope representation, or mixed-volume assertion is assumed.

The final equality is the algebraic step needed to use the facet directions of
the single sum at weights one for every strictly positive assignment of weights.
-/

noncomputable section
open Set
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A maximizer of a sum is exactly a sum of maximizers. No attainment assumption
is needed: membership on either side already supplies the relevant points. -/
theorem exposed_add (l : E →L[ℝ] ℝ) (A B : Set E) :
    l.toExposed (A + B) = l.toExposed A + l.toExposed B := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hmax⟩
    refine ⟨a, ⟨ha, ?_⟩, b, ⟨hb, ?_⟩, rfl⟩
    · intro y hy
      have h := hmax (y + b) ⟨y, hy, b, hb, rfl⟩
      simpa only [map_add, add_le_add_iff_right] using h
    · intro y hy
      have h := hmax (a + y) ⟨a, ha, y, hy, rfl⟩
      simpa only [map_add, add_le_add_iff_left] using h
  · rintro ⟨a, ⟨ha, hma⟩, b, ⟨hb, hmb⟩, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
    rintro y ⟨u, hu, v, hv, rfl⟩
    simpa only [map_add] using add_le_add (hma u hu) (hmb v hv)

theorem exposed_smul (l : E →L[ℝ] ℝ) (A : Set E) {c : ℝ} (hc : 0 < c) :
    l.toExposed (c • A) = c • l.toExposed A := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hmax⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    intro y hy
    have h := hmax (c • y) ⟨y, hy, rfl⟩
    simp only [map_smul, smul_eq_mul] at h
    exact (mul_le_mul_iff_right₀ hc).mp h
  · rintro ⟨a, ⟨ha, hmax⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro y ⟨b, hb, rfl⟩
    simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmax b hb) hc.le

@[scoped simp] theorem exposed_singleton (l : E →L[ℝ] ℝ) (x : E) :
    l.toExposed ({x} : Set E) = {x} := by
  ext y
  simp only [ContinuousLinearMap.toExposed, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · intro h
    subst y
    exact ⟨rfl, fun z hz => by subst z; exact le_rfl⟩

theorem exposed_nonempty (l : E →L[ℝ] ℝ) {A : Set E}
    (hA : IsCompact A) (hne : A.Nonempty) : (l.toExposed A).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn hne l.continuous.continuousOn
  exact ⟨x, hx, hmax⟩

theorem vectorSpan_smul (A : Set E) {c : ℝ} (hc : c ≠ 0) :
    vectorSpan ℝ (c • A) = vectorSpan ℝ A := by
  let L : E →ₗ[ℝ] E := c • LinearMap.id
  change vectorSpan ℝ (L.toAffineMap '' A) = _
  rw [← AffineMap.map_vectorSpan]
  exact (Submodule.map_smul LinearMap.id (vectorSpan ℝ A) c hc).trans
    (Submodule.map_id _)

variable {ι : Type*}

theorem exposed_sum (l : E →L[ℝ] ℝ) (s : Finset ι) (A : ι → Set E) :
    l.toExposed (∑ i ∈ s, A i) = ∑ i ∈ s, l.toExposed (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← Set.singleton_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, exposed_add, ih]

omit [NormedSpace ℝ E] in
theorem nonempty_sum (s : Finset ι) (A : ι → Set E)
    (hA : ∀ i ∈ s, (A i).Nonempty) : (∑ i ∈ s, A i).Nonempty := by
  classical
  exact Finset.sum_induction A Set.Nonempty (fun _ _ ha hb => ha.add hb)
    (singleton_nonempty 0) hA

theorem vectorSpan_sum (s : Finset ι) (A : ι → Set E) :
    (∀ i ∈ s, (A i).Nonempty) →
      vectorSpan ℝ (∑ i ∈ s, A i) = s.sup (fun i => vectorSpan ℝ (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp [← Set.singleton_zero]
  | @insert i s hi ih =>
      intro hA
      have hs : ∀ j ∈ s, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi,
        TauCeti.vectorSpan_add (hA i (Finset.mem_insert_self i s)) (nonempty_sum s A hs),
        Finset.sup_insert, ih hs]

/-- Strictly positive rescaling preserves the direction space of a finite
Minkowski sum, without requiring the individual sets to be full dimensional. -/
theorem vectorSpan_weighted_sum (s : Finset ι) (A : ι → Set E) (t : ι → ℝ)
    (hA : ∀ i ∈ s, (A i).Nonempty) (ht : ∀ i ∈ s, 0 < t i) :
    vectorSpan ℝ (∑ i ∈ s, t i • A i) = vectorSpan ℝ (∑ i ∈ s, A i) := by
  have hne : ∀ i ∈ s, (t i • A i).Nonempty := by
    intro i hi
    exact (hA i hi).image (fun x => t i • x)
  rw [vectorSpan_sum s _ hne, vectorSpan_sum s A hA]
  apply Finset.sup_congr rfl
  intro i hi
  exact vectorSpan_smul (A i) (ht i hi).ne'

theorem exposed_weighted_sum (l : E →L[ℝ] ℝ) (s : Finset ι)
    (A : ι → Set E) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 < t i) :
    l.toExposed (∑ i ∈ s, t i • A i) = ∑ i ∈ s, t i • l.toExposed (A i) := by
  rw [exposed_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact exposed_smul l (A i) (ht i hi)

/-- The direction space of every exposed face is independent of the strictly
positive weights. In particular, its codimension-one property is unchanged. -/
theorem vectorSpan_exposed_weighted_sum (l : E →L[ℝ] ℝ) (s : Finset ι)
    (A : ι → Set E) (t : ι → ℝ)
    (hA : ∀ i ∈ s, IsCompact (A i)) (hne : ∀ i ∈ s, (A i).Nonempty)
    (ht : ∀ i ∈ s, 0 < t i) :
    vectorSpan ℝ (l.toExposed (∑ i ∈ s, t i • A i)) =
      vectorSpan ℝ (l.toExposed (∑ i ∈ s, A i)) := by
  rw [exposed_weighted_sum l s A t ht, exposed_sum]
  exact vectorSpan_weighted_sum s (fun i => l.toExposed (A i)) t
    (fun i hi => exposed_nonempty l (hA i hi) (hne i hi)) ht

end VolumePolynomials.PolytopeFaces

end
end PolytopeFaces

@[expose] public section FinitePolytope

/-!
# Finite convex hulls and their exposed faces

All operations below preserve the existence of an actual finite generating set.
Exposed faces remain finite convex hulls by Krein--Milman and the fact that an
extreme point of an exposed face is an extreme point of the original hull.
No general-position or full-dimensional hypothesis is needed.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The set is the real convex hull of a finite point set. -/
def IsFiniteHull (C : Set E) : Prop := ∃ S : Set E, S.Finite ∧ C = convexHull ℝ S

theorem IsFiniteHull.isCompact {C : Set E} (hC : IsFiniteHull C) : IsCompact C := by
  obtain ⟨S, hS, rfl⟩ := hC
  exact hS.isCompact_convexHull ℝ

theorem IsFiniteHull.convex {C : Set E} (hC : IsFiniteHull C) : Convex ℝ C := by
  obtain ⟨S, hS, rfl⟩ := hC
  exact convex_convexHull ℝ S

theorem IsFiniteHull.finite_extremePoints {C : Set E} (hC : IsFiniteHull C) :
    (C.extremePoints ℝ).Finite := by
  obtain ⟨S, hS, rfl⟩ := hC
  exact hS.subset extremePoints_convexHull_subset

theorem IsFiniteHull.singleton (x : E) : IsFiniteHull ({x} : Set E) := by
  exact ⟨{x}, finite_singleton x, (convexHull_singleton (𝕜 := ℝ) x).symm⟩

theorem IsFiniteHull.zero : IsFiniteHull (0 : Set E) := IsFiniteHull.singleton 0

theorem IsFiniteHull.affine_image {C : Set E} (hC : IsFiniteHull C)
    (f : E →ᵃ[ℝ] F) : IsFiniteHull (f '' C) := by
  obtain ⟨S, hS, rfl⟩ := hC
  exact ⟨f '' S, hS.image f, f.image_convexHull S⟩

theorem IsFiniteHull.linear_image {C : Set E} (hC : IsFiniteHull C)
    (f : E →ₗ[ℝ] F) : IsFiniteHull (f '' C) :=
  hC.affine_image f.toAffineMap

theorem IsFiniteHull.add {A B : Set E} (hA : IsFiniteHull A) (hB : IsFiniteHull B) :
    IsFiniteHull (A + B) := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨T, hT, rfl⟩ := hB
  exact ⟨S + T, hS.add hT, (convexHull_add S T).symm⟩

theorem IsFiniteHull.smul {C : Set E} (hC : IsFiniteHull C) (r : ℝ) :
    IsFiniteHull (r • C) := by
  obtain ⟨S, hS, rfl⟩ := hC
  exact ⟨r • S, hS.image (fun x => r • x), (convexHull_smul r S).symm⟩

theorem IsFiniteHull.sum {ι : Type*} (s : Finset ι) (C : ι → Set E)
    (hC : ∀ i ∈ s, IsFiniteHull (C i)) : IsFiniteHull (∑ i ∈ s, C i) := by
  exact Finset.sum_induction C IsFiniteHull (fun _ _ ha hb => ha.add hb)
    IsFiniteHull.zero hC

theorem IsFiniteHull.weighted_sum {ι : Type*} (s : Finset ι) (C : ι → Set E)
    (hC : ∀ i ∈ s, IsFiniteHull (C i)) (t : ι → ℝ) :
    IsFiniteHull (∑ i ∈ s, t i • C i) :=
  IsFiniteHull.sum s _ (fun i hi => (hC i hi).smul (t i))

/-- A face may be empty or lower dimensional; both cases are included. -/
theorem IsFiniteHull.exposed {C : Set E} (hC : IsFiniteHull C) (l : E →L[ℝ] ℝ) :
    IsFiniteHull (l.toExposed C) := by
  have he : IsExposed ℝ C (l.toExposed C) := ContinuousLinearMap.toExposed.isExposed
  have hf : ((l.toExposed C).extremePoints ℝ).Finite :=
    hC.finite_extremePoints.subset he.isExtreme.extremePoints_subset_extremePoints
  have hclosed : IsClosed (convexHull ℝ ((l.toExposed C).extremePoints ℝ)) :=
    hf.isClosed_convexHull ℝ
  refine ⟨(l.toExposed C).extremePoints ℝ, hf, ?_⟩
  have h := closure_convexHull_extremePoints (he.isCompact hC.isCompact) (he.convex hC.convex)
  rw [hclosed.closure_eq] at h
  exact h.symm

theorem IsFiniteHull.exists_finset {C : Set E} (hC : IsFiniteHull C) :
    ∃ S : Finset E, C = convexHull ℝ (S : Set E) := by
  classical
  obtain ⟨S, hS, hC⟩ := hC
  exact ⟨hS.toFinset, by simpa using hC⟩

section Volume

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

/-- A convex body with empty interior has zero ambient volume. -/
theorem volume_eq_zero_of_empty_interior {C : Set E} (hc : Convex ℝ C)
    (hC : interior C = ∅) : volume C = 0 := by
  have hspan : affineSpan ℝ C ≠ ⊤ := by
    intro h
    have hn := hc.interior_nonempty_iff_affineSpan_eq_top.mpr h
    rw [hC] at hn
    exact Set.not_nonempty_empty hn
  exact measure_mono_null (subset_affineSpan ℝ C)
    (Measure.addHaar_affineSubspace volume _ hspan)

end Volume
end VolumePolynomials.PolytopeGeometry

end
end FinitePolytope

@[expose] public section SimplexCoordinates

noncomputable section

/-!
# Coordinate simplices and their affine height

The simplex is the actual subset of coordinate space with nonnegative
coordinates and coordinate sum at most one. Its description as a finite
convex hull is proved explicitly. The affine height is the missing
barycentric coordinate, so its positive superlevel sets are homothetic
copies of the simplex.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.SimplexCoordinates

/-- Standard coordinate simplex with nonnegative entries of sum at most one. -/
def simplex (n : ℕ) : Set (Space n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Barycentric coordinate at the origin of the standard simplex. -/
def height {n : ℕ} (x : Space n) : ℝ := 1 - ∑ i, x i

theorem zero_mem_simplex (n : ℕ) : (0 : Space n) ∈ simplex n := by
  simp [simplex]

theorem coordinate_mem_simplex {n : ℕ} (i : Fin n) :
    (Pi.single i 1 : Space n) ∈ simplex n := by
  classical
  constructor
  · intro j
    by_cases hji : j = i <;> simp [hji]
  · simp

theorem simplex_convex (n : ℕ) : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      a * ∑ i, x i + b * ∑ i, y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by simpa only [mul_one] using hab

theorem simplex_closed (n : ℕ) : IsClosed (simplex n) := by
  have heq : simplex n =
      (⋂ i, {x : Space n | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x
    simp [simplex]
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem simplex_subset_unit_box (n : ℕ) :
    simplex n ⊆ Icc (0 : Space n) (fun _ => 1) := by
  intro x hx
  exact ⟨hx.1, fun i => (Finset.single_le_sum (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans hx.2⟩

theorem simplex_compact (n : ℕ) : IsCompact (simplex n) :=
  isCompact_Icc.of_isClosed_subset (simplex_closed n) (simplex_subset_unit_box n)

/-- Standard coordinate simplex bundled as a convex body. -/
def body (n : ℕ) : Body n :=
  ⟨simplex n, simplex_convex n, simplex_compact n, ⟨0, zero_mem_simplex n⟩⟩

theorem height_nonnegative {n : ℕ} {x : Space n} (hx : x ∈ simplex n) :
    0 ≤ height x := sub_nonneg.mpr hx.2

theorem height_le_one {n : ℕ} {x : Space n} (hx : x ∈ simplex n) :
    height x ≤ 1 := by
  unfold height
  exact sub_le_self _ (Finset.sum_nonneg (fun i _ => hx.1 i))

theorem continuous_height (n : ℕ) : Continuous (height : Space n → ℝ) := by
  unfold height
  fun_prop

/-- Enumeration of the origin followed by the coordinate vertices of the standard simplex. -/
def vertex (n : ℕ) : Fin (n + 1) → Space n :=
  Fin.cons 0 (fun i => Pi.single i 1)

theorem vertex_mem_simplex (n : ℕ) (i : Fin (n + 1)) : vertex n i ∈ simplex n := by
  cases i using Fin.cases with
  | zero => exact zero_mem_simplex n
  | succ i => exact coordinate_mem_simplex i

theorem simplex_eq_convexHull (n : ℕ) :
    simplex n = convexHull ℝ (Set.range (vertex n)) := by
  apply le_antisymm
  · intro x hx
    let w : Fin (n + 1) → ℝ := Fin.cons (height x) x
    apply mem_convexHull_of_exists_fintype w (vertex n)
    · intro i
      cases i using Fin.cases with
      | zero => exact height_nonnegative hx
      | succ i => exact hx.1 i
    · simp [w, Fin.sum_univ_succ, height]
    · intro i
      exact Set.mem_range_self i
    · ext j
      simp [w, vertex, Fin.sum_univ_succ, Finset.sum_apply, Pi.single_apply]
  · exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact vertex_mem_simplex n i)
      (simplex_convex n)

theorem simplex_finiteHull (n : ℕ) : PolytopeGeometry.IsFiniteHull (simplex n) :=
  ⟨range (vertex n), Set.finite_range _, simplex_eq_convexHull n⟩

/-- A fixed open box lies in the simplex; this proves positive ambient
volume without assuming a simplex-volume formula. -/
theorem simplex_volume_pos (n : ℕ) : 0 < volume.real (simplex n) := by
  let c : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hsub : Icc (0 : Space n) (fun _ => c) ⊆ simplex n := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    calc
      ∑ i, x i ≤ ∑ _ : Fin n, c := Finset.sum_le_sum (fun i _ => hx.2 i)
      _ = (n : ℝ) * c := by simp
      _ ≤ 1 := by
        dsimp [c]
        have hden : (0 : ℝ) < n + 1 := by positivity
        rw [Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
        exact (div_le_one hden).mpr (by linarith)
  have hbox : 0 < volume.real (Icc (0 : Space n) (fun _ => c)) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (a := (0 : Space n))
      (b := fun _ => c) (fun _ => hc.le)]
    simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pow_pos hc _
  exact hbox.trans_le (measureReal_mono hsub (simplex_compact n).measure_ne_top)

theorem superlevel_eq_smul {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    {x : Space n | x ∈ simplex n ∧ t ≤ height x} = (1 - t) • simplex n := by
  have hr : 0 < 1 - t := sub_pos.mpr ht1
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    refine ⟨(1 - t)⁻¹ • x, ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact mul_nonneg (inv_nonneg.mpr hr.le) (hx.1 i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← div_eq_inv_mul]
      apply (div_le_one hr).mpr
      dsimp only [height] at hxt
      linarith
    · change (1 - t) • ((1 - t)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rintro ⟨y, hy, rfl⟩
    have hsum : ∑ i, ((1 - t) • y) i = (1 - t) * ∑ i, y i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hbound : (1 - t) * ∑ i, y i ≤ 1 - t := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hr.le
    refine ⟨⟨fun i => mul_nonneg hr.le (hy.1 i), ?_⟩, ?_⟩
    · rw [hsum]
      linarith
    · unfold height
      rw [hsum]
      linarith

theorem superlevel_empty {n : ℕ} {t : ℝ} (ht : 1 < t) :
    {x : Space n | x ∈ simplex n ∧ t ≤ height x} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxt⟩
  exact (not_le_of_gt ht) (hxt.trans (height_le_one hx))

theorem superlevel_volume {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    volume.real {x : Space n | x ∈ simplex n ∧ t ≤ height x} =
      (1 - t) ^ n * volume.real (simplex n) := by
  rw [superlevel_eq_smul ht0 ht1, measureReal_def,
    Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr ht1.le),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr ht1.le) _)]
  simp only [Space, Module.finrank_pi,
    Fintype.card_fin, measureReal_def]

end VolumePolynomials.SimplexCoordinates

end
end SimplexCoordinates

end Papers.HeineShephard
