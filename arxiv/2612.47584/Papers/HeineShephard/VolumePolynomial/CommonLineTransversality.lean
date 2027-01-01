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

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoordinates
public import Papers.HeineShephard.VolumePolynomial.Holonomy
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section CommonLineCoordinates

noncomputable section

/-!
# Compatible coordinates for planes sharing a line

One nonzero vector on the common line is used in all three planar
parameterizations. Each plane has one fixed transverse vector. Every pair
of planes then has an actual three-dimensional coordinate equivalence,
so its positive Haar factor multiplies both repeated mixed coefficients.
No angular factor or determinant normalization is assumed.
-/

open Set Module
open scoped BigOperators

namespace VolumePolynomials.CommonLineCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Frames for three planes sharing one nonzero vector, with one transverse vector per plane. -/
structure Data (P : Fin 3 → Submodule ℝ E) where
  /-- Nonzero vector common to all three planes. -/
  z : E
  z_ne_zero : z ≠ 0
  z_mem : ∀ i, z ∈ P i
  /-- Vector completing the common direction to a basis of each plane. -/
  u : Fin 3 → E
  u_mem : ∀ i, u i ∈ P i
  u_not_line : ∀ i, u i ∉ ℝ ∙ z
  plane_span : ∀ i, P i = Submodule.span ℝ ({z, u i} : Set E)

omit [FiniteDimensional ℝ E] in
theorem transverse_pair_independent {z u : E} (hz : z ≠ 0) (hu : u ∉ ℝ ∙ z) :
    LinearIndependent ℝ (![u, z] : Fin 2 → E) := by
  apply linearIndependent_fin2.mpr
  refine ⟨hz, ?_⟩
  intro a ha
  apply hu
  exact Submodule.mem_span_singleton.mpr ⟨a, ha⟩

theorem exists_data (P : Fin 3 → Submodule ℝ E)
    (hP : ∀ i, finrank ℝ (P i) = 2) (hcommon : P 0 ⊓ P 1 ⊓ P 2 ≠ ⊥) :
    Nonempty (Data P) := by
  classical
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcommon
  have hzP (i : Fin 3) : z ∈ P i := by
    fin_cases i
    · exact hz.1.1
    · exact hz.1.2
    · exact hz.2
  have hex (i : Fin 3) : ∃ u : E, u ∈ P i ∧ u ∉ ℝ ∙ z := by
    by_contra! h
    have hle : P i ≤ ℝ ∙ z := h
    have hd := Submodule.finrank_mono hle
    rw [hP i, finrank_span_singleton hz0] at hd
    omega
  choose u hu hnot using hex
  refine ⟨⟨z, hz0, hzP, u, hu, hnot, ?_⟩⟩
  intro i
  have hli := transverse_pair_independent hz0 (hnot i)
  have hrange : Set.range (![u i, z] : Fin 2 → E) = ({z, u i} : Set E) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  have hdim : finrank ℝ (Submodule.span ℝ ({z, u i} : Set E)) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hle : Submodule.span ℝ ({z, u i} : Set E) ≤ P i := by
    apply Submodule.span_le.mpr
    rintro x (rfl | rfl)
    · exact hzP i
    · exact hu i
  exact (Submodule.eq_of_le_of_finrank_eq hle (hdim.trans (hP i).symm)).symm

/-- Parametrize plane i by the shared vector and its transverse vector. -/
def Data.planeMap {P : Fin 3 → Submodule ℝ E} (D : Data P) (i : Fin 3) :
    (ℝ × ℝ) →L[ℝ] E where
  toFun p := p.1 • D.z + p.2 • D.u i
  map_add' p q := by
    change (p.1 + q.1) • D.z + (p.2 + q.2) • D.u i =
      (p.1 • D.z + p.2 • D.u i) + (q.1 • D.z + q.2 • D.u i)
    simp only [add_smul]
    abel
  map_smul' r p := by
    change (r * p.1) • D.z + (r * p.2) • D.u i = r • (p.1 • D.z + p.2 • D.u i)
    simp only [smul_add, smul_smul]
  cont := by fun_prop

omit [FiniteDimensional ℝ E] in
@[simp] theorem Data.planeMap_apply {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (i : Fin 3) (p : ℝ × ℝ) :
    D.planeMap i p = p.1 • D.z + p.2 • D.u i := rfl

omit [FiniteDimensional ℝ E] in
theorem Data.planeMap_injective {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (i : Fin 3) : Function.Injective (D.planeMap i) := by
  intro p q hpq
  have hli := transverse_pair_independent D.z_ne_zero (D.u_not_line i)
  have hsum : (∑ j : Fin 2,
      (![p.2 - q.2, p.1 - q.1] : Fin 2 → ℝ) j • (![D.u i, D.z] : Fin 2 → E) j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
    change p.1 • D.z + p.2 • D.u i = q.1 • D.z + q.2 • D.u i at hpq
    linear_combination (norm := module) hpq
  have heq := Fintype.linearIndependent_iff.mp hli _ hsum
  exact Prod.ext (sub_eq_zero.mp (heq 1)) (sub_eq_zero.mp (heq 0))

omit [FiniteDimensional ℝ E] in
theorem Data.range_planeMap {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (i : Fin 3) : Set.range (D.planeMap i) = (P i : Set E) := by
  ext x
  rw [D.plane_span i]
  change (∃ p, D.planeMap i p = x) ↔ x ∈ Submodule.span ℝ {D.z, D.u i}
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, p.2, hp⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨(a, b), hab⟩

omit [FiniteDimensional ℝ E] in
theorem Data.transverse_not_mem_other {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) : D.u j ∉ P i := by
  intro hj
  have hji : P j ≤ P i := by
    rw [D.plane_span j]
    apply Submodule.span_le.mpr
    rintro x (rfl | rfl)
    · exact D.z_mem i
    · exact hj
  have htop : P i = ⊤ := by
    have h := hpair i j hij
    rwa [sup_eq_left.mpr hji] at h
  have he := hP i
  rw [htop, finrank_top, hdim] at he
  omega

omit [FiniteDimensional ℝ E] in
theorem Data.pair_independent {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) :
    LinearIndependent ℝ (![D.z, D.u i, D.u j] : Fin 3 → E) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha r
  have hsum : a 0 • D.z + a 1 • D.u i + a 2 • D.u j = 0 := by
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using ha
  have hterm : a 2 • D.u j ∈ P i := by
    have he : a 2 • D.u j = -(a 0 • D.z + a 1 • D.u i) := by
      linear_combination (norm := module) hsum
    rw [he]
    exact (P i).neg_mem ((P i).add_mem ((P i).smul_mem _ (D.z_mem i))
      ((P i).smul_mem _ (D.u_mem i)))
  have ha2 : a 2 = 0 := by
    by_contra hne
    exact D.transverse_not_mem_other hdim hP hpair i j hij ((P i).smul_mem_iff hne |>.mp hterm)
  rw [ha2, zero_smul, add_zero] at hsum
  have hterm1 : a 1 • D.u i ∈ ℝ ∙ D.z := by
    have he : a 1 • D.u i = -(a 0 • D.z) := eq_neg_of_add_eq_zero_right hsum
    rw [he]
    exact (ℝ ∙ D.z).neg_mem ((ℝ ∙ D.z).smul_mem _ (Submodule.mem_span_singleton_self D.z))
  have ha1 : a 1 = 0 := by
    by_contra hne
    exact D.u_not_line i ((ℝ ∙ D.z).smul_mem_iff hne |>.mp hterm1)
  rw [ha1, zero_smul, add_zero] at hsum
  have ha0 : a 0 = 0 := (smul_eq_zero.mp hsum).resolve_right D.z_ne_zero
  fin_cases r <;> assumption

/-- Basis formed by the common direction and the transverse vectors of two distinct planes. -/
def Data.pairBasis {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) : Basis (Fin 3) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (D.pair_independent hdim hP hpair i j hij)
    (by simpa only [Fintype.card_fin] using hdim.symm)

omit [FiniteDimensional ℝ E] in
theorem Data.pairBasis_apply {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) (r : Fin 3) :
    D.pairBasis hdim hP hpair i j hij r = (![D.z, D.u i, D.u j] : Fin 3 → E) r :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (D.pair_independent hdim hP hpair i j hij)
    (by simpa only [Fintype.card_fin] using hdim.symm)) r

/-- Coordinates adapted to a pair of planes meeting along the shared line. -/
def Data.pairFrame {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) : E ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
  (D.pairBasis hdim hP hpair i j hij).equivFun.toContinuousLinearEquiv.trans
    (Holonomy.coordinateExtract 0).toContinuousLinearEquiv

theorem Data.pairFrame_basis {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) (r : Fin 3) :
    D.pairFrame hdim hP hpair i j hij (D.pairBasis hdim hP hpair i j hij r) =
      (![(1, (0, 0)), (0, (1, 0)), (0, (0, 1))] : Fin 3 → ℝ × (ℝ × ℝ)) r := by
  change ((D.pairBasis hdim hP hpair i j hij).equivFun
      (D.pairBasis hdim hP hpair i j hij r) 0,
    ((D.pairBasis hdim hP hpair i j hij).equivFun
      (D.pairBasis hdim hP hpair i j hij r) 1,
     (D.pairBasis hdim hP hpair i j hij).equivFun
      (D.pairBasis hdim hP hpair i j hij r) 2)) = _
  simp only [Basis.equivFun_self]
  fin_cases r <;> norm_num

theorem Data.pairFrame_left {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) (p : ℝ × ℝ) :
    D.pairFrame hdim hP hpair i j hij (D.planeMap i p) = (p.1, (p.2, 0)) := by
  have hz := D.pairFrame_basis hdim hP hpair i j hij 0
  have hi := D.pairFrame_basis hdim hP hpair i j hij 1
  simp only [D.pairBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hz hi
  rw [D.planeMap_apply, map_add, map_smul, map_smul, hz, hi]
  ext <;> simp

theorem Data.pairFrame_right {P : Fin 3 → Submodule ℝ E}
    (D : Data P) (hdim : finrank ℝ E = 3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hpair : ∀ i j, i ≠ j → P i ⊔ P j = ⊤)
    (i j : Fin 3) (hij : i ≠ j) (p : ℝ × ℝ) :
    D.pairFrame hdim hP hpair i j hij (D.planeMap j p) = (p.1, (0, p.2)) := by
  have hz := D.pairFrame_basis hdim hP hpair i j hij 0
  have hj := D.pairFrame_basis hdim hP hpair i j hij 2
  simp only [D.pairBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hz hj
  rw [D.planeMap_apply, map_add, map_smul, map_smul, hz, hj]
  ext <;> simp

end VolumePolynomials.CommonLineCoordinates

end
end CommonLineCoordinates

@[expose] public section CommonLineVolume

noncomputable section

/-! # Actual volume identities in compatible common-line coordinates

Every pair uses the same intrinsic coordinates on each plane. Its actual
Haar factor appears in both repeated coefficients, so no determinant or
angular factor is postulated. Fiber integrability follows from Fubini on
the images of the actual total compact convex body.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.CommonLineVolume

/-- Coordinate plane used for each common-line parametrization. -/
abbrev Plane := ℝ × ℝ
/-- Real three-space split into the common coordinate and two transverse coordinates. -/
abbrev ProductThree := ℝ × Plane

/-- Lebesgue area of the planar body in the chosen frame. -/
def area (A : ConvexBody Plane) : ℝ := volume.real (A : Set Plane)
/-- Length of the projection onto the second coordinate of the planar frame. -/
def width (A : ConvexBody Plane) : ℝ :=
  volume.real (PlanarExtrusion.projection (A : Set Plane))

theorem pair_volume
    (T : Space 3 ≃L[ℝ] ProductThree)
    (f g : Plane →L[ℝ] Space 3)
    (hf : ∀ p, T (f p) = CrossPlaneVolume.firstPlane p)
    (hg : ∀ p, T (g p) = CrossPlaneVolume.secondPlane p)
    (A B : ConvexBody Plane) :
    volume.real (mapBody f A + mapBody g B : Set (Space 3)) =
      (LinearFrame.volumeFactor T : ℝ) *
        (area A * width B + width A * area B) := by
  have himage : T '' (mapBody f A + mapBody g B : Set (Space 3)) =
      CrossPlaneVolume.planeSum (A : Set Plane) (B : Set Plane) := by
    change T '' (f '' (A : Set Plane) + g '' (B : Set Plane)) = _
    rw [Set.image_add T, Set.image_image, Set.image_image]
    apply congrArg₂ (· + ·)
    · exact Set.image_congr (fun p _ => hf p)
    · exact Set.image_congr (fun p _ => hg p)
  have hv := LinearFrame.realVolume_eq_factor_mul_image T
    (mapBody f A + mapBody g B : Set (Space 3))
  rw [himage, CrossPlaneVolume.realVolume_planeSum
    A.isCompact B.isCompact A.convex B.convex] at hv
  exact hv

theorem pair_volume_smul
    (T : Space 3 ≃L[ℝ] ProductThree)
    (f g : Plane →L[ℝ] Space 3)
    (hf : ∀ p, T (f p) = CrossPlaneVolume.firstPlane p)
    (hg : ∀ p, T (g p) = CrossPlaneVolume.secondPlane p)
    (A B : ConvexBody Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (a • mapBody f A + b • mapBody g B : Set (Space 3)) =
      (LinearFrame.volumeFactor T : ℝ) *
        (area A * width B * a ^ 2 * b + width A * area B * a * b ^ 2) := by
  have h := pair_volume T f g hf hg (a • A) (b • B)
  rw [mapBody_smul, mapBody_smul] at h
  calc
    _ = (LinearFrame.volumeFactor T : ℝ) *
        (area (a • A) * width (b • B) + width (a • A) * area (b • B)) := h
    _ = _ := by
      simp only [area, width, ConvexBody.coe_smul, CrossPlaneVolume.projection_smul,
        CrossPlaneVolume.realVolume_smul_plane _ ha,
        CrossPlaneVolume.realVolume_smul_plane _ hb,
        CrossPlaneVolume.realVolume_smul_line _ ha,
        CrossPlaneVolume.realVolume_smul_line _ hb]
      ring

theorem pair_repeated_coefficients
    (T : Space 3 ≃L[ℝ] ProductThree)
    (f g : Plane →L[ℝ] Space 3)
    (hf : ∀ p, T (f p) = CrossPlaneVolume.firstPlane p)
    (hg : ∀ p, T (g p) = CrossPlaneVolume.secondPlane p)
    (A B : ConvexBody Plane) :
    3 * mixedVolume3 volume (mapBody f A) (mapBody f A) (mapBody g B) =
      (LinearFrame.volumeFactor T : ℝ) * area A * width B ∧
    3 * mixedVolume3 volume (mapBody g B) (mapBody g B) (mapBody f A) =
      (LinearFrame.volumeFactor T : ℝ) * width A * area B := by
  have hA := pair_volume_smul T f g hf hg A B
    (a := 1) (b := 0) (by norm_num) (by norm_num)
  have hB := pair_volume_smul T f g hf hg A B
    (a := 0) (b := 1) (by norm_num) (by norm_num)
  simp only [one_smul, Set.zero_smul_set (mapBody f A).nonempty,
    Set.zero_smul_set (mapBody g B).nonempty, add_zero, zero_add,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at hA hB
  have hdim : finrank ℝ (Space 3) = 3 := by simp [Space]
  have h1 := trivariate_volume_formula volume hdim
    (mapBody f A) (mapBody g B) (mapBody g B)
    (a := 1) (b := 1) (c := 0) (by norm_num) (by norm_num) (by norm_num)
  have h2 := trivariate_volume_formula volume hdim
    (mapBody f A) (mapBody g B) (mapBody g B)
    (a := 2) (b := 1) (c := 0) (by norm_num) (by norm_num) (by norm_num)
  have hp1 := pair_volume_smul T f g hf hg A B
    (a := 1) (b := 1) (by norm_num) (by norm_num)
  have hp2 := pair_volume_smul T f g hf hg A B
    (a := 2) (b := 1) (by norm_num) (by norm_num)
  simp only [one_smul, Set.zero_smul_set (mapBody g B).nonempty, add_zero] at h1 h2 hp1 hp2
  rw [hA, hB] at h1 h2
  constructor <;> nlinarith

section FiberMap

variable {E F U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Transform the first factor of the total body while preserving its base coordinates. -/
def mapTotal (f : E →L[ℝ] F) (C : ConvexBody (E × U)) : ConvexBody (F × U) :=
  mapBody (f.prodMap (ContinuousLinearMap.id ℝ U)) C

theorem projection_mapTotal (f : E →L[ℝ] F) (C : ConvexBody (E × U)) :
    ConvexFibers.projection (mapTotal f C) = ConvexFibers.projection C := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpy⟩
    exact ⟨p, hp, hpy⟩
  · rintro ⟨p, hp, hpy⟩
    exact ⟨(f p.1, p.2), ⟨p, hp, rfl⟩, hpy⟩

theorem fiberSet_mapTotal (f : E →L[ℝ] F) (C : ConvexBody (E × U)) (y : U) :
    ConvexFibers.fiberSet (mapTotal f C) y = f '' ConvexFibers.fiberSet C y := by
  ext x
  constructor
  · rintro ⟨⟨u, v⟩, huv, heq⟩
    have hv : v = y := congrArg Prod.snd heq
    subst v
    exact ⟨u, huv, congrArg Prod.fst heq⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u, y), hu, rfl⟩

theorem map_fiberBody (f : E →L[ℝ] F) (C : ConvexBody (E × U))
    {y : U} (hy : y ∈ ConvexFibers.projection C) :
    mapBody f (ConvexFibers.fiberBody C y) = ConvexFibers.fiberBody (mapTotal f C) y := by
  apply ConvexBody.ext
  have hy' : y ∈ ConvexFibers.projection (mapTotal f C) := by
    rwa [projection_mapTotal]
  rw [coe_mapBody, ConvexFibers.coe_fiberBody C hy,
    ConvexFibers.coe_fiberBody (mapTotal f C) hy', fiberSet_mapTotal]

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ U]
  [MeasureSpace F] [BorelSpace F] [MeasureSpace U] [BorelSpace U]
  [Measure.IsAddHaarMeasure (volume : Measure F)]
  [Measure.IsAddHaarMeasure (volume : Measure U)]

theorem integrable_image_fiberBody (f : E →L[ℝ] F) (C : ConvexBody (E × U)) :
    IntegrableOn (fun y => volume.real (f ''
      (ConvexFibers.fiberBody C y : Set E))) (ConvexFibers.projection C) := by
  apply (FiberVolume.integrable_fiber_realVolume (mapTotal f C)).integrableOn.congr_fun
    (hs := (ConvexFibers.projection_compact C).measurableSet)
  intro y hy
  dsimp only
  rw [ConvexFibers.coe_fiberBody C hy, fiberSet_mapTotal]

end FiberMap

theorem integral_pair_volume {k : ℕ}
    (T : Space 3 ≃L[ℝ] ProductThree)
    (f g : Plane →L[ℝ] Space 3)
    (hf : ∀ p, T (f p) = CrossPlaneVolume.firstPlane p)
    (hg : ∀ p, T (g p) = CrossPlaneVolume.secondPlane p)
    (F : ConvexBody (Plane × Space k)) (B : ConvexBody Plane)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ y in ConvexFibers.projection F,
      volume.real (mapBody f (ConvexFibers.fiberBody F y) + r • mapBody g B : Set (Space 3))) =
      (LinearFrame.volumeFactor T : ℝ) *
        ((∫ y in ConvexFibers.projection F, area (ConvexFibers.fiberBody F y)) * width B * r +
         (∫ y in ConvexFibers.projection F, width (ConvexFibers.fiberBody F y)) * area B *
           r ^ 2) := by
  have ha : IntegrableOn (fun y => area (ConvexFibers.fiberBody F y))
      (ConvexFibers.projection F) := by
    apply (FiberVolume.integrable_fiber_realVolume F).integrableOn.congr_fun
      (hs := (ConvexFibers.projection_compact F).measurableSet)
    intro y hy
    dsimp only
    rw [area, ConvexFibers.coe_fiberBody F hy]
  have hw : IntegrableOn (fun y => width (ConvexFibers.fiberBody F y))
      (ConvexFibers.projection F) :=
    integrable_image_fiberBody (ContinuousLinearMap.snd ℝ ℝ ℝ) F
  have hp (y : Space k) := pair_volume_smul T f g hf hg
    (ConvexFibers.fiberBody F y) B (a := 1) (b := r) (by norm_num) hr
  simp only [one_smul, one_pow, mul_one] at hp
  simp_rw [hp]
  rw [integral_const_mul, integral_add
    ((ha.mul_const (width B)).mul_const r)
    ((hw.mul_const (area B)).mul_const (r ^ 2))]
  simp only [integral_mul_const]

/-- The third finite difference is independent of the first body. This is an
identity of actual cubic volumes, derived from the verified multilinear expansion. -/
theorem third_difference (A B C : Body 3) :
    volume.real (A + (3 : ℝ) • B + (2 : ℝ) • C : Set (Space 3)) -
      2 * volume.real (A + (2 : ℝ) • B + (2 : ℝ) • C : Set (Space 3)) +
      volume.real (A + B + (2 : ℝ) • C : Set (Space 3)) -
      volume.real (A + (3 : ℝ) • B + C : Set (Space 3)) +
      2 * volume.real (A + (2 : ℝ) • B + C : Set (Space 3)) -
      volume.real (A + B + C : Set (Space 3)) = 6 * mixedVolume3 volume B B C := by
  have hd : finrank ℝ (Space 3) = 3 := by simp [Space]
  have h32 := trivariate_volume_formula volume hd A B C
    (a := 1) (b := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  have h22 := trivariate_volume_formula volume hd A B C
    (a := 1) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  have h12 := trivariate_volume_formula volume hd A B C
    (a := 1) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  have h31 := trivariate_volume_formula volume hd A B C
    (a := 1) (b := 3) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  have h21 := trivariate_volume_formula volume hd A B C
    (a := 1) (b := 2) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  have h11 := trivariate_volume_formula volume hd A B C
    (a := 1) (b := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  simp only [one_smul] at h32 h22 h12 h31 h21 h11
  rw [h32, h22, h12, h31, h21, h11]
  ring

/-- Six evaluation points of the mixed third finite difference. -/
def differenceGrid : Fin 6 → ℝ × ℝ := ![(3, 2), (2, 2), (1, 2), (3, 1), (2, 1), (1, 1)]
/-- Signed weights of the second difference in one variable and first difference in the other. -/
def differenceWeight : Fin 6 → ℝ := ![1, -2, 1, -1, 2, -1]

/-- Three-dimensional volume of a fibre plus the two scaled fixed bodies. -/
def fiberSumVolume {k : ℕ} (F : ConvexBody (Space 3 × Space k))
    (B C : Body 3) (b c : ℝ) (y : Space k) : ℝ :=
  volume.real (ConvexFibers.fiberBody F y + b • B + c • C : Set (Space 3))

theorem integrable_fiberSumVolume {k : ℕ} (F : ConvexBody (Space 3 × Space k))
    (B C : Body 3) (b c : ℝ) :
    IntegrableOn (fiberSumVolume F B C b c) (ConvexFibers.projection F) := by
  have h : IntegrableOn
      (fun y => volume.real (ConvexFibers.fiberSet
        (F + FiberVolume.embedBody (b • B + c • C)) y))
      (ConvexFibers.projection F) :=
    (FiberVolume.integrable_fiber_realVolume
      (F + FiberVolume.embedBody (b • B + c • C))).integrableOn
  apply h.congr_fun (hs := (ConvexFibers.projection_compact F).measurableSet)
  intro y hy
  have heq := FiberVolume.scaled_sum_fiber_volume F (b • B + c • C)
    (t := 1) (by norm_num) y
  rw [show (1 : ℝ) • F = F from one_smul ℝ F] at heq
  simpa only [one_smul, Set.indicator_of_mem hy, fiberSumVolume,
    ConvexBody.coe_add, ConvexBody.coe_smul, add_assoc] using heq

/-- Finite differences commute with the actual fiber integral. Every summand
is integrable because it is the fiber volume of an actual compact convex sum. -/
theorem integral_third_difference {k : ℕ}
    (F : ConvexBody (Space 3 × Space k)) (B C : Body 3) (J : ℝ) :
    (∑ i : Fin 6, differenceWeight i *
      (J * ∫ y in ConvexFibers.projection F,
        fiberSumVolume F B C (differenceGrid i).1 (differenceGrid i).2 y)) =
      J * volume.real (ConvexFibers.projection F) * (6 * mixedVolume3 volume B B C) := by
  have hpoint (y : Space k) :
      (∑ i : Fin 6, differenceWeight i *
        fiberSumVolume F B C (differenceGrid i).1 (differenceGrid i).2 y) =
          6 * mixedVolume3 volume B B C := by
    have h := third_difference (ConvexFibers.fiberBody F y) B C
    simp only [Fin.sum_univ_succ, differenceWeight, differenceGrid,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
      add_zero, one_mul, neg_mul, fiberSumVolume, one_smul] at ⊢
    linarith
  have hint : (∫ y in ConvexFibers.projection F,
      ∑ i : Fin 6, differenceWeight i *
        fiberSumVolume F B C (differenceGrid i).1 (differenceGrid i).2 y) =
        volume.real (ConvexFibers.projection F) * (6 * mixedVolume3 volume B B C) := by
    simp_rw [hpoint]
    rw [setIntegral_const, smul_eq_mul]
  have hsum : (∫ y in ConvexFibers.projection F,
      ∑ i : Fin 6, differenceWeight i *
        fiberSumVolume F B C (differenceGrid i).1 (differenceGrid i).2 y) =
      ∑ i : Fin 6, differenceWeight i *
        ∫ y in ConvexFibers.projection F,
          fiberSumVolume F B C (differenceGrid i).1 (differenceGrid i).2 y := by
    rw [integral_finsetSum _ (fun i _ =>
      (integrable_fiberSumVolume F B C (differenceGrid i).1 (differenceGrid i).2).const_mul _)]
    simp only [integral_const_mul]
  calc
    _ = J * (∑ i : Fin 6, differenceWeight i *
        ∫ y in ConvexFibers.projection F,
          fiberSumVolume F B C (differenceGrid i).1 (differenceGrid i).2 y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← hsum, hint]; ring

end VolumePolynomials.CommonLineVolume

end
end CommonLineVolume

@[expose] public section CommonLineTransversality

noncomputable section

/-! # The common-line obstruction, including averaged fibers in dimension zero

All six repeated coefficients are derived from the actual volume identity.
The two quantities contributed by the first body are its integrated planar
fiber area and its integrated transverse width. Each pair's positive Haar
factor occurs on both sides of the cyclic product, so the prescribed slice
with `0 < s < 1` cannot have a common line in its three planes.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.CommonLineCoordinates

open CommonLineVolume

/-- Cyclic successor map on the three plane indices. -/
def nextPlane : Fin 3 → Fin 3 := ![1, 2, 0]

theorem nextPlane_ne (i : Fin 3) : i ≠ nextPlane i := by
  fin_cases i <;> decide

/-- Projection to the common coordinate and the first transverse coordinate. -/
def firstTwo : ProductThree →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))

/-- Extract the coordinates on plane i in the frame it shares with the next plane. -/
def Data.coordinate {P : Fin 3 → Submodule ℝ (Space 3)}
    (L : Data P) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hp : ∀ i j, i ≠ j → P i ⊔ P j = ⊤) (i : Fin 3) : Space 3 →L[ℝ] Plane :=
  firstTwo.comp (L.pairFrame (by simp [Space]) hP hp i (nextPlane i)
    (nextPlane_ne i)).toContinuousLinearMap

theorem Data.coordinate_planeMap {P : Fin 3 → Submodule ℝ (Space 3)}
    (L : Data P) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hp : ∀ i j, i ≠ j → P i ⊔ P j = ⊤) (i : Fin 3) (p : Plane) :
    L.coordinate hP hp i (L.planeMap i p) = p := by
  change firstTwo (L.pairFrame (by simp [Space]) hP hp i (nextPlane i)
    (nextPlane_ne i) (L.planeMap i p)) = p
  rw [L.pairFrame_left]
  rfl

theorem Data.planeMap_coordinate {P : Fin 3 → Submodule ℝ (Space 3)}
    (L : Data P) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hp : ∀ i j, i ≠ j → P i ⊔ P j = ⊤) (i : Fin 3)
    {x : Space 3} (hx : x ∈ P i) :
    L.planeMap i (L.coordinate hP hp i x) = x := by
  change x ∈ (P i : Set (Space 3)) at hx
  rw [← L.range_planeMap i] at hx
  obtain ⟨p, rfl⟩ := hx
  rw [L.coordinate_planeMap]

theorem Data.body_reconstruction {P : Fin 3 → Submodule ℝ (Space 3)}
    (L : Data P) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hp : ∀ i j, i ≠ j → P i ⊔ P j = ⊤) (i : Fin 3)
    (K : Body 3) (hK : (K : Set (Space 3)) ⊆ P i) :
    mapBody (L.planeMap i) (mapBody (L.coordinate hP hp i) K) = K := by
  apply ConvexBody.ext
  change L.planeMap i '' (L.coordinate hP hp i '' (K : Set (Space 3))) = _
  rw [Set.image_image]
  calc
    _ = id '' (K : Set (Space 3)) :=
      Set.image_congr (fun x hx => L.planeMap_coordinate hP hp i (hK hx))
    _ = _ := Set.image_id' _

end VolumePolynomials.CommonLineCoordinates

namespace VolumePolynomials.HigherLift

open CommonLineVolume ConvexFibers FiberVolume

theorem FiberFrameData.integral_volume {k : ℕ} {α s z : ℝ}
    (D : FiberFrameData k α s z) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    D.J * (∫ y in projection D.F, fiberSumVolume D.F D.B D.C b c y) =
      CubicSlice.value (correction k * α) s z ![1, b, c] := by
  have h := D.volume_identity ![1, b, c] (by
    intro i
    fin_cases i
    · norm_num
    · exact hb
    · exact hc)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, evaluate_coefficients,
    one_pow, one_mul, one_smul] at h
  have hf := realVolume_scaled_sum_of_pos D.F (b • D.B + c • D.C)
    (t := 1) (by norm_num)
  simp only [one_smul, one_pow, one_mul] at hf
  rw [hf] at h
  simpa only [fiberSumVolume, ConvexBody.coe_add, ConvexBody.coe_smul,
    add_assoc] using h

theorem FiberFrameData.pure_pair_coefficients {k : ℕ} {α s z : ℝ}
    (D : FiberFrameData k α s z) :
    D.J * volume.real (projection D.F) * (3 * mixedVolume3 volume D.B D.B D.C) = 3 ∧
    D.J * volume.real (projection D.F) * (3 * mixedVolume3 volume D.C D.C D.B) = 3 := by
  have hnonneg (i : Fin 6) : 0 ≤ (differenceGrid i).1 ∧ 0 ≤ (differenceGrid i).2 := by
    fin_cases i <;> norm_num [differenceGrid]
  have hnum : (∑ i : Fin 6, differenceWeight i *
      CubicSlice.value (correction k * α) s z
        ![1, (differenceGrid i).1, (differenceGrid i).2]) = 6 := by
    simp only [Fin.sum_univ_succ, differenceWeight, differenceGrid,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_zero, CubicSlice.value]
    ring
  have hnum' : (∑ i : Fin 6, differenceWeight i *
      CubicSlice.value (correction k * α) s z
        ![1, (differenceGrid i).2, (differenceGrid i).1]) = 6 := by
    simp only [Fin.sum_univ_succ, differenceWeight, differenceGrid,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_zero, CubicSlice.value]
    ring
  have hBC := integral_third_difference D.F D.B D.C D.J
  have hCB := integral_third_difference D.F D.C D.B D.J
  have hval (i : Fin 6) := D.integral_volume (hnonneg i).1 (hnonneg i).2
  simp_rw [hval] at hBC
  rw [hnum] at hBC
  have hval' (i : Fin 6) :
      D.J * (∫ y in projection D.F,
        fiberSumVolume D.F D.C D.B (differenceGrid i).1 (differenceGrid i).2 y) =
      CubicSlice.value (correction k * α) s z
        ![1, (differenceGrid i).2, (differenceGrid i).1] := by
    have h := D.integral_volume (hnonneg i).2 (hnonneg i).1
    convert h using 1
    congr 1
    apply setIntegral_congr_fun (projection_compact D.F).measurableSet
    intro y _
    unfold fiberSumVolume
    congr 1
    ac_rfl
  simp_rw [hval'] at hCB
  rw [hnum'] at hCB
  constructor <;> nlinarith

theorem FiberFrameData.transverse {k : ℕ} {α s z : ℝ}
    (D : FiberFrameData k α s z) (hα : 0 < α) (_hs : 0 < s) (hs1 : s < 1) :
    D.P 0 ⊓ D.P 1 ⊓ D.P 2 = ⊥ := by
  by_contra hcommon
  obtain ⟨L⟩ := CommonLineCoordinates.exists_data D.P D.planes hcommon
  let f (i : Fin 3) := L.planeMap i
  let c (i : Fin 3) := L.coordinate D.planes D.pair_spans i
  let A := mapTotal (c 0) D.F
  let B := mapBody (c 1) D.B
  let C := mapBody (c 2) D.C
  let T01 := L.pairFrame (by simp [Space]) D.planes D.pair_spans 0 1 (by decide)
  let T02 := L.pairFrame (by simp [Space]) D.planes D.pair_spans 0 2 (by decide)
  let T12 := L.pairFrame (by simp [Space]) D.planes D.pair_spans 1 2 (by decide)
  let j01 : ℝ := LinearFrame.volumeFactor T01
  let j02 : ℝ := LinearFrame.volumeFactor T02
  let j12 : ℝ := LinearFrame.volumeFactor T12
  let a : ℝ := ∫ y in projection A, area (fiberBody A y)
  let w : ℝ := ∫ y in projection A, width (fiberBody A y)
  let M : ℝ := volume.real (projection A)
  let β : ℝ := correction k * α
  have hβ : 0 < β := by
    apply mul_pos _ hα
    unfold correction
    positivity
  have hproj : projection A = projection D.F := projection_mapTotal (c 0) D.F
  have hA (y : Space k) (hy : y ∈ projection D.F) :
      mapBody (f 0) (fiberBody A y) = fiberBody D.F y := by
    rw [show fiberBody A y = mapBody (c 0) (fiberBody D.F y) from
      (map_fiberBody (c 0) D.F hy).symm]
    apply L.body_reconstruction D.planes D.pair_spans 0
    rw [coe_fiberBody D.F hy]
    exact D.fibers_in_plane y
  have hB : mapBody (f 1) B = D.B :=
    L.body_reconstruction D.planes D.pair_spans 1 D.B D.B_in_plane
  have hC : mapBody (f 2) C = D.C :=
    L.body_reconstruction D.planes D.pair_spans 2 D.C D.C_in_plane
  have h01l (p : Plane) : T01 (f 0 p) = CrossPlaneVolume.firstPlane p :=
    L.pairFrame_left (by simp [Space]) D.planes D.pair_spans 0 1 (by decide) p
  have h01r (p : Plane) : T01 (f 1 p) = CrossPlaneVolume.secondPlane p :=
    L.pairFrame_right (by simp [Space]) D.planes D.pair_spans 0 1 (by decide) p
  have h02l (p : Plane) : T02 (f 0 p) = CrossPlaneVolume.firstPlane p :=
    L.pairFrame_left (by simp [Space]) D.planes D.pair_spans 0 2 (by decide) p
  have h02r (p : Plane) : T02 (f 2 p) = CrossPlaneVolume.secondPlane p :=
    L.pairFrame_right (by simp [Space]) D.planes D.pair_spans 0 2 (by decide) p
  have h12l (p : Plane) : T12 (f 1 p) = CrossPlaneVolume.firstPlane p :=
    L.pairFrame_left (by simp [Space]) D.planes D.pair_spans 1 2 (by decide) p
  have h12r (p : Plane) : T12 (f 2 p) = CrossPlaneVolume.secondPlane p :=
    L.pairFrame_right (by simp [Space]) D.planes D.pair_spans 1 2 (by decide) p
  have hAB (r : ℝ) (hr : 0 ≤ r) :
      D.J * j01 * (a * width B * r + w * area B * r ^ 2) = 3 * β * r + 3 * r ^ 2 := by
    have hv := D.integral_volume hr (show (0 : ℝ) ≤ 0 by rfl)
    have heq : (∫ y in projection D.F, fiberSumVolume D.F D.B D.C r 0 y) =
        ∫ y in projection A,
          volume.real (mapBody (f 0) (fiberBody A y) + r • mapBody (f 1) B : Set (Space 3)) := by
      rw [hproj]
      apply setIntegral_congr_fun (projection_compact D.F).measurableSet
      intro y hy
      dsimp only
      rw [hA y hy, hB]
      change volume.real ((fiberBody D.F y + r • D.B + (0 : ℝ) • D.C : Body 3) :
        Set (Space 3)) =
        volume.real ((fiberBody D.F y + r • D.B : Body 3) : Set (Space 3))
      rw [body_zero_smul, add_zero]
    rw [heq, integral_pair_volume T01 (f 0) (f 1) h01l h01r A B hr] at hv
    change D.J * (j01 * (a * width B * r + w * area B * r ^ 2)) =
      CubicSlice.value β s z ![1, r, 0] at hv
    simpa [CubicSlice.value, mul_assoc] using hv
  have hAC (r : ℝ) (hr : 0 ≤ r) :
      D.J * j02 * (a * width C * r + w * area C * r ^ 2) = 3 * β * r + 3 * s * r ^ 2 := by
    have hv := D.integral_volume (show (0 : ℝ) ≤ 0 by rfl) hr
    have heq : (∫ y in projection D.F, fiberSumVolume D.F D.B D.C 0 r y) =
        ∫ y in projection A,
          volume.real (mapBody (f 0) (fiberBody A y) + r • mapBody (f 2) C : Set (Space 3)) := by
      rw [hproj]
      apply setIntegral_congr_fun (projection_compact D.F).measurableSet
      intro y hy
      dsimp only
      rw [hA y hy, hC]
      change volume.real ((fiberBody D.F y + (0 : ℝ) • D.B + r • D.C : Body 3) :
        Set (Space 3)) =
        volume.real ((fiberBody D.F y + r • D.C : Body 3) : Set (Space 3))
      rw [body_zero_smul, add_zero]
    rw [heq, integral_pair_volume T02 (f 0) (f 2) h02l h02r A C hr] at hv
    change D.J * (j02 * (a * width C * r + w * area C * r ^ 2)) =
      CubicSlice.value β s z ![1, 0, r] at hv
    simpa [CubicSlice.value, mul_assoc] using hv
  have hab1 := hAB 1 (by norm_num)
  have hab2 := hAB 2 (by norm_num)
  have hac1 := hAC 1 (by norm_num)
  have hac2 := hAC 2 (by norm_num)
  have hAAB : D.J * j01 * a * width B = 3 * β := by nlinarith
  have hABB : D.J * j01 * w * area B = 3 := by nlinarith
  have hAAC : D.J * j02 * a * width C = 3 * β := by nlinarith
  have hACC : D.J * j02 * w * area C = 3 * s := by nlinarith
  have hp := pair_repeated_coefficients T12 (f 1) (f 2) h12l h12r B C
  have hm := D.pure_pair_coefficients
  rw [← hB, ← hC] at hm
  have hBBC : D.J * M * j12 * area B * width C = 3 := by
    have h := hm.1
    rw [hp.1] at h
    simpa only [M, hproj, j12, mul_assoc] using h
  have hBCC : D.J * M * j12 * width B * area C = 3 := by
    have h := hm.2
    rw [hp.2] at h
    simpa only [M, hproj, j12, mul_assoc] using h
  have hcyclic :
      (D.J * j01 * a * width B) * (D.J * M * j12 * area B * width C) *
        (D.J * j02 * w * area C) =
      (D.J * j02 * a * width C) * (D.J * j01 * w * area B) *
        (D.J * M * j12 * width B * area C) := by ring
  rw [hAAB, hBBC, hACC, hAAC, hABB, hBCC] at hcyclic
  have hprod : (27 * β) * (s - 1) = 0 := by nlinarith [hcyclic]
  have hsEq : s - 1 = 0 := (mul_eq_zero.mp hprod).resolve_left (by positivity)
  linarith

end VolumePolynomials.HigherLift

end
end CommonLineTransversality

end Papers.HeineShephard
