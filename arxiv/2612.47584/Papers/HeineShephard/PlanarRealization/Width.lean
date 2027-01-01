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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.HeineShephard.PlanarRealization.Probe
public import Papers.HeineShephard.VolumePolynomial.FiniteRepresentedPolygons

namespace Papers.HeineShephard

/-! # Common oriented directions for polygonal realizations

An oriented direction d is tested by the supporting covector
(x₀,x₁) ↦ d₁x₀ − d₀x₁. Non-singleton exposed faces include both
orientations of a segment. A point contributes no edge.
-/

@[expose] public section Directions
noncomputable section
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PolytopeGeometry
open scoped Pointwise
namespace Planar

variable {n k s t : ℕ} {B : Mat n}

/-- Linear functional given by the clockwise normal to d evaluated at x. -/
def faceValue (d x : Space 2) : ℝ := d 1 * x 0 - d 0 * x 1

/-- There is a common list of at most k oriented boundary directions. -/
def HasCommonDirections (K : Fin n → Body 2) (k : ℕ) : Prop :=
  ∃ E : Finset (Space 2), E.card ≤ k ∧
    ∀ i (d : Space 2), d ≠ 0 →
      (∃ p ∈ K i, ∃ q ∈ K i, p ≠ q ∧ ∀ x ∈ K i,
        faceValue d x ≤ faceValue d p ∧ faceValue d x ≤ faceValue d q) →
      ∃ f ∈ E, ∃ a : ℝ, 0 < a ∧ f = a • d

/-- Realization of the quadratic by finite hulls with a common bound on the edge directions. -/
def PolygonWitness (B : Mat n) (k : ℕ) : Prop :=
  ∃ K : Fin n → Body 2, (∀ t, (∀ i, 0 ≤ t i) → quad B t = volumeFunction K t) ∧
    (∀ i, IsFiniteHull (K i : Set (Space 2))) ∧ HasCommonDirections K k

/-- Finite representations give finite hulls. Thicken once by a polytope to
apply the full-dimensional summand theorem also for points and segments. -/
theorem finiteHull_of_representation {ι : Type*} [Fintype ι] {P : PlanarBody}
    {e : ι → Point} (h : Represents P e) : IsFiniteHull (P : Set Point) := by
  obtain ⟨v, hv⟩ := h.triangleSum_eq_translate
  have hp := finiteHull_translateBody (triangleSum e) (-v) (triangleSum_finiteHull e)
  rw [hv, translateBody_translate, neg_add_cancel, translateBody_zero] at hp
  obtain ⟨Q, hQ, hQint⟩ := exists_finiteHull_with_zero_interior (E := Point)
  apply finiteHull_of_fullDimensional_sum P (boundingRectangle P + Q)
  · rw [← add_assoc]
    exact hp.add hQ
  · rw [← add_assoc]
    obtain ⟨p, hmem⟩ := (P + boundingRectangle P).nonempty
    have hsub : p +ᵥ (Q : Set Point) ⊆ (↑(P + boundingRectangle P + Q) : Set Point) := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨p, hmem, q, hq, rfl⟩
    refine ⟨p, interior_mono hsub ?_⟩
    rw [interior_vadd]
    exact ⟨0, hQint, add_zero _⟩

theorem mem_fromPlane {P : PlanarBody} {x : Space 2} :
    x ∈ fromPlane P ↔ coord x ∈ P := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨coord x, h, coord.symm_apply_apply x⟩

/-- Combined list of lower and upper directions in their respective orientations. -/
def directions {m : Vec n} (L : Track m s) (U : Track m t) : Slots s t → Point :=
  Sum.elim (fun u => (1, L.r u)) (fun u => (-1, U.r u))

theorem edge_smul_direction {m : Vec n} (L : Track m s) (U : Track m t)
    (i : Fin n) (j : Slots s t) :
    ∃ b : ℝ, 0 ≤ b ∧ edgeFamily L U i j = b • directions L U j := by
  cases j with
  | inl u =>
    refine ⟨L.a u i, L.nonneg u i, ?_⟩
    ext <;> simp [edgeFamily, Track.edge, step, directions]
  | inr u =>
    refine ⟨U.a u i, U.nonneg u i, ?_⟩
    ext <;> simp [edgeFamily, Track.edge, step, directions]

theorem common_of_tracks {m : Vec n} (L : Track m s) (U : Track m t)
    {K : Tuple n} (h : ∀ i, Represents (K i) (edgeFamily L U i)) (hk : s + t + 2 ≤ k) :
    HasCommonDirections (fromPlane ∘ K) k := by
  classical
  let E (j : Slots s t) := coord.symm (directions L U j)
  refine ⟨univ.image E, card_image_le.trans ?_, ?_⟩
  · simp only [card_univ, Slots, Fintype.card_sum, Fintype.card_fin]
    omega
  intro i d hd
  rintro ⟨p, hp, q, hq, hne, hface⟩
  have hface' : ∀ x ∈ K i, normal (coord d) x ≤ normal (coord d) (coord p) ∧
      normal (coord d) x ≤ normal (coord d) (coord q) := by
    intro x hx
    have hm : coord.symm x ∈ fromPlane (K i) := ⟨x, hx, rfl⟩
    have ha := hface (coord.symm x) hm
    change normal (coord d) (coord (coord.symm x)) ≤ normal (coord d) (coord p) ∧
      normal (coord d) (coord (coord.symm x)) ≤ normal (coord d) (coord q) at ha
    rwa [coord.apply_symm_apply] at ha
  have hdz : coord d ≠ 0 := fun he => hd (coord.injective (he.trans (map_zero _).symm))
  obtain ⟨u, a, ha, he⟩ := represented_direction (h i) hdz
    (mem_fromPlane.mp hp) (mem_fromPlane.mp hq) (coord.injective.ne hne) hface'
  obtain ⟨b, hb, hs⟩ := edge_smul_direction L U i u
  rw [hs] at he
  have hb' : 0 < b := hb.lt_of_ne (by
    intro hz
    rw [← hz, zero_smul] at he
    exact (smul_ne_zero ha.ne' hdz) he.symm)
  refine ⟨E u, mem_image_of_mem E (mem_univ u), a / b, div_pos ha hb', ?_⟩
  apply coord.injective
  rw [map_smul, show coord (E u) = directions L U u from coord.apply_symm_apply _]
  calc
    _ = b⁻¹ • (b • directions L U u) := (inv_smul_smul₀ hb'.ne' _).symm
    _ = _ := by rw [he, smul_smul, div_eq_mul_inv, mul_comm]

theorem Boundary.polygonWitness (P : Boundary B s t) (hk : s + t + 2 ≤ k) :
    PolygonWitness B k := by
  obtain ⟨K, hr, hK⟩ := P.realize
  exact ⟨fromPlane ∘ K, realize_fromPlane hK,
    fun i => (finiteHull_of_representation (hr i)).linear_image coord.symm.toLinearMap,
    common_of_tracks P.lo P.hi hr hk⟩

/-- The sharpened common-direction bound in Theorem 3.1. -/
theorem OrderedGram.polygon_rank (h : OrderedGram B) (hne : B ≠ 0) :
    PolygonWitness B (R B.rank) := by
  obtain ⟨_, _, _, ⟨P⟩⟩ := h.boundary
  obtain ⟨_, _, hk, ⟨Q⟩⟩ := P.compress hne
  exact Q.polygonWitness hk

/-- Includes the zero matrix. -/
theorem OrderedGram.polygon (h : OrderedGram B) (hn : 0 < n) : PolygonWitness B (R n) := by
  obtain ⟨_, _, hs, ⟨P⟩⟩ := h.boundary
  exact P.polygonWitness (by rw [← N_add_two hn]; omega)

theorem four_body_bound {B : Mat 4} (hb : B.IsSymm) (h : IsMixedArea B) :
    PolygonWitness B 15 :=
  ((ordered_gram_criterion (by decide) hb).mp h).polygon (by decide)

end Planar

end
end Directions

/-! # The signature of a mixed-area matrix -/

@[expose] public section Signature
noncomputable section
open Matrix Finset
namespace Planar

variable {n : ℕ} {B : Mat n}

/-- Literal signature condition, counting eigenvalues with multiplicities. -/
def AtMostOnePositive (B : Mat n) : Prop :=
  ∃ h : B.IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card ≤ 1

/-- An equivalent formulation convenient for restriction and limits. -/
def IndexOne (B : Mat n) : Prop :=
  ∃ f : Vec n →ₗ[ℝ] ℝ, ∀ x, f x = 0 → B.toBilin'Aux x x ≤ 0

/-- Entrywise nonnegativity. -/
def Nonnegative (B : Mat n) : Prop := ∀ i j, 0 ≤ B i j

/-- Standard basis vector at coordinate i. -/
def unitVec (i : Fin n) : Vec n := Pi.single i 1

theorem pairing_unitVec (i j : Fin n) :
    B.toBilin'Aux (unitVec i) (unitVec j) = B i j :=
  Matrix.toBilin'Aux_single _ _ _

theorem pairing_dot (B : Mat n) (x y : Vec n) :
    B.toBilin'Aux x y = x ⬝ᵥ B *ᵥ y := Matrix.toBilin'_apply' B x y

theorem pairing_sum (B : Mat n) (x y : Vec n) :
    B.toBilin'Aux x y = ∑ i, ∑ j, x i * B i j * y j := Matrix.toBilin'_apply B x y

theorem symm_entry (hB : B.IsSymm) (i j : Fin n) : B i j = B j i :=
  congrFun (congrFun hB j) i

theorem pairing_symm (hB : B.IsSymm) (x y : Vec n) :
    B.toBilin'Aux x y = B.toBilin'Aux y x := by
  rw [pairing_dot, pairing_dot, dotProduct_mulVec x, ← mulVec_transpose, hB,
    dotProduct_comm]

theorem pairing_congr {m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x y : Vec m) :
    (Aᵀ * B * A).toBilin'Aux x y = B.toBilin'Aux (A *ᵥ x) (A *ᵥ y) := by
  rw [pairing_dot, pairing_dot, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x,
    vecMul_transpose]

theorem IndexOne.congr (h : IndexOne B) {m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    IndexOne (Aᵀ * B * A) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.comp A.mulVecLin, fun x hx => ?_⟩
  rw [pairing_congr]
  exact hf _ hx

theorem IndexOne.of_le {C : Mat n} (h : IndexOne B)
    (hc : ∀ x, C.toBilin'Aux x x ≤ B.toBilin'Aux x x) : IndexOne C := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x hx => (hc x).trans (hf x hx)⟩

theorem IndexOne.orth (h : IndexOne B) (hB : B.IsSymm) {x y : Vec n}
    (hx : 0 < B.toBilin'Aux x x) (hxy : B.toBilin'Aux x y = 0) :
    B.toBilin'Aux y y ≤ 0 := by
  obtain ⟨f, hf⟩ := h
  have hp : 0 < f x ^ 2 := sq_pos_of_ne_zero fun he => (hx.not_ge (hf x he))
  have hq := hf (f x • y - f y • x) (by simp [mul_comm])
  have hyx : B.toBilin'Aux y x = 0 := (pairing_symm hB _ _).trans hxy
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hxy, hyx] at hq
  apply nonpos_of_mul_nonpos_right _ hp
  nlinarith only [hq, mul_nonneg (sq_nonneg (f y)) hx.le]

theorem IndexOne.cauchy (h : IndexOne B) (hB : B.IsSymm) {x : Vec n}
    (hx : 0 < B.toBilin'Aux x x) (y : Vec n) :
    B.toBilin'Aux x x * B.toBilin'Aux y y ≤ B.toBilin'Aux x y ^ 2 := by
  have hq := h.orth hB (y := (B.toBilin'Aux x x) • y - (B.toBilin'Aux x y) • x) hx
    (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm hB y x] at hq
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [hq]

theorem IndexOne.minor (h : IndexOne B) (hB : B.IsSymm) (hn : Nonnegative B)
    (i j : Fin n) : B i i * B j j ≤ B i j ^ 2 := by
  rcases (hn i i).eq_or_lt with hv | hv
  · rw [← hv, zero_mul]
    exact sq_nonneg _
  · have hi : 0 < B.toBilin'Aux (unitVec i) (unitVec i) := by rwa [pairing_unitVec]
    simpa only [pairing_unitVec] using h.cauchy hB hi (unitVec j)

theorem IndexOne.diagonal (d : Vec n) :
    IndexOne (Matrix.diagonal d) ↔ (univ.filter fun i => 0 < d i).card ≤ 1 := by
  constructor
  · intro h
    apply card_le_one.mpr
    intro i hi j hj
    have hd : (Matrix.diagonal d).IsSymm := by simp [Matrix.IsSymm]
    have hp : 0 < (Matrix.diagonal d).toBilin'Aux (unitVec i) (unitVec i) := by
      simpa only [pairing_unitVec, diagonal_apply_eq] using (mem_filter.mp hi).2
    by_contra he
    have hz : (Matrix.diagonal d).toBilin'Aux (unitVec i) (unitVec j) = 0 := by
      rw [pairing_unitVec, diagonal_apply_ne _ he]
    have hh := h.orth hd hp hz
    rw [pairing_unitVec, diagonal_apply_eq] at hh
    exact (mem_filter.mp hj).2.not_ge hh
  · intro h
    have hg (x : Vec n) (hx : ∀ i, 0 < d i → x i = 0) :
        (Matrix.diagonal d).toBilin'Aux x x ≤ 0 := by
      rw [pairing_dot, dotProduct]
      apply sum_nonpos
      intro i _
      rw [mulVec_diagonal, mul_left_comm, ← sq]
      rcases le_or_gt (d i) 0 with hi | hi
      · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
      · simp [hx i hi]
    by_cases he : ∃ i, 0 < d i
    · obtain ⟨i, hi⟩ := he
      refine ⟨LinearMap.proj i, fun x hx => hg x fun j hj => ?_⟩
      rw [card_le_one.mp h j (mem_filter.mpr ⟨mem_univ _, hj⟩)
        i (mem_filter.mpr ⟨mem_univ _, hi⟩)]
      exact hx
    · exact ⟨0, fun x _ => hg x fun i hi => False.elim (he ⟨i, hi⟩)⟩

theorem IndexOne.iff_eigenvalues (hB : B.IsHermitian) :
    IndexOne B ↔ (univ.filter fun i => 0 < hB.eigenvalues i).card ≤ 1 := by
  let U : Mat n := hB.eigenvectorUnitary
  have he : Uᵀ * B * U = Matrix.diagonal hB.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hB.conjStarAlgAut_star_eigenvectorUnitary
  have hf : U * Matrix.diagonal hB.eigenvalues * Uᵀ = B := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hB.spectral_theorem.symm
  rw [← IndexOne.diagonal, ← he]
  refine ⟨fun h => h.congr _, fun h => ?_⟩
  have hc := h.congr Uᵀ
  rwa [transpose_transpose, he, hf] at hc

theorem indexOne_iff (hB : B.IsSymm) : IndexOne B ↔ AtMostOnePositive B := by
  constructor
  · intro h
    have hh := Matrix.isHermitian_iff_isSymm.mpr hB
    exact ⟨hh, (IndexOne.iff_eigenvalues hh).mp h⟩
  · rintro ⟨hh, h⟩
    exact (IndexOne.iff_eigenvalues hh).mpr h

end Planar

end
end Signature

/-! # Signature test on the positive orthant

A symmetric, entrywise nonnegative nonzero matrix is nonpositive on
the kernel of its row sum functional exactly when the centered matrix
in §3.3, p. 11, is positive semidefinite.
-/

@[expose] public section SignatureTest
noncomputable section
open Matrix Finset
namespace Planar

variable {n : ℕ} {B : Mat n}

/-- Linear form given by dot product with v. -/
def coeffForm (v : Vec n) : Form n where
  toFun x := v ⬝ᵥ x
  map_add' := dotProduct_add _
  map_smul' := fun _ _ => dotProduct_smul _ _ _

theorem coeffForm_dualVec (B : Mat n) (x y : Vec n) :
    coeffForm y (dualVec B (coeffForm x)) = B.toBilin'Aux x y := by
  rw [pairing_dot, dotProduct_mulVec, dotProduct_comm]
  rfl

theorem OrderedGram.nonnegative (h : OrderedGram B) : Nonnegative B := by
  obtain ⟨_, _, ⟨D⟩⟩ := h.states
  exact D.entry_nonneg

theorem OrderedGram.indexOne (h : OrderedGram B) : IndexOne B := by
  obtain ⟨_, _, ⟨D⟩⟩ := h.states
  refine ⟨coeffForm D.m, fun x hx => ?_⟩
  have hx' : coeffForm x D.m = 0 := (dotProduct_comm x D.m).trans hx
  rw [← coeffForm_dualVec, D.pairing, hx', mul_zero, zero_sub]
  apply neg_nonpos.mpr
  apply sum_nonneg
  intro u _
  rw [mul_assoc, ← sq]
  exact mul_nonneg (D.pos u).le (sq_nonneg _)

theorem IsMixedArea.one_positive (h : IsMixedArea B) (hB : B.IsSymm) (hn : 0 < n) :
    AtMostOnePositive B :=
  (indexOne_iff hB).mp (((ordered_gram_criterion hn hB).mp h).indexOne)

theorem Nonnegative.total_pos (h : Nonnegative B) (hne : B ≠ 0) :
    0 < B.toBilin'Aux 1 1 := by
  have hp : ∃ i j, 0 < B i j := by
    by_contra! he
    exact hne (Matrix.ext fun i j => le_antisymm (he i j) (h i j))
  obtain ⟨i, j, hij⟩ := hp
  simp only [pairing_sum, Pi.one_apply, one_mul, mul_one]
  exact sum_pos' (fun a _ => sum_nonneg fun b _ => h a b)
    ⟨i, mem_univ _, sum_pos' (fun b _ => h i b) ⟨j, mem_univ _, hij⟩⟩

/-- Outer product of the row sums minus the total entry sum times the matrix. -/
def centered (B : Mat n) : Mat n :=
  vecMulVec (B *ᵥ 1) (B *ᵥ 1) - ((1 : Vec n) ⬝ᵥ B *ᵥ 1) • B

theorem centered_pairing (hB : B.IsSymm) (x y : Vec n) :
    (centered B).toBilin'Aux x y =
      B.toBilin'Aux 1 x * B.toBilin'Aux 1 y - B.toBilin'Aux 1 1 * B.toBilin'Aux x y := by
  rw [pairing_symm hB 1 x, pairing_symm hB 1 y]
  simp only [pairing_dot, centered, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    vecMulVec_mulVec, smul_eq_mul]
  change (x ⬝ᵥ B *ᵥ 1) * (B *ᵥ 1 ⬝ᵥ y) - _ = _
  rw [dotProduct_comm (B *ᵥ 1) y]

theorem centered_symm (hB : B.IsSymm) : (centered B).IsSymm := by
  ext i j
  simp only [transpose_apply, centered, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul,
    symm_entry hB j i, mul_comm]

theorem signature_test (hB : B.IsSymm) (hn : Nonnegative B) (hne : B ≠ 0) :
    AtMostOnePositive B ↔ (centered B).PosSemidef := by
  rw [← indexOne_iff hB]
  have ht := hn.total_pos hne
  constructor
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (centered_symm hB))
    intro x
    rw [star_trivial, ← pairing_dot, centered_pairing hB, ← sq]
    exact sub_nonneg.mpr (h.cauchy hB ht x)
  · intro h
    refine ⟨B.toBilin'Aux 1, fun x hx => ?_⟩
    have hp := h.dotProduct_mulVec_nonneg x
    rw [star_trivial, ← pairing_dot, centered_pairing hB, hx, zero_mul, zero_sub] at hp
    exact nonpos_of_mul_nonpos_right (neg_nonneg.mp hp) ht

end Planar

end
end SignatureTest

/-! # The future cone of an index-one form

These lemmas work without nonsingularity. A null vector orthogonal to a
timelike vector is in the radical. This handles zero rows during reduction.
-/

@[expose] public section Future
noncomputable section
open Matrix Finset
namespace Planar

variable {n : ℕ} {B : Mat n} {e x y : Vec n}

/-- Nonnegative quadratic cone component selected by pairing nonnegatively with e. -/
def Future (B : Mat n) (e x : Vec n) : Prop :=
  0 ≤ B.toBilin'Aux x x ∧ 0 ≤ B.toBilin'Aux e x

theorem IndexOne.radical (h : IndexOne B) (hb : B.IsSymm)
    (he : 0 < B.toBilin'Aux e e) (hx : 0 ≤ B.toBilin'Aux x x)
    (hex : B.toBilin'Aux e x = 0) (y : Vec n) : B.toBilin'Aux x y = 0 := by
  have hzero := le_antisymm (h.orth hb he hex) hx
  have hxe : B.toBilin'Aux x e = 0 := (pairing_symm hb _ _).trans hex
  let z := B.toBilin'Aux e e • y - B.toBilin'Aux y e • e
  have hz : B.toBilin'Aux z e = 0 := by simp [z, mul_comm]
  have hh := VolumePolynomials.bilinear_negative_cauchy_schwarz B.toBilin'Aux
    (pairing_symm hb) e (fun t ht => h.orth hb he ((pairing_symm hb e t).trans ht))
    x z hxe hz
  rw [hzero, zero_mul] at hh
  have hp := eq_zero_of_pow_eq_zero (le_antisymm hh (sq_nonneg _))
  simp only [z, map_sub, map_smul, smul_eq_mul, hxe, mul_zero, sub_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left he.ne'

theorem IndexOne.future_pair (h : IndexOne B) (hb : B.IsSymm)
    (he : 0 < B.toBilin'Aux e e) (hx : Future B e x) (hy : Future B e y) :
    0 ≤ B.toBilin'Aux x y := by
  rcases eq_or_lt_of_le hx.2 with h0 | hpx
  · exact (h.radical hb he hx.1 h0.symm _).ge
  rcases eq_or_lt_of_le hy.2 with h0 | hpy
  · rw [pairing_symm hb x y]
    exact (h.radical hb he hy.1 h0.symm _).ge
  have hz := h.orth hb (y := B.toBilin'Aux e y • x - B.toBilin'Aux e x • y) he
    (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm hb y x] at hz
  apply nonneg_of_mul_nonneg_right _ (mul_pos hpx hpy)
  nlinarith only [hz, mul_nonneg (sq_nonneg (B.toBilin'Aux e y)) hx.1,
    mul_nonneg (sq_nonneg (B.toBilin'Aux e x)) hy.1]

theorem IndexOne.future_test (h : IndexOne B) (hb : B.IsSymm)
    (he : 0 < B.toBilin'Aux e e) (hx : Future B e x)
    (hy : 0 < B.toBilin'Aux y y) (hey : 0 ≤ B.toBilin'Aux e y) :
    0 ≤ B.toBilin'Aux y x := h.future_pair hb he ⟨hy.le, hey⟩ hx

theorem Nonnegative.units (hn : Nonnegative B) (i j : Fin n) :
    Future B (unitVec i) (unitVec j) :=
  ⟨by rw [pairing_unitVec]; exact hn _ _, by rw [pairing_unitVec]; exact hn _ _⟩

/-- Subtract a nonnegative multiple of column `j` from a timelike column
`i` to reach the null cone. The other columns remain in the same cone. -/
theorem IndexOne.null_step (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i j : Fin n) (hi : 0 < B i i) (hij : 0 < B i j) :
    ∃ a : ℝ, 0 < a ∧
      B.toBilin'Aux (unitVec i - a • unitVec j) (unitVec i - a • unitVec j) = 0 ∧
      ∀ k, 0 ≤ B.toBilin'Aux (unitVec i - a • unitVec j) (unitVec k) := by
  let r := Real.sqrt (B i j ^ 2 - B i i * B j j)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = B i j ^ 2 - B i i * B j j := Real.sq_sqrt (sub_nonneg.mpr (h.minor hb hn i j))
  let a := B i i / (B i j + r)
  have hp : 0 < B i j + r := add_pos_of_pos_of_nonneg hij hr
  have ha : 0 < a := div_pos hi hp
  have ha1 : a * (B i j + r) = B i i := div_mul_cancel₀ _ hp.ne'
  have ha2 : a * B j j = B i j - r := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_right_comm, ha1]
    nlinarith only [hr2]
  have hz : B.toBilin'Aux (unitVec i - a • unitVec j) (unitVec i - a • unitVec j) = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pairing_unitVec, symm_entry hb j i, ha2]
    nlinarith only [ha1]
  refine ⟨a, ha, hz, fun k => h.future_pair hb (e := unitVec i) ?_ ⟨hz.ge, ?_⟩ (hn.units i k)⟩
  · rwa [pairing_unitVec]
  · simp only [map_sub, map_smul, smul_eq_mul, pairing_unitVec]
    nlinarith only [ha1, mul_nonneg ha.le hr]

end Planar

end
end Future

/-! # Nonnegative combinations of planar bodies and segments -/

@[expose] public section Combinations
noncomputable section
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner
namespace Planar

variable {n m : ℕ} {B : Mat n}

/-- The given matrix is the mixed-area matrix of a tuple of planar convex bodies. -/
def Realized (B : Mat n) : Prop := ∃ K : Tuple n, mixedMatrix K = B

theorem Realized.isMixed (h : Realized B) : IsMixedArea B := by
  obtain ⟨K, hK⟩ := h
  exact ⟨fromPlane ∘ K, realize_fromPlane hK⟩

theorem Realized.symm (h : Realized B) : B.IsSymm := by
  obtain ⟨K, rfl⟩ := h
  exact mixedMatrix_symm K

theorem Realized.reindex (h : Realized B) (φ : Fin m → Fin n) :
    Realized (B.submatrix φ φ) := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K ∘ φ, rfl⟩

theorem realized_zero (n : ℕ) : Realized (0 : Mat n) := by
  refine ⟨0, ?_⟩
  ext i j
  simp [mixedMatrix_apply]

/-- Gram matrix of the rows of V under the bilinear form with matrix B. -/
def gram (B : Mat n) (V : Fin m → Vec n) : Mat m :=
  Matrix.of fun i j => B.toBilin'Aux (V i) (V j)

theorem gram_apply (V : Fin m → Vec n) (i j : Fin m) :
    gram B V i j = B.toBilin'Aux (V i) (V j) := rfl

theorem gram_symm (hb : B.IsSymm) (V : Fin m → Vec n) : (gram B V).IsSymm :=
  Matrix.ext fun _ _ => pairing_symm hb _ _

theorem gram_eq (V : Fin m → Vec n) :
    gram B V = (Matrix.of V) * B * (Matrix.of V)ᵀ := by
  ext i j
  let A := (Matrix.of V)ᵀ
  have he (k : Fin m) : A *ᵥ unitVec k = V k := by rw [unitVec, mulVec_single_one]; rfl
  have h := pairing_congr (B := B) A (unitVec i) (unitVec j)
  rw [pairing_unitVec, he, he, show Aᵀ = Matrix.of V by simp [A]] at h
  exact h.symm

theorem IndexOne.pullback (h : IndexOne B) (V : Fin m → Vec n) :
    IndexOne (gram B V) := by
  rw [gram_eq]
  simpa only [transpose_transpose] using h.congr (Matrix.of V)ᵀ

theorem Realized.pullback (h : Realized B) (V : Fin m → Vec n) (hv : ∀ i j, 0 ≤ V i j) :
    Realized (gram B V) := by
  obtain ⟨K, rfl⟩ := h
  refine ⟨fun i => ∑ j, (V i j) • K j, ?_⟩
  ext i j
  have he := form_eq_mixedArea volume K _ _ (hv i) (hv j)
  rw [form_apply] at he
  rw [mixedMatrix_apply, gram_apply, pairing_sum]
  exact he.symm

theorem Realized.of_gram (h : Realized B) {C : Mat m}
    (V : Fin m → Vec n) (hv : ∀ i j, 0 ≤ V i j)
    (he : ∀ i j, C i j = B.toBilin'Aux (V i) (V j)) : Realized C := by
  rw [show C = gram B V from Matrix.ext he]
  exact h.pullback V hv

theorem mixedArea_segments (u v : Point) :
    2 * mixedArea volume (segmentBody u) (segmentBody v) = |determinant u v| := by
  rw [mixedArea_symm, twice_mixedArea_segment]
  exact length_determinant_centeredSegment u v

theorem Realized.segments (v : Fin n → Point)
    (h : ∀ i j, 2 * B i j = |determinant (v i) (v j)|) : Realized B := by
  refine ⟨segmentBody ∘ v, ?_⟩
  ext i j
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    ((mixedArea_segments _ _).trans (h i j).symm)

theorem Realized.product (u v : Vec n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i j, B i j = u i * v j + v i * u j) : Realized B := by
  let w : Fin 2 → Point := ![(1,0), (0,2)]
  let C : Mat 2 := !![0,1;1,0]
  have hc : Realized C := by
    apply Realized.segments w
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [C, w, determinant]
  apply hc.of_gram (fun i => ![u i, v i])
  · intro i j
    fin_cases j
    · exact hu i
    · exact hv i
  · intro i j
    rw [pairing_sum]
    simp [Fin.sum_univ_two, C, h]

theorem Realized.rankOne (u : Vec n) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i j, B i j = u i * u j) : Realized B := by
  apply Realized.product u (fun i => u i / 2) hu (fun i => div_nonneg (hu i) (by norm_num))
  intro i j
  rw [h]
  ring

theorem Realized.determinants (hb : B.IsSymm) (hn : Nonnegative B)
    (hz : ∀ i, B i i = 0) (i j : Fin n) (hp : 0 < B i j)
    (h : ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → k ≠ l →
      |B j k * B i l - B i k * B j l| = B i j * B k l) : Realized B := by
  have ha (k l : Fin n) : |B j k * B i l - B i k * B j l| = B i j * B k l := by
    by_cases hik : k = i
    · subst k
      simp [hz, symm_entry hb j i, abs_of_nonneg (hn _ _)]
    by_cases hjk : k = j
    · subst k
      simp [hz, abs_of_nonneg (hn _ _)]
    by_cases hil : l = i
    · subst l
      simp [hz, symm_entry hb j i, symm_entry hb k i, abs_of_nonneg (hn _ _), mul_comm]
    by_cases hjl : l = j
    · subst l
      simp [hz, symm_entry hb k j, abs_of_nonneg (hn _ _), mul_comm]
    by_cases hkl : k = l
    · subst l
      simp [hz, mul_comm]
    exact h k l hik hjk hil hjl hkl
  apply Realized.segments (fun k => (B j k / B i j, 2 * B i k))
  intro k l
  have he : determinant (B j k / B i j, 2 * B i k) (B j l / B i j, 2 * B i l) =
      2 * (B j k * B i l - B i k * B j l) / B i j := by
    unfold determinant
    ring
  rw [he, abs_div, abs_mul, ha, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  field_simp

end Planar

end
end Combinations

/-! # Mixed widths and segment replacements

For the Plücker inequalities (Averkov–Soprunov, paper reference [5]) we
work with the doubled mixed area `M`. On segments it is the absolute
determinant. Replacing one polygon by the segment between two of its
points can only decrease its mixed areas, with equality whenever the two
points already realize all relevant support values.
-/

@[expose] public section Width
noncomputable section
open Finset MeasureTheory OAI.Paper092
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
namespace Planar.Plucker

variable {ι : Type} [Fintype ι] {e : ι → Point}
variable {A B : PlanarBody} {u v p q : Point}

/-- Twice the mixed area of the two planar bodies. -/
def M (A B : PlanarBody) : ℝ := 2 * mixedArea volume A B

theorem M_comm (A B : PlanarBody) : M A B = M B A := by
  unfold M
  rw [mixedArea_symm]

theorem M_nonneg (A B : PlanarBody) : 0 ≤ M A B :=
  mul_nonneg (by norm_num) (mixedArea_nonnegative _ _ _)

theorem M_rep (h : Represents A e) (B : PlanarBody) :
    M B A = ∑ i, edgeSupport B (e i) := h B

theorem M_seg (A : PlanarBody) (u : Point) :
    M A (segmentBody u) = edgeSupport A u + edgeSupport A (-u) :=
  twice_mixedArea_segment_support _ _

theorem M_seg_seg (u v : Point) :
    M (segmentBody u) (segmentBody v) = |determinant u v| := mixedArea_segments _ _

/-- The body admits a representation by finitely many oriented edge vectors. -/
def Polygon (A : PlanarBody) : Prop :=
  ∃ n : ℕ, ∃ e : Fin n → Point, Represents A e

theorem Polygon.of_rep (h : Represents A e) : Polygon A := by
  let f := Fintype.equivFin ι
  exact ⟨_, e ∘ f.symm, fun B => (M_rep h B).trans
    (f.symm.sum_comp (fun i => edgeSupport B (e i))).symm⟩

theorem polygon_seg (u : Point) : Polygon (segmentBody u) := by
  refine ⟨2, ![u, -u], fun A => ?_⟩
  rw [twice_mixedArea_segment_support, Fin.sum_univ_two]
  rfl

theorem rep_balance (h : Represents A e) : ∑ i, e i = 0 :=
  Prod.ext (by rw [Prod.fst_sum]; exact h.balance.1)
    (by rw [Prod.snd_sum]; exact h.balance.2)

theorem rep_normal (h : Represents A e) (v : Point) : (∑ i, normal (e i) v) = 0 := by
  simp only [normal_apply, sum_sub_distrib, ← sum_mul, h.balance.1, h.balance.2,
    zero_mul, sub_zero]

theorem M_rep_seg (h : Represents A e) (v : Point) :
    (∑ i, |normal (e i) v|) = 2 * M A (segmentBody v) := by
  rw [M_comm, M_rep h]
  simp only [edgeSupport, support_segmentBody, ← sum_div]
  ring

/-- The point attains the support value for the edge normal. -/
def Hits (A : PlanarBody) (p u : Point) : Prop := normal u p = edgeSupport A u

theorem hit (A : PlanarBody) (u : Point) : ∃ p ∈ A, Hits A p u :=
  SupportGeometry.exists_support A.isCompact A.nonempty _

theorem normal_le (hp : p ∈ A) (u : Point) : normal u p ≤ edgeSupport A u :=
  SupportGeometry.le_support A.isCompact _ hp

theorem hits_iff (hp : p ∈ A) : Hits A p u ↔ ∀ x ∈ A, normal u x ≤ normal u p := by
  constructor
  · intro h x hx
    exact (normal_le hx u).trans_eq h.symm
  · intro h
    exact le_antisymm (normal_le hp u) (SupportGeometry.support_le A.nonempty _ h)

theorem edgeSupport_smul (A : PlanarBody) (u : Point) {a : ℝ} (ha : 0 ≤ a) :
    edgeSupport A (a • u) = a * edgeSupport A u := by
  rw [edgeSupport, normal_smul, support_smul_functional _ _ ha]
  rfl

theorem normal_combo (r s : ℝ) (u v p : Point) :
    normal (r • u + s • v) p = r * normal u p + s * normal v p := by
  simp only [normal_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem support_combo_le (A : PlanarBody) (u v : Point) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    edgeSupport A (r • u + s • v) ≤ r * edgeSupport A u + s * edgeSupport A v := by
  apply SupportGeometry.support_le A.nonempty
  intro p hp
  rw [normal_combo]
  exact add_le_add (mul_le_mul_of_nonneg_left (normal_le hp u) hr)
    (mul_le_mul_of_nonneg_left (normal_le hp v) hs)

theorem support_combo_eq (hp : p ∈ A) (hu : Hits A p u) (hv : Hits A p v) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    edgeSupport A (r • u + s • v) = r * edgeSupport A u + s * edgeSupport A v := by
  apply le_antisymm (support_combo_le _ _ _ hr hs)
  rw [← show normal u p = _ from hu, ← show normal v p = _ from hv, ← normal_combo]
  exact normal_le hp _

theorem chord_formula (h : Represents A e) (p q : Point) :
    M (segmentBody (p-q)) A = ∑ i, max (normal (e i) p) (normal (e i) q) := by
  have he (i : ι) : max (normal (e i) p) (normal (e i) q) =
      edgeSupport (segmentBody (p-q)) (e i) +
      (normal (e i) p + normal (e i) q) / 2 := by
    rw [edgeSupport, support_segmentBody, map_sub]
    rcases le_total (normal (e i) p) (normal (e i) q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he, sum_add_distrib, ← sum_div, sum_add_distrib, rep_normal h, M_rep h]
  ring

theorem chord_le (h : Polygon A) (hp : p ∈ B) (hq : q ∈ B) :
    M (segmentBody (p-q)) A ≤ M B A := by
  obtain ⟨_, _, he⟩ := h
  rw [chord_formula he, M_rep he]
  exact sum_le_sum fun i _ => max_le (normal_le hp _) (normal_le hq _)

theorem chord_eq (h : Represents A e) (hp : p ∈ B) (hq : q ∈ B)
    (hh : ∀ i, Hits B p (e i) ∨ Hits B q (e i)) :
    M (segmentBody (p-q)) A = M B A := by
  rw [chord_formula h, M_rep h]
  apply sum_congr rfl
  intro i _
  refine le_antisymm (max_le (normal_le hp _) (normal_le hq _)) ?_
  rcases hh i with h | h
  · exact h.symm.trans_le (le_max_left _ _)
  · exact h.symm.trans_le (le_max_right _ _)

end Planar.Plucker

end
end Width

end Papers.HeineShephard
