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

public import Papers.HeineShephard.VolumePolynomial.FacetMixedForms
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PlanarMixedForm
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section FacetBochnerIdentity

/-! # The exact facet identities for the mixed-support Bochner argument

The fixed background begins with one genuine support vector `h`. Symmetry
of actual mixed volume moves that argument into the support slot of the
first-variation formula. Extending the resulting identity from the open
support cone gives a bilinear identity on every real height direction.
The coordinate form of the same formula identifies each actual matrix row.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m n : ℕ}

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMixedValue_cons_eq
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (i : Fin m) (v : E) (hv : l i v = 1)
    {x h : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc) (hh : h ∈ typeCone l h₀ hp hc) :
    facetMixedValue l h₀ hp hc (Fin.cons h H) x i v hv =
      facetMixedForm l h₀ hg hp hc i v hv H x h := by
  rw [facetMixedForm_eq l h₀ hg hp hc i v hv H hH hx hh]
  unfold facetMixedValue
  congr 1
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

theorem mixedSupportForm_row_facetMixedForm
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) (x : Fin m → ℝ) :
    ((n + 3 : ℕ) : ℝ) * mixedSupportForm volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H)) (Pi.single i 1) x =
      facetFrameFactor (l i) (v i) (hv i) * facetMixedForm l h₀ hg hp hc i (v i) (hv i) H x h := by
  have hon (y : Fin m → ℝ) (hy : y ∈ typeCone l h₀ hp hc) :
      ((n + 3 : ℕ) : ℝ) * mixedSupportForm volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H)) (Pi.single i 1) y =
      facetFrameFactor (l i) (v i) (hv i) * facetMixedForm l h₀ hg hp hc i (v i) (hv i) H y h := by
    have he := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray
      (Fin.cons h H) (fun j => Fin.cases hh hH j) v hv i hy
    rw [facetMixedValue_cons_eq l h₀ hg hp hc H hH i (v i) (hv i) hy hh] at he
    exact he
  obtain ⟨a, ha, b, hb, rfl⟩ := OpenConeExtension.exists_difference
    (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
    (typeCone_nonempty l h₀ hg hp hc) x
  rw [LinearMap.BilinForm.sub_right, LinearMap.BilinForm.sub_left, mul_sub, mul_sub, hon a ha,
    hon b hb]

theorem mixedSupportMatrix_row_facetMixedForm
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) (x : Fin m → ℝ) :
    ((n + 3 : ℕ) : ℝ) *
        (mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ x) i =
      facetFrameFactor (l i) (v i) (hv i) * facetMixedForm l h₀ hg hp hc i (v i) (hv i) H x h := by
  simpa only [mixedSupportForm_eq_dotProduct, single_one_dotProduct] using
    mixedSupportForm_row_facetMixedForm l h₀ hg hp hc hf hn hray H hH hh v hv i x

theorem mixedSupportForm_facet_bilinear_identity
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (x y : Fin m → ℝ) :
    ((n + 3 : ℕ) : ℝ) * mixedSupportForm volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H)) x y =
      ∑ i, facetFrameFactor (l i) (v i) (hv i) * h i *
        facetMixedForm l h₀ hg hp hc i (v i) (hv i) H x y := by
  let B := mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H))
  let L : Fin m → LinearMap.BilinForm ℝ (Fin m → ℝ) :=
    fun i => facetMixedForm l h₀ hg hp hc i (v i) (hv i) H
  let α : Fin m → ℝ := fun i => facetFrameFactor (l i) (v i) (hv i)
  have heq : (((n + 3 : ℕ) : ℝ) • B) = ∑ i, (α i * h i) • L i := by
    apply bilinear_ext_of_eq_on_cone (typeCone l h₀ hp hc)
      (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    intro a ha b hb
    change ((n + 3 : ℕ) : ℝ) * B a b = _
    have hF : MultilinearDiagonal.PermutationSymmetric
        (supportMultilinearVolume volume l h₀ hg hp hc (n + 3)) :=
      supportMultilinearVolume_reindex volume l h₀ hg hp hc
    have hrotate := hF.rotate_first_three a b h H
    have hfirst := supportMultilinearVolume_firstTwoForm volume l h₀ hg hp hc
      (Fin.cons h H) (fun j => Fin.cases hh hH j)
    have hsecond := supportMultilinearVolume_firstTwoForm volume l h₀ hg hp hc
      (Fin.cons b H) (fun j => Fin.cases hb hH j)
    have hswap : B a b = mixedSupportForm volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons b H)) h a := by
      dsimp only [B]
      unfold coneTuple
      rw [← hfirst, ← hsecond]
      exact hrotate
    rw [hswap, mixedSupportForm_facet_on_cone l h₀ hg hp hc hf hn hray
      (Fin.cons b H) (fun j => Fin.cases hb hH j) v hv hh ha]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [facetMixedValue_cons_eq l h₀ hg hp hc H hH i (v i) (hv i) ha hb]
  have he := congrArg (fun G : LinearMap.BilinForm ℝ (Fin m → ℝ) => G x y) heq
  simpa only [B, L, α, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using he

end VolumePolynomials.PolyhedralSupport

end
end FacetBochnerIdentity

@[expose] public section FiniteBochner
noncomputable section

/-!
# The finite-dimensional Bochner reduction

This is the spectral step in the polytope proof of Alexandrov–Fenchel. All
operator hypotheses are explicit; a geometric application must prove them for
its actual mixed-volume operator. No geometric theorem is asserted here.
-/

namespace VolumePolynomials

open LinearMap Module
open scoped BigOperators RealInnerProductSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The Bochner inequality and a simple maximal eigenvalue one imply that the
quadratic form is nonpositive on the ordinary orthogonal complement of its
one-eigenvector. This uses Mathlib's full finite-dimensional spectral theorem. -/
theorem finite_bochner_nonpos_orthogonal (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (e : E)
    (hmax : ∀ (r : ℝ) (v : E), v ≠ 0 → T v = r • v → r ≤ 1)
    (hsimple : ∀ v : E, T v = v → ∃ c : ℝ, v = c • e)
    (hbochner : ∀ v : E, ⟪T v, v⟫_ℝ ≤ ⟪T v, T v⟫_ℝ)
    (x : E) (hxe : ⟪x, e⟫_ℝ = 0) : ⟪T x, x⟫_ℝ ≤ 0 := by
  classical
  let b := hT.eigenvectorBasis (n := finrank ℝ E) rfl
  let ev := hT.eigenvalues (n := finrank ℝ E) rfl
  have heig : ∀ i, T (b i) = ev i • b i := hT.apply_eigenvectorBasis rfl
  have hle : ∀ i, ev i ≤ 1 := fun i =>
    hmax (ev i) (b i) (b.toBasis.ne_zero i) (heig i)
  have hsq : ∀ i, ev i ≤ (ev i) ^ 2 := by
    intro i
    have h := hbochner (b i)
    simp only [heig, real_inner_smul_left, real_inner_smul_right] at h
    simpa only [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one,
      pow_two] using h
  have hterm : ∀ i, ev i * (b.repr x i) ^ 2 ≤ 0 := by
    intro i
    by_cases hi : ev i ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
    · have hpos : 0 < ev i := lt_of_not_ge hi
      have hge : 1 ≤ ev i := by
        by_contra h
        have hp := mul_pos hpos (sub_pos.mpr (lt_of_not_ge h))
        nlinarith [hsq i]
      have heq : ev i = 1 := le_antisymm (hle i) hge
      obtain ⟨c, hc⟩ := hsimple (b i) (by rw [heig, heq, one_smul])
      have hcoord : b.repr x i = 0 := by
        rw [b.repr_apply_apply, hc, real_inner_smul_left,
          real_inner_comm x e, hxe, mul_zero]
      simp only [hcoord, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  have hquad : ⟪T x, x⟫_ℝ = ∑ i, ev i * (b.repr x i) ^ 2 := by
    rw [← b.sum_inner_mul_inner (T x) x]
    apply Finset.sum_congr rfl
    intro i _
    rw [hT x (b i), heig, real_inner_smul_right,
      real_inner_comm (b i) x, b.repr_apply_apply]
    ring
  rw [hquad]
  exact Finset.sum_nonpos (fun i _ => hterm i)

/-- The finite Bochner hypotheses imply the full reverse Cauchy–Schwarz
inequality for the associated bilinear form, including its null boundary. -/
theorem finite_bochner_reverse_cauchy_schwarz (T : E →ₗ[ℝ] E)
    (hT : T.IsSymmetric) (e : E) (he : T e = e)
    (hmax : ∀ (r : ℝ) (v : E), v ≠ 0 → T v = r • v → r ≤ 1)
    (hsimple : ∀ v : E, T v = v → ∃ c : ℝ, v = c • e)
    (hbochner : ∀ v : E, ⟪T v, v⟫_ℝ ≤ ⟪T v, T v⟫_ℝ)
    (x y : E) (hy : 0 ≤ ⟪T y, y⟫_ℝ) :
    ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ ≤ ⟪T x, y⟫_ℝ ^ 2 := by
  let B : LinearMap.BilinForm ℝ E := LinearMap.comp (innerₗ E) T
  have hB : ∀ v w, B v w = B w v := by
    intro v w
    change ⟪T v, w⟫_ℝ = ⟪T w, v⟫_ℝ
    rw [hT v w, real_inner_comm (T w) v]
  have hperp : ∀ v, B v e = 0 → B v v ≤ 0 := by
    intro v hv
    change ⟪T v, e⟫_ℝ = 0 at hv
    rw [hT v e, he] at hv
    exact finite_bochner_nonpos_orthogonal T hT e hmax hsimple hbochner v hv
  exact bilinear_reverse_cauchy_schwarz B hB e hperp x y hy

end VolumePolynomials

end
end FiniteBochner

@[expose] public section MatrixPositiveEigenvector
noncomputable section

/-!
# Normalizing a positive eigenvector

Diagonal conjugation reduces the maximum principle for an operator with a
strictly positive fixed vector to the row-sum-one case. Diagonal entries may
have either sign, as they do for mixed-volume operators.
-/

namespace VolumePolynomials
open Finset Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix conjugated by the diagonal weights h, scaling entry ij by hⱼ/hᵢ. -/
def positiveConjugate (A : Matrix ι ι ℝ) (h : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => A i j * h j / h i

omit [DecidableEq ι] in
theorem positiveConjugate_row_sum (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hfix : A *ᵥ h = h) :
    ∀ i, ∑ j, positiveConjugate A h i j = 1 := by
  intro i
  simp only [positiveConjugate, ← sum_div]
  change (A *ᵥ h) i / h i = 1
  rw [hfix, div_self (hpos i).ne']

omit [Fintype ι] [DecidableEq ι] in
theorem positiveConjugate_offdiag (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∀ i j, i ≠ j → 0 ≤ positiveConjugate A h i j := by
  intro i j hij
  exact div_nonneg (mul_nonneg (hoff i j hij) (hpos j).le) (hpos i).le

omit [Fintype ι] [DecidableEq ι] in
theorem positiveConjugate_positiveEdge_iff (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (i j : ι) :
    MatrixPositiveEdge (positiveConjugate A h) i j ↔ MatrixPositiveEdge A i j := by
  simp only [MatrixPositiveEdge, positiveConjugate,
    div_pos_iff_of_pos_right (hpos i), mul_pos_iff_of_pos_right (hpos j)]

omit [DecidableEq ι] in
theorem positiveConjugate_mulVec (A : Matrix ι ι ℝ) (h : ι → ℝ)
    (hne : ∀ i, h i ≠ 0) (x : ι → ℝ) (i : ι) :
    (positiveConjugate A h *ᵥ (fun j => x j / h j)) i = (A *ᵥ x) i / h i := by
  change (∑ j, (A i j * h j / h i) * (x j / h j)) =
    (∑ j, A i j * x j) / h i
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  field_simp [hne i, hne j]

omit [DecidableEq ι] in
/-- A positive fixed vector bounds every real eigenvalue by one. -/
theorem matrix_eigenvalue_le_one_of_positive_fixed (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hfix : A *ᵥ h = h)
    (r : ℝ) (x : ι → ℝ) (hx : x ≠ 0) (heig : A *ᵥ x = r • x) : r ≤ 1 := by
  classical
  let y : ι → ℝ := fun i => x i / h i
  have hy : y ≠ 0 := by
    intro hyzero
    apply hx
    funext i
    have hi : x i / h i = 0 := congrFun hyzero i
    exact (div_eq_zero_iff).mp hi |>.resolve_right (hpos i).ne'
  have hyeig : positiveConjugate A h *ᵥ y = r • y := by
    funext i
    rw [positiveConjugate_mulVec A h (fun j => (hpos j).ne'), heig]
    change (r * x i) / h i = r * (x i / h i)
    exact mul_div_assoc _ _ _
  exact matrix_eigenvalue_le_one (positiveConjugate A h)
    (positiveConjugate_offdiag A h hpos hoff)
    (positiveConjugate_row_sum A h hpos hfix) r y hy hyeig

omit [DecidableEq ι] in
/-- Positive-entry connectivity makes the fixed space exactly the span of the
positive fixed vector. -/
theorem matrix_fixed_eq_smul_positive [Nonempty ι] (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j)
    (h : ι → ℝ) (hpos : ∀ i, 0 < h i) (hfix : A *ᵥ h = h)
    (x : ι → ℝ) (hx : A *ᵥ x = x) : ∃ c : ℝ, x = c • h := by
  classical
  let y : ι → ℝ := fun i => x i / h i
  have hyfix : positiveConjugate A h *ᵥ y = y := by
    funext i
    rw [positiveConjugate_mulVec A h (fun j => (hpos j).ne'), hx]
  have hc : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge (positiveConjugate A h)) i j := by
    intro i j
    exact Relation.ReflTransGen.mono
      (fun a b hab => (positiveConjugate_positiveEdge_iff A h hpos a b).mpr hab)
      i j (hconn i j)
  obtain ⟨c, hc⟩ := matrix_fixed_eq_constant (positiveConjugate A h)
    (positiveConjugate_offdiag A h hpos hoff)
    (positiveConjugate_row_sum A h hpos hfix) hc y hyfix
  refine ⟨c, funext fun i => ?_⟩
  have hi : x i / h i = c := congrFun hc i
  exact (div_eq_iff (hpos i).ne').mp hi

end VolumePolynomials

end
end MatrixPositiveEigenvector

@[expose] public section WeightedMatrixBochner

noncomputable section

/-!
# The weighted matrix form of the finite Bochner argument

For a symmetric matrix `M`, a positive vector `h` with positive `M h`
determines positive weights `mᵢ = (M h)ᵢ / hᵢ`. Conjugation by their square
roots turns the weighted operator into an ordinary symmetric Euclidean
operator. The maximum principle and the finite-dimensional spectral
theorem then give the full reverse Cauchy--Schwarz inequality.
-/

open Matrix Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace

namespace VolumePolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bilinear form pairing the matrix image of x with y. -/
def matrixForm (M : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, (M *ᵥ x) i * y i

theorem euclidean_matrix_inner (M : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = matrixForm M x.ofLp y.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
    dotProduct, Pi.star_apply, star_trivial, matrixForm]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

omit [DecidableEq ι] in
/-- A matrix version of the already proved Euclidean Bochner reduction.
The positive-entry graph may have arbitrary diagonal entries. -/
theorem matrix_bochner_reverse_cauchy_schwarz
    (M : Matrix ι ι ℝ) (hsym : ∀ i j, M i j = M j i)
    (h : ι → ℝ) (hpos : ∀ i, 0 < h i) (hfix : M *ᵥ h = h)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge M) i j)
    (hbochner : ∀ x : ι → ℝ,
      matrixForm M x x ≤ ∑ i, (M *ᵥ x) i ^ 2)
    (x y : ι → ℝ) (hy : 0 ≤ matrixForm M y y) :
    matrixForm M x x * matrixForm M y y ≤ matrixForm M x y ^ 2 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi =>
      let := hi
      simp [matrixForm]
  | inr hi =>
      let := hi
      let T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := M.toEuclideanLin
      let e : EuclideanSpace ℝ ι := WithLp.toLp 2 h
      have hT : T.IsSymmetric := by
        apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
        ext i j
        simpa only [Matrix.conjTranspose_apply, star_trivial] using hsym j i
      have he : T e = e := by
        change WithLp.toLp 2 (M *ᵥ h) = WithLp.toLp 2 h
        rw [hfix]
      have hmax : ∀ (r : ℝ) (v : EuclideanSpace ℝ ι),
          v ≠ 0 → T v = r • v → r ≤ 1 := by
        intro r v hv heig
        have hv' : v.ofLp ≠ 0 := by
          intro hz
          apply hv
          apply WithLp.ofLp_injective
          exact hz
        have heig' : M *ᵥ v.ofLp = r • v.ofLp :=
          congrArg WithLp.ofLp heig
        exact matrix_eigenvalue_le_one_of_positive_fixed M hoff h hpos hfix r v.ofLp hv' heig'
      have hsimple : ∀ v : EuclideanSpace ℝ ι,
          T v = v → ∃ c : ℝ, v = c • e := by
        intro v hv
        have hv' : M *ᵥ v.ofLp = v.ofLp := congrArg WithLp.ofLp hv
        obtain ⟨c, hc⟩ := matrix_fixed_eq_smul_positive M hoff hconn h hpos hfix v.ofLp hv'
        exact ⟨c, WithLp.ofLp_injective 2 hc⟩
      have hbochner' : ∀ v : EuclideanSpace ℝ ι,
          ⟪T v, v⟫_ℝ ≤ ⟪T v, T v⟫_ℝ := by
        intro v
        rw [euclidean_matrix_inner]
        have hnorm : ⟪T v, T v⟫_ℝ = ∑ i, (M *ᵥ v.ofLp) i ^ 2 := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, T,
            Matrix.ofLp_toLpLin, dotProduct, Pi.star_apply, star_trivial, pow_two]
        rw [hnorm]
        exact hbochner v.ofLp
      have hresult := finite_bochner_reverse_cauchy_schwarz T hT e he hmax hsimple hbochner'
        (WithLp.toLp 2 x) (WithLp.toLp 2 y)
        (by simpa only [T, euclidean_matrix_inner, WithLp.ofLp_toLp] using hy)
      simpa only [T, euclidean_matrix_inner, WithLp.ofLp_toLp] using hresult

/-- Matrix entries divided by the square roots of both coordinate weights. -/
def sqrtConjugate (M : Matrix ι ι ℝ) (m : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => M i j / (Real.sqrt (m i) * Real.sqrt (m j))

/-- Coordinates rescaled by the square roots of the weights. -/
def sqrtWeighted (m x : ι → ℝ) : ι → ℝ := fun i => Real.sqrt (m i) * x i

omit [DecidableEq ι] in
theorem sqrtConjugate_mulVec (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (x : ι → ℝ) (i : ι) :
    (sqrtConjugate M m *ᵥ sqrtWeighted m x) i = (M *ᵥ x) i / Real.sqrt (m i) := by
  change (∑ j, M i j / (Real.sqrt (m i) * Real.sqrt (m j)) *
      (Real.sqrt (m j) * x j)) = (∑ j, M i j * x j) / Real.sqrt (m i)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [(Real.sqrt_pos.mpr (hm i)).ne', (Real.sqrt_pos.mpr (hm j)).ne']

omit [DecidableEq ι] in
theorem sqrtConjugate_form (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (x y : ι → ℝ) :
    matrixForm (sqrtConjugate M m) (sqrtWeighted m x) (sqrtWeighted m y) =
      matrixForm M x y := by
  unfold matrixForm
  apply Finset.sum_congr rfl
  intro i _
  rw [sqrtConjugate_mulVec M m hm x i]
  dsimp only [sqrtWeighted]
  field_simp [(Real.sqrt_pos.mpr (hm i)).ne']

omit [DecidableEq ι] in
theorem sqrtConjugate_norm (M : Matrix ι ι ℝ) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) (x : ι → ℝ) :
    (∑ i, (sqrtConjugate M m *ᵥ sqrtWeighted m x) i ^ 2) =
      ∑ i, (M *ᵥ x) i ^ 2 / m i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [sqrtConjugate_mulVec M m hm x i, div_pow, Real.sq_sqrt (hm i).le]

omit [DecidableEq ι] in
/-- The weighted spectral criterion, with independently specified positive
weights and their actual eigenvector equation. -/
theorem weighted_matrix_reverse_cauchy_schwarz
    (M : Matrix ι ι ℝ) (hsym : ∀ i j, M i j = M j i)
    (m h : ι → ℝ) (hm : ∀ i, 0 < m i) (hh : ∀ i, 0 < h i)
    (hweighted : ∀ i, (M *ᵥ h) i = m i * h i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge M) i j)
    (hbochner : ∀ x : ι → ℝ,
      matrixForm M x x ≤ ∑ i, (M *ᵥ x) i ^ 2 / m i)
    (x y : ι → ℝ) (hy : 0 ≤ matrixForm M y y) :
    matrixForm M x x * matrixForm M y y ≤ matrixForm M x y ^ 2 := by
  classical
  let A := sqrtConjugate M m
  let e := sqrtWeighted m h
  have hA : ∀ i j, A i j = A j i := by
    intro i j
    dsimp only [A, sqrtConjugate]
    rw [hsym i j, mul_comm (Real.sqrt (m i))]
  have he : ∀ i, 0 < e i := fun i => mul_pos (Real.sqrt_pos.mpr (hm i)) (hh i)
  have hfix : A *ᵥ e = e := by
    funext i
    rw [sqrtConjugate_mulVec M m hm h i, hweighted i]
    change m i * h i / Real.sqrt (m i) = Real.sqrt (m i) * h i
    calc
      _ = Real.sqrt (m i) ^ 2 * h i / Real.sqrt (m i) :=
        congrArg (fun a : ℝ => a * h i / Real.sqrt (m i)) (Real.sq_sqrt (hm i).le).symm
      _ = _ := by
        field_simp [(Real.sqrt_pos.mpr (hm i)).ne']
  have hoffA : ∀ i j, i ≠ j → 0 ≤ A i j := by
    intro i j hij
    exact div_nonneg (hoff i j hij)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hedges : ∀ i j, MatrixPositiveEdge M i j → MatrixPositiveEdge A i j := by
    rintro i j ⟨hne, hpos⟩
    exact ⟨hne, div_pos hpos (mul_pos (Real.sqrt_pos.mpr (hm i)) (Real.sqrt_pos.mpr (hm j)))⟩
  have hconnA : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j :=
    fun i j => Relation.ReflTransGen.mono hedges i j (hconn i j)
  have hbochnerA : ∀ v : ι → ℝ, matrixForm A v v ≤ ∑ i, (A *ᵥ v) i ^ 2 := by
    intro v
    let u : ι → ℝ := fun i => v i / Real.sqrt (m i)
    have hu : sqrtWeighted m u = v := by
      funext i
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hm i)).ne'
    rw [← hu, sqrtConjugate_form M m hm, sqrtConjugate_norm M m hm]
    exact hbochner u
  have hresult := matrix_bochner_reverse_cauchy_schwarz A hA e he hfix hoffA hconnA hbochnerA
    (sqrtWeighted m x) (sqrtWeighted m y)
    (by rwa [sqrtConjugate_form M m hm])
  simpa only [A, sqrtConjugate_form M m hm] using hresult

omit [DecidableEq ι] in
/-- The form used by the geometric Alexandrov operator. The weights are
computed from `M` and `h`; there is no independent operator premise. -/
theorem matrix_reverse_cauchy_schwarz_of_weighted_bochner
    (M : Matrix ι ι ℝ) (hsym : ∀ i j, M i j = M j i)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) (hMh : ∀ i, 0 < (M *ᵥ h) i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge M) i j)
    (hbochner : ∀ x : ι → ℝ,
      matrixForm M x x ≤ ∑ i, (M *ᵥ x) i ^ 2 / ((M *ᵥ h) i / h i))
    (x y : ι → ℝ) (hy : 0 ≤ matrixForm M y y) :
    matrixForm M x x * matrixForm M y y ≤ matrixForm M x y ^ 2 := by
  classical
  apply weighted_matrix_reverse_cauchy_schwarz M hsym
    (fun i => (M *ᵥ h) i / h i) h
    (fun i => div_pos (hMh i) (hh i)) hh
    (fun i => (div_mul_cancel₀ _ (hh i).ne').symm) hoff hconn hbochner x y hy

end VolumePolynomials

end
end WeightedMatrixBochner

@[expose] public section FacetBochnerStep

/-! # The dimension step of Alexandrov--Fenchel on a common simple type

The only inductive input is the literal mixed-volume inequality on the
actual lower-dimensional facet spaces. All operator identities, positivity,
off-diagonal signs, and connectivity are derived from the genuine bodies.
The endpoint of this module is an induction step; the dimension induction
and approximation to arbitrary bodies are supplied separately.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m n : ℕ}

theorem facet_bochner_summand
    {N α h u v w r s : ℝ} (hN : 0 < N) (hα : 0 < α) (hh : 0 < h)
    (hw : 0 < w) (hr : N * r = α * v) (hs : N * s = α * w)
    (hi : u * w ≤ v ^ 2) : (α * h / N) * u ≤ r ^ 2 / (s / h) := by
  have hr' : r = α * v / N := by
    apply (eq_div_iff hN.ne').mpr
    nlinarith [hr]
  have hs' : s = α * w / N := by
    apply (eq_div_iff hN.ne').mpr
    nlinarith [hs]
  have he : r ^ 2 / (s / h) = (α * h / N) * (v ^ 2 / w) := by
    rw [hr', hs']
    field_simp [hN.ne', hα.ne', hh.ne', hw.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr hi)
    (div_nonneg (mul_nonneg hα.le hh.le) hN.le)

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMixedForm_reference_inequality_of_lower_dimension
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (i : Fin m) (v : E) (hv : l i v = 1)
    (hIH : ∀ (K : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
      (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A K)) *
        mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B K)) ^ 2)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc) (x : Fin m → ℝ) :
    facetMixedForm l h₀ hg hp hc i v hv H x x *
        facetMixedForm l h₀ hg hp hc i v hv H h h ≤
      facetMixedForm l h₀ hg hp hc i v hv H x h ^ 2 := by
  apply OpenConeExtension.bilinear_reference_inequality_of_cone
    (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
    (facetMixedForm l h₀ hg hp hc i v hv H)
    (facetMixedForm_symmetric l h₀ hg hp hc i v hv H) hh
  intro y hy
  rw [facetMixedForm_eq l h₀ hg hp hc i v hv H hH hy hy,
    facetMixedForm_eq l h₀ hg hp hc i v hv H hH hh hh,
    facetMixedForm_eq l h₀ hg hp hc i v hv H hH hy hh]
  exact hIH _ _ _

omit [Nontrivial E] in
theorem matrixForm_mixedSupportMatrix
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : Fin m → ℝ) :
    matrixForm (mixedSupportMatrix volume l h₀ hg hp hc K) x y =
      mixedSupportForm volume l h₀ hg hp hc K x y := by
  rw [mixedSupportForm_symmetric volume l h₀ hg hp hc K x y,
    mixedSupportForm_eq_dotProduct]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem mixedSupportMatrix_image_pos
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) :
    0 < (mixedSupportMatrix volume l h₀ hg hp hc
      (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ h) i := by
  have he := mixedSupportMatrix_row_facetMixedForm l h₀ hg hp hc hf hn hray
    H hH hh v hv i h
  have hpos := mul_pos (facetFrameFactor_pos (l i) (v i) (hv i))
    (facetMixedForm_positive l h₀ hg hp hc hf i (v i) (hv i) hdim H hH hh hh)
  rw [← he] at hpos
  exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < ((n + 3 : ℕ) : ℝ))).mp hpos

theorem mixedSupportMatrix_bochner_of_lower_dimension
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (hIH : ∀ i (K : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
      (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A K)) *
        mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B K)) ^ 2)
    (x : Fin m → ℝ) :
    matrixForm (mixedSupportMatrix volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H))) x x ≤
      ∑ i, ((mixedSupportMatrix volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ x) i) ^ 2 /
        ((mixedSupportMatrix volume l h₀ hg hp hc
          (coneTuple l h₀ hp hc (Fin.cons h H)) *ᵥ h) i / h i) := by
  let N : ℝ := ((n + 3 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let α : Fin m → ℝ := fun i => facetFrameFactor (l i) (v i) (hv i)
  let L : Fin m → LinearMap.BilinForm ℝ (Fin m → ℝ) :=
    fun i => facetMixedForm l h₀ hg hp hc i (v i) (hv i) H
  let A := mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H))
  have hsum : matrixForm A x x = ∑ i, (α i * h i / N) * L i x x := by
    rw [matrixForm_mixedSupportMatrix]
    have he := mixedSupportForm_facet_bilinear_identity l h₀ hg hp hc hf hn hray
      H hH hh v hv x x
    calc
      _ = (∑ i, α i * h i * L i x x) / N := by
        apply (eq_div_iff hN.ne').mpr
        nlinarith [he]
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hsum]
  apply Finset.sum_le_sum
  intro i _
  exact facet_bochner_summand hN (facetFrameFactor_pos (l i) (v i) (hv i)) (hh.1 i)
    (facetMixedForm_positive l h₀ hg hp hc hf i (v i) (hv i) hdim H hH hh hh)
    (mixedSupportMatrix_row_facetMixedForm l h₀ hg hp hc hf hn hray H hH hh v hv i x)
    (mixedSupportMatrix_row_facetMixedForm l h₀ hg hp hc hf hn hray H hH hh v hv i h)
    (facetMixedForm_reference_inequality_of_lower_dimension l h₀ hg hp hc
      H hH i (v i) (hv i) (hIH i) hh x)

theorem mixedSupportForm_reverse_cauchy_schwarz_of_lower_dimension
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {h : Fin m → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (hIH : ∀ i (K : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
      (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A K)) *
        mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B K)) ^ 2)
    (x y : Fin m → ℝ)
    (hy : 0 ≤ mixedSupportForm volume l h₀ hg hp hc
      (coneTuple l h₀ hp hc (Fin.cons h H)) y y) :
    mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) x x *
        mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) y y ≤
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc (Fin.cons h H)) x y ^ 2 := by
  let G : Fin (n + 1) → Fin m → ℝ := Fin.cons h H
  have hG : ∀ j, G j ∈ typeCone l h₀ hp hc := fun j => Fin.cases hh hH j
  let A := mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc G)
  have he := matrix_reverse_cauchy_schwarz_of_weighted_bochner A
    (mixedSupportMatrix_symmetric volume l h₀ hg hp hc _) h hh.1
    (mixedSupportMatrix_image_pos l h₀ hg hp hc hf hn hray hdim H hH hh v hv)
    (mixedSupportMatrix_offdiag_nonnegative l h₀ hg hp hc hf hn hray G hG hdim v hv)
    (mixedSupportMatrix_positive_graph_connected l h₀ hg hp hc hf hn hray hdim G hG v hv)
    (mixedSupportMatrix_bochner_of_lower_dimension l h₀ hg hp hc hf hn hray
      hdim H hH hh v hv hIH) x y
    (by simpa only [A, matrixForm_mixedSupportMatrix] using hy)
  simpa only [A, G, matrixForm_mixedSupportMatrix] using he

end VolumePolynomials.PolyhedralSupport

end
end FacetBochnerStep

@[expose] public section FiniteHullInvariantTransfer

/-! # Closed translation-invariant properties of tuples of convex bodies

Actual finite convex hulls are dense in the Hausdorff metric. A finite
simplex thickening makes their centered total sum full dimensional. These
two limit arguments remove the auxiliary centering and interior conditions
from any closed property invariant under independent translations.
-/

noncomputable section
open Set Filter Module
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}

theorem all_bodyTuples_of_centered_finiteHull
    (hN : 0 < N) (S : Set (Fin N → ConvexBody E)) (hclosed : IsClosed S)
    (htranslate : ∀ K ∈ S, ∀ v : Fin N → E,
      (fun i => translateBody (v i) (K i)) ∈ S)
    (hcenter : ∀ K : Fin N → ConvexBody E,
      (∀ i, IsFiniteHull (K i : Set E)) → (∀ i, (0 : E) ∈ K i) →
      (0 : E) ∈ interior (↑(∑ i, K i) : Set E) → K ∈ S)
    (K : Fin N → ConvexBody E) : K ∈ S := by
  have hfinite : {L : Fin N → ConvexBody E | ∀ i, IsFiniteHull (L i : Set E)} ⊆ S := by
    intro L hL
    choose p hp using fun i => (L i).nonempty
    let Q : Fin N → ConvexBody E := fun i => translateBody (-p i) (L i)
    have hQ0 : ∀ i, (0 : E) ∈ Q i := fun i => zero_mem_translateBody_neg (hp i)
    have hQfinite : ∀ i, IsFiniteHull (Q i : Set E) :=
      fun i => isFiniteHull_translateBody (hL i) (-p i)
    obtain ⟨P, hPfinite, hPint⟩ := exists_finiteHull_with_zero_interior (E := E)
    have hP0 : (0 : E) ∈ P := interior_subset hPint
    let R : ℝ → Fin N → ConvexBody E := fun r i => Q i + r • P
    have hR0 (r : ℝ) (i : Fin N) : (0 : E) ∈ R r i :=
      ⟨0, hQ0 i, 0, ⟨0, hP0, by simp⟩, zero_add 0⟩
    have hRfinite (r : ℝ) (i : Fin N) : IsFiniteHull (R r i : Set E) :=
      (hQfinite i).add (hPfinite.smul r)
    have hRint {r : ℝ} (hr : 0 < r) :
        (0 : E) ∈ interior (↑(∑ i, R r i) : Set E) := by
      have hpint : (0 : E) ∈ interior (r • (P : Set E)) := by
        rw [interior_smul₀ hr.ne']
        exact ⟨0, hPint, by simp⟩
      have hsub : r • (P : Set E) ⊆ (↑(∑ i, R r i) : Set E) := by
        intro x hx
        apply body_le_sum_of_zero_mem (R r) (hR0 r) (⟨0, hN⟩ : Fin N)
        exact ⟨0, hQ0 _, x, hx, zero_add x⟩
      exact interior_mono hsub hpint
    have hcont : Continuous R := by
      dsimp [R]
      fun_prop
    have ht : Tendsto R (𝓝[>] 0) (𝓝 Q) := by
      simpa only [R, body_zero_smul, add_zero] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hRmem : ∀ᶠ r : ℝ in 𝓝[>] 0, R r ∈ S := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hcenter (R r) (hRfinite r) (hR0 r) (hRint hr)
    have hQ : Q ∈ S := hclosed.mem_of_tendsto ht hRmem
    have hback := htranslate Q hQ p
    simpa only [Q, translateBody_translate, add_neg_cancel, translateBody_zero] using hback
  exact closure_minimal hfinite hclosed (dense_finiteHullBodyTuples (E := E) N K)

end VolumePolynomials

end
end FiniteHullInvariantTransfer

end Papers.HeineShephard
