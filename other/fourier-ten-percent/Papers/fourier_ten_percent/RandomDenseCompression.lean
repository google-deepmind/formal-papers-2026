/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact dense unitary compressions, their finite coordinate Grams and
normalized cyclic Fourier matrices. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomDenseCompression

open Module
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]

/-- The orthogonal compression of an isometric automorphism to a subspace. -/
@[expose] def compression (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) : S →L[𝕜] S :=
  S.orthogonalProjectionOnto.comp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp S.subtypeL)

/-- Exactly the ambient vectors in the selected space whose images also lie in it. -/
def retained (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) : Submodule 𝕜 E :=
  S ⊓ S.comap U.toLinearEquiv.toLinearMap

theorem retained_dimension (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) :
    2 * finrank 𝕜 S - finrank 𝕜 E ≤ finrank 𝕜 (retained U S) := by
  let T := S.comap U.toLinearEquiv.toLinearMap
  have hT : finrank 𝕜 T = finrank 𝕜 S := by
    change finrank 𝕜 (S.comap (U.toLinearEquiv : E →ₗ[𝕜] E)) = _
    rw [Submodule.comap_equiv_eq_map_symm]
    exact U.toLinearEquiv.symm.finrank_map_eq S
  have hsum := S.finrank_sup_add_finrank_inf_eq T
  have hsup := (S ⊔ T).finrank_le
  change 2 * finrank 𝕜 S - finrank 𝕜 E ≤ finrank 𝕜 (S ⊓ T : Submodule 𝕜 E)
  omega

theorem compression_apply (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) (x : S) :
    compression U S x = S.orthogonalProjectionOnto (U x) := rfl

theorem compression_of_retained (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E)
    (x : S) (hx : U x ∈ S) :
    (compression U S x : E) = U x := by
  exact (S.starProjection_eq_self_iff).mpr hx

theorem norm_compression_le_one (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) :
    ‖compression U S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, compression_apply]
  calc
    _ ≤ ‖S.orthogonalProjectionOnto‖ * ‖U (x : E)‖ := S.orthogonalProjectionOnto.le_opNorm _
    _ ≤ 1 * ‖U (x : E)‖ :=
      mul_le_mul_of_nonneg_right S.orthogonalProjectionOnto_norm_le (norm_nonneg _)
    _ = ‖x‖ := by simp

/-- A subspace of dimension exceeding half the ambient dimension always compresses to norm one. -/
theorem norm_compression_eq_one (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E)
    (dense : finrank 𝕜 E < 2 * finrank 𝕜 S) : ‖compression U S‖ = 1 := by
  apply le_antisymm (norm_compression_le_one U S)
  have hpos : 0 < finrank 𝕜 (retained U S) := by
    have h := retained_dimension U S
    omega
  obtain ⟨x,hx⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp hpos)
  let y : S := ⟨x.val,x.property.1⟩
  have hnorm : ‖compression U S y‖ = ‖y‖ := by
    change ‖(compression U S y : E)‖ = ‖(y : E)‖
    rw [compression_of_retained U S y x.property.2, U.norm_map]
  have hy : y ≠ 0 := by
    intro hz
    exact hx (Subtype.ext (congrArg (fun z : S => (z : E)) hz))
  have hbound := (compression U S).le_opNorm y
  rw [hnorm] at hbound
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hy)).mp hbound

/-- The unit singular subspace is the eigenspace of the compressed Gram operator at one. -/
def unitSingularSpace (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) : Submodule 𝕜 S :=
  Module.End.eigenspace (((ContinuousLinearMap.adjoint (compression U S)).comp
    (compression U S)).toLinearMap) 1

theorem mem_unitSingularSpace_iff (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) (x : S) :
    x ∈ unitSingularSpace U S ↔ U x ∈ S := by
  let A := compression U S
  change x ∈ Module.End.eigenspace ((ContinuousLinearMap.adjoint A).comp A).toLinearMap 1 ↔ _
  rw [Module.End.mem_eigenspace_iff, one_smul]
  change (ContinuousLinearMap.adjoint A) (A x) = x ↔ _
  constructor
  · intro h
    have gram := A.apply_norm_sq_eq_inner_adjoint_left x
    change ‖A x‖ ^ 2 = RCLike.re (inner 𝕜 ((ContinuousLinearMap.adjoint A) (A x)) x) at gram
    rw [h, inner_self_eq_norm_sq] at gram
    apply (S.mem_iff_norm_starProjection (U x)).2
    change ‖A x‖ = ‖U x‖
    rw [U.norm_map]
    change ‖A x‖ = ‖x‖
    nlinarith [norm_nonneg (A x), norm_nonneg x]
  · intro hs
    apply ext_inner_right 𝕜
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner 𝕜 (A x) (S.orthogonalProjectionOnto (U y)) = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner 𝕜 ((compression U S x : S) : E) (U y) = _
    rw [compression_of_retained U S x hs, U.inner_map_map]
    rfl

/-- The multiplicity of the singular value one equals the exact intersection dimension. -/
theorem unitSingularSpace_dimension_eq (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) :
    finrank 𝕜 (unitSingularSpace U S) = finrank 𝕜 (retained U S) := by
  let j : retained U S →ₗ[𝕜] S := Submodule.inclusion inf_le_left
  let f : retained U S →ₗ[𝕜] unitSingularSpace U S :=
    j.codRestrict _ fun x => (mem_unitSingularSpace_iff U S (j x)).mpr x.property.2
  have hi : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : unitSingularSpace U S => ((z : S) : E)) hxy)
  have hs : Function.Surjective f := by
    intro z
    refine ⟨⟨((z : S) : E), z.val.property, (mem_unitSingularSpace_iff U S z.val).mp z.property⟩,
      ?_⟩
    rfl
  exact (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq.symm

/-- At least the dimension excess contributes exact unit singular values. -/
theorem unitSingularSpace_dimension_ge (U : E ≃ₗᵢ[𝕜] E) (S : Submodule 𝕜 E) :
    2 * finrank 𝕜 S - finrank 𝕜 E ≤ finrank 𝕜 (unitSingularSpace U S) := by
  rw [unitSingularSpace_dimension_eq]
  exact retained_dimension U S

open Matrix
open scoped Matrix
section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)

/-- The columns are the standard basis vectors indexed by the selected coordinates. -/
def coordJ : Matrix ι s ℂ := fun i j => if i = (j : ι) then 1 else 0

/-- Orthogonal projection on precisely the coordinates in the selector. -/
@[expose] def coordP : Matrix ι ι ℂ := coordJ s * (coordJ s)ᴴ

theorem mul_coordJ {κ : Type*} (A : Matrix κ ι ℂ) (i : κ) (j : s) :
    (A * coordJ s) i j = A i j := by
  classical
  simp [Matrix.mul_apply, coordJ, mul_ite]

theorem coordJ_star_mul {κ : Type*} (A : Matrix ι κ ℂ) (i : s) (j : κ) :
    ((coordJ s)ᴴ * A) i j = A i j := by
  classical
  simp [Matrix.mul_apply, conjTranspose_apply, coordJ, apply_ite (star : ℂ → ℂ), ite_mul]

theorem coordJ_star_self : (coordJ s)ᴴ * coordJ s = 1 := by
  ext i j
  rw [coordJ_star_mul]
  by_cases h : i = j
  · subst j
    simp [coordJ]
  · have hv : (i : ι) ≠ (j : ι) := fun e => h (Subtype.ext e)
    simp [coordJ, h, hv]

omit [Fintype ι] in
theorem coordP_apply (i j : ι) : coordP s i j = if i = j ∧ i ∈ s then 1 else 0 := by
  classical
  by_cases hi : i ∈ s
  · let z : s := ⟨i,hi⟩
    have h (x : s) : (i = x.val) ↔ (x = z) := by simp [z, Subtype.ext_iff, eq_comm]
    change (∑ x : s, coordJ s i x * star (coordJ s j x)) = _
    rw [Fintype.sum_eq_single z]
    · simp [coordJ, z, hi, eq_comm]
    · intro x hx
      have hn : i ≠ x.val := fun e => hx ((h x).mp e)
      simp [coordJ, hn]
  · have h (x : s) : i ≠ x.val := fun e => hi (e ▸ x.property)
    simp [coordP, Matrix.mul_apply, coordJ, h, hi]

theorem principal_eq (F : Matrix ι ι ℂ) :
    F.submatrix Subtype.val Subtype.val = (coordJ s)ᴴ * F * coordJ s := by
  ext i j
  rw [mul_coordJ, coordJ_star_mul]
  rfl

/-- The Gram of the actual principal matrix is the restriction of the conjugate selector. -/
theorem principal_gram (F : Matrix ι ι ℂ) :
    let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
    Aᴴ * A = (coordJ s)ᴴ * (Fᴴ * coordP s * F) * coordJ s := by
  dsimp only
  rw [principal_eq s F]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, coordP, Matrix.mul_assoc]

/-- The product of ambient selectors is the zero-extension of the principal matrix Gram. -/
theorem principal_gram_ambient (F : Matrix ι ι ℂ) :
    let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
    coordP s * (Fᴴ * coordP s * F) * coordP s = coordJ s * (Aᴴ * A) * (coordJ s)ᴴ := by
  dsimp only
  rw [principal_gram s F]
  simp only [coordP, Matrix.mul_assoc]

/-- A nonzero squared singular value is equivalent to the same eigenvalue of the ambient
product of coordinate and conjugate-coordinate projections. -/
theorem principal_squared_singular_iff (F : Matrix ι ι ℂ) (t : ℂ) (ht : t ≠ 0) :
    let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
    (∃ y : s → ℂ, y ≠ 0 ∧ (Aᴴ * A) *ᵥ y = t • y) ↔
    ∃ x : ι → ℂ, x ≠ 0 ∧ (coordP s * (Fᴴ * coordP s * F)) *ᵥ x = t • x := by
  dsimp only
  let J := coordJ s
  let Q := Fᴴ * coordP s * F
  have hj : Jᴴ * J = 1 := coordJ_star_self s
  have hp : coordP s = J * Jᴴ := rfl
  rw [principal_gram s F]
  change (∃ y : s → ℂ, y ≠ 0 ∧ (Jᴴ * Q * J) *ᵥ y = t • y) ↔ _
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨J *ᵥ y, ?_, ?_⟩
    · intro he
      have he' := congrArg (fun x => Jᴴ *ᵥ x) he
      simp [Matrix.mulVec_mulVec, hj, hy] at he'
    · change ((coordP s * Q) *ᵥ (J *ᵥ y)) = _
      have e := congrArg (fun z => J *ᵥ z) h
      simpa only [Matrix.mulVec_mulVec, hp, Matrix.mul_assoc, Matrix.mulVec_smul] using e
  · rintro ⟨x, hx, h⟩
    change (coordP s * Q) *ᵥ x = t • x at h
    let y := Jᴴ *ᵥ (Q *ᵥ x)
    have he : J *ᵥ y = t • x := by
      simpa only [y, Matrix.mulVec_mulVec, hp, Matrix.mul_assoc] using h
    refine ⟨y, ?_, ?_⟩
    · intro hz
      rw [hz, Matrix.mulVec_zero] at he
      exact hx ((smul_eq_zero.mp he.symm).resolve_left ht)
    · change (Jᴴ * Q * J) *ᵥ y = t • (Jᴴ *ᵥ (Q *ᵥ x))
      rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]

/-- The determinant identity also preserves the algebraic multiplicities of all nonzero
eigenvalues. -/
theorem principal_gram_det (F : Matrix ι ι ℂ) (z : ℂ) :
    let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
    (1 - z • (coordP s * (Fᴴ * coordP s * F))).det = (1 - z • (Aᴴ * A)).det := by
  dsimp only
  rw [principal_gram s F]
  simpa only [coordP, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using
    Matrix.det_one_sub_mul_comm (z • coordJ s) ((coordJ s)ᴴ * (Fᴴ * coordP s * F))

/-- A rectangular complex matrix regarded as a continuous map between Euclidean spaces. -/
def rectMap {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m := (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem rectMap_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    rectMap (A * B) = (rectMap A).comp (rectMap B) := by
  ext1 x
  change Matrix.toEuclideanLin (A*B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x)
  exact congrFun (congrArg DFunLike.coe (Matrix.toLpLin_mul_same 2 A B)) x

theorem rectMap_star {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) : rectMap Aᴴ = ContinuousLinearMap.adjoint (rectMap A) := by
  simp only [rectMap, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_toContinuousLinearMap]

private theorem rectMap_one {m : Type*} [Fintype m] [DecidableEq m] :
    rectMap (1 : Matrix m m ℂ) = 1 := by
  ext1 x
  change Matrix.toLpLin 2 2 (1 : Matrix m m ℂ) x = x
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

theorem coord_rectMap_isometry :
    ∀ x, ‖rectMap (coordJ s) x‖ = ‖x‖ := by
  apply (rectMap (coordJ s)).norm_map_iff_adjoint_comp_self.mpr
  rw [← rectMap_star, ← rectMap_mul, coordJ_star_self, rectMap_one]

theorem matrix_square_rect_eq (F : Matrix ι ι ℂ) :
    rectMap F = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) F := by
  ext1 x
  rfl

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of the actual principal matrix for a dense selector. -/
theorem principal_unitary_dense (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (hd : Fintype.card ι < 2 * s.card) :
    ‖F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)‖ = 1 := by
  let J := rectMap (coordJ s)
  let U := Unitary.linearIsometryEquiv
    ((Unitary.map (.ofClass (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)))) ⟨F,hF⟩)
  let S := LinearMap.range J.toLinearMap
  have hJ : ∀ x, ‖J x‖ = ‖x‖ := coord_rectMap_isometry s
  have hi : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    exact norm_eq_zero.mp (by rw [← hJ, hx, norm_zero])
  have hdim : Module.finrank ℂ S = s.card := by
    change Module.finrank ℂ (LinearMap.range J.toLinearMap) = _
    rw [LinearMap.finrank_range_of_inj hi, finrank_euclideanSpace, Fintype.card_coe]
  have hDJ : (ContinuousLinearMap.adjoint J).comp J = 1 :=
    (J.norm_map_iff_adjoint_comp_self).mp hJ
  have hJn : ‖J‖ ≤ 1 := by
    apply J.opNorm_le_bound zero_le_one
    exact fun x => by simpa using (hJ x).le
  have hJsn : ‖ContinuousLinearMap.adjoint J‖ ≤ 1 := by simpa using hJn
  let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
  have hA : rectMap A = (ContinuousLinearMap.adjoint J).comp ((rectMap F).comp J) := by
    change rectMap (F.submatrix _ _) = _
    rw [principal_eq s F, Matrix.mul_assoc, rectMap_mul, rectMap_mul, rectMap_star]
  rw [Matrix.cstar_norm_def, ← matrix_square_rect_eq]
  change ‖rectMap A‖ = 1
  apply le_antisymm
  · apply (rectMap A).opNorm_le_bound zero_le_one
    intro x
    rw [hA]
    change ‖(ContinuousLinearMap.adjoint J) (U (J x))‖ ≤ _
    calc
      _ ≤ ‖ContinuousLinearMap.adjoint J‖ * ‖U (J x)‖ := (ContinuousLinearMap.adjoint J).le_opNorm _
      _ ≤ 1 * ‖U (J x)‖ := mul_le_mul_of_nonneg_right hJsn (norm_nonneg _)
      _ = 1 * ‖x‖ := by rw [U.norm_map, hJ]
  · have hpos : 0 < Module.finrank ℂ (retained U S) := by
      have hh := retained_dimension U S
      rw [hdim, finrank_euclideanSpace] at hh
      omega
    obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    obtain ⟨x,hx⟩ := v.property.1
    obtain ⟨y,hy⟩ := v.property.2
    change J x = v.val at hx
    change J y = U v.val at hy
    have hxy : rectMap A x = y := by
      rw [hA]
      change (ContinuousLinearMap.adjoint J) (U (J x)) = _
      rw [hx, ← hy]
      exact congrArg (fun (f : EuclideanSpace ℂ s →L[ℂ] EuclideanSpace ℂ s) => f y) hDJ
    have heq : ‖y‖ = ‖x‖ := by rw [← hJ y, hy, U.norm_map, ← hx, hJ]
    have hx' : x ≠ 0 := by
      rintro rfl
      exact hv (Subtype.ext (by simpa using hx.symm))
    have hb := (rectMap A).le_opNorm x
    rw [hxy, heq] at hb
    exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx')).mp hb


omit [Fintype ι] in
theorem coordP_selfadjoint : (coordP s)ᴴ = coordP s := by
  simp [coordP]

theorem coordP_idempotent : coordP s * coordP s = coordP s := by
  unfold coordP
  calc
    _ = coordJ s * ((coordJ s)ᴴ * coordJ s) * (coordJ s)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [coordJ_star_self, Matrix.mul_one]

theorem conjugate_projection (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ)) :
    let Q := Fᴴ * coordP s * F
    Qᴴ = Q ∧ Q * Q = Q := by
  dsimp only
  constructor
  · simp [coordP_selfadjoint, Matrix.mul_assoc]
  · have h := Unitary.mul_star_self_of_mem hF
    change F * Fᴴ = 1 at h
    calc
      _ = Fᴴ * (coordP s * (F * Fᴴ) * coordP s) * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one, coordP_idempotent]

omit [Fintype ι] in
open scoped Matrix.Norms.L2Operator in
/-- A single retained column gives a deterministic bound for every flat matrix and nonempty set. -/
theorem principal_flat_lower (F : Matrix ι ι ℂ) (c : ℝ)
    (flat : ∀ i j, ‖F i j‖ ^ 2 = c) (hs : s.Nonempty) :
    Real.sqrt (s.card * c) ≤ ‖F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)‖ := by
  let j : s := ⟨hs.choose, hs.choose_spec⟩
  let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
  let v := EuclideanSpace.single j (1 : ℂ)
  have hc (i : s) : rectMap A v i = A i j := by
    change (A *ᵥ Pi.single j 1) i = A i j
    rw [Matrix.mulVec_single_one]
    rfl
  have hn : ‖(rectMap A) v‖ = Real.sqrt (s.card*c) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [hc, A, Matrix.submatrix_apply, flat, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  have h := (rectMap A).le_opNorm v
  rw [hn, show ‖v‖ = 1 by simp [v], mul_one] at h
  rw [Matrix.cstar_norm_def, ← matrix_square_rect_eq]
  exact h

/-- The finite cardinality condition for a fixed-density compression holds eventually. -/
theorem eventually_dense_floor {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n < 2 * ⌊ρ * n⌋₊ := by
  have hp : 0 < 2*ρ-1 := by linarith
  obtain ⟨n₀,hn⟩ := exists_nat_gt (2/(2*ρ-1))
  refine ⟨n₀, fun n hn' => ?_⟩
  have hnn : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
  have hh := (div_lt_iff₀ hp).mp (hn.trans_le hnn)
  have hh' := Nat.lt_floor_add_one (ρ * n)
  have goal : (n : ℝ) < 2 * (⌊ρ * n⌋₊ : ℝ) := by nlinarith
  exact_mod_cast goal

end Coordinates
section Fourier
variable (N : ℕ) [NeZero N]

/-- The normalized cyclic discrete Fourier matrix in the character convention of mathlib. -/
@[expose] def fourierMatrix : Matrix (ZMod N) (ZMod N) ℂ := fun i j =>
  ((Real.sqrt N : ℂ)⁻¹) * ZMod.stdAddChar (-(j * i))

theorem fourierMatrix_mulVec (f : ZMod N → ℂ) (i : ZMod N) :
    (fourierMatrix N *ᵥ f) i = (Real.sqrt N : ℂ)⁻¹ * ZMod.dft f i := by
  simp [fourierMatrix, Matrix.mulVec, dotProduct, ZMod.dft_apply, Finset.mul_sum, mul_assoc]

private theorem char_orthogonal (t : ZMod N) :
    ∑ i, ZMod.stdAddChar (t * i) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem fourierMatrix_gram : (fourierMatrix N)ᴴ * fourierMatrix N = 1 := by
  have hns : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hc : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = N := by exact_mod_cast hns
  have hnorm : (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ * (N : ℂ) = 1 := by
    rw [← mul_inv, hc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  ext a b
  rw [Matrix.mul_apply]
  have hterm (k : ZMod N) : ((fourierMatrix N)ᴴ a k) * fourierMatrix N k b =
      ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * ZMod.stdAddChar ((a-b)*k) := by
    rw [Matrix.conjTranspose_apply]
    unfold fourierMatrix
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← AddChar.map_neg_eq_conj, neg_neg]
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [hterm, ← Finset.mul_sum, char_orthogonal, sub_eq_zero, Matrix.one_apply]
  split_ifs
  · exact hnorm
  · exact mul_zero _

theorem fourierMatrix_unitary : fourierMatrix N ∈ unitary (Matrix (ZMod N) (ZMod N) ℂ) := by
  exact ⟨fourierMatrix_gram N, mul_eq_one_comm.mp (fourierMatrix_gram N)⟩

/-- The normalized Fourier operator on the cyclic Euclidean coordinate space. -/
def fourierIsometry : EuclideanSpace ℂ (ZMod N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod N) :=
  Unitary.linearIsometryEquiv
    ((Unitary.map (.ofClass (Matrix.toEuclideanCLM (n := ZMod N) (𝕜 := ℂ))))
      ⟨_, fourierMatrix_unitary N⟩)


theorem fourierMatrix_flat (i j : ZMod N) : ‖fourierMatrix N i j‖ ^ 2 = (N : ℝ)⁻¹ := by
  simp only [fourierMatrix, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), AddChar.norm_apply, mul_one, inv_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

open scoped Matrix.Norms.L2Operator in
/-- Every dense principal normalized Fourier submatrix has norm exactly one, at every order. -/
theorem fourier_principal_dense (s : Finset (ZMod N)) (hd : N < 2 * s.card) :
    ‖(fourierMatrix N).submatrix (Subtype.val : s → ZMod N) (Subtype.val : s → ZMod N)‖ = 1 :=
  principal_unitary_dense s _ (fourierMatrix_unitary N) (by simpa only [ZMod.card] using hd)

open scoped Matrix.Norms.L2Operator in
theorem fourier_principal_lower (s : Finset (ZMod N)) (hs : s.Nonempty) :
    Real.sqrt ((s.card : ℝ) / N) ≤
      ‖(fourierMatrix N).submatrix (Subtype.val : s → ZMod N) (Subtype.val : s → ZMod N)‖ := by
  simpa only [div_eq_mul_inv] using principal_flat_lower s _ _ (fourierMatrix_flat N) hs

open scoped Matrix.Norms.L2Operator in
/-- Above half density the fixed-size Fourier norm equals one for every possible draw eventually. -/
theorem fourier_fixed_size_dense {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ s : Finset (ZMod n), s.card = ⌊ρ * n⌋₊ →
      ‖(fourierMatrix n).submatrix (Subtype.val : s → ZMod n) (Subtype.val : s → ZMod n)‖ = 1 := by
  obtain ⟨n₀,hn⟩ := eventually_dense_floor hρ
  exact ⟨n₀, fun n _ hh s hs => fourier_principal_dense n s (hs ▸ hn n hh)⟩

end Fourier
open scoped Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

/-- Uniform counting measure on subsets of exactly k elements, using the full finite σ-algebra. -/
def fixedSizeLaw (ι : Type*) (k : ℕ) : @Measure (Finset ι) ⊤ :=
  @uniformOn (Finset ι) ⊤ {s | s.card = k}

theorem fourier_dense_uniform_probability (N : ℕ) [NeZero N] (k : ℕ)
    (hd : N < 2 * k) (hk : k ≤ N) :
    fixedSizeLaw (ZMod N) k {s | ‖(fourierMatrix N).submatrix
      (Subtype.val : s → ZMod N) (Subtype.val : s → ZMod N)‖ = 1} = 1 := by
  let : MeasurableSpace (Finset (ZMod N)) := ⊤
  have : MeasurableSingletonClass (Finset (ZMod N)) := ⟨fun _ => trivial⟩
  apply uniformOn_eq_one_of (Set.toFinite _)
  · obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (ZMod N))) (n :=
        k) (by simpa only [Finset.card_univ, ZMod.card] using hk)
    exact ⟨s,hs⟩
  · intro s hs
    exact fourier_principal_dense N s (hs ▸ hd)

theorem fourier_fixed_size_uniform_probability {ρ : ℝ} (hρ : 1 / 2 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      fixedSizeLaw (ZMod n) ⌊ρ * n⌋₊ {s | ‖(fourierMatrix n).submatrix
        (Subtype.val : s → ZMod n) (Subtype.val : s → ZMod n)‖ = 1} = 1 := by
  obtain ⟨n₀,hn⟩ := eventually_dense_floor hρ
  refine ⟨n₀, fun n _ h => fourier_dense_uniform_probability n _ (hn n h) ?_⟩
  apply Nat.floor_le_of_le
  exact (mul_le_mul_of_nonneg_right hρ₁ (Nat.cast_nonneg n)).trans_eq (one_mul _)

section Boundary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem rect_coordJ_adj_le (s : Finset ι) (x : EuclideanSpace ℂ ι) :
    ‖rectMap (coordJ s)ᴴ x‖ ≤ ‖x‖ := by
  rw [rectMap_star]
  have hj : ‖rectMap (coordJ s)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul, coord_rectMap_isometry]
  have hj' : ‖ContinuousLinearMap.adjoint (rectMap (coordJ s))‖ ≤ 1 := by simpa using hj
  exact ((ContinuousLinearMap.adjoint (rectMap (coordJ s))).le_opNorm x).trans
    (by simpa using mul_le_mul_of_nonneg_right hj' (norm_nonneg x))

/-- The ambient diagonal mask is literal extension by zero on the selected coordinates. -/
theorem rect_coordP_apply (s : Finset ι) (x : EuclideanSpace ℂ ι) (i : ι) :
    (rectMap (coordP s) x) i = if i ∈ s then x i else 0 := by
  change ((coordP s) *ᵥ x.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, coordP_apply]
  by_cases hi : i ∈ s
  · simp [hi, ite_mul]
  · simp [hi]

private theorem coord_mask_defect (T : Finset ι) (j : T) (x : EuclideanSpace ℂ ι)
    (hx : ∀ i ∉ T, x i = 0) :
    x - rectMap (coordP (T.erase j)) x = EuclideanSpace.single (j : ι) (x j) := by
  ext i
  by_cases hi : i = (j : ι)
  · subst i
    simp [rect_coordP_apply]
  · by_cases hm : i ∈ T <;> simp [hi, hm, rect_coordP_apply, hx]

/-- Removing one index from a dense selector loses at most the sum of the two deleted
amplitudes of any unit input vector whose image also has support in the original selector. -/
theorem erase_principal_lower (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (T : Finset ι) (j : T) (x : EuclideanSpace ℂ ι) (hn : ‖x‖ = 1)
    (hx : ∀ i ∉ T, x i = 0) (hy : ∀ i ∉ T, rectMap F x i = 0) :
    let s := T.erase (j : ι)
    1 - ‖x j‖ - ‖rectMap F x j‖ ≤
      ‖F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)‖ := by
  let s := T.erase (j : ι)
  let L := rectMap F
  let P := rectMap (coordP s)
  let J := rectMap (coordJ s)
  let R := rectMap (coordJ s)ᴴ
  let A := F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)
  have hL (v) : ‖L v‖ = ‖v‖ := by
    let U := Unitary.linearIsometryEquiv
      ((Unitary.map (.ofClass (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)))) ⟨F,hF⟩)
    exact U.norm_map v
  have hPR : P = J.comp R := rectMap_mul _ _
  have hRA : rectMap A = R.comp (L.comp J) := by
    change rectMap (F.submatrix _ _) = _
    rw [principal_eq s F, Matrix.mul_assoc, rectMap_mul, rectMap_mul]
  have hRx : ‖R x‖ ≤ 1 := (rect_coordJ_adj_le s x).trans_eq hn
  have hdy : ‖L x - P (L x)‖ = ‖(L x) j‖ := by
    rw [show L x - P (L x) = _ from coord_mask_defect T j (L x) hy, PiLp.norm_single]
  have hdx : ‖x - P x‖ = ‖x j‖ := by
    rw [show x - P x = _ from coord_mask_defect T j x hx, PiLp.norm_single]
  have hPnorm (v) : ‖P v‖ = ‖R v‖ := by
    rw [hPR]; exact coord_rectMap_isometry s (R v)
  have hb : ‖P (L (P x))‖ ≤ ‖rectMap A‖ := by
    rw [hPnorm, hPR]
    change ‖R (L (J (R x)))‖ ≤ _
    rw [← show rectMap A (R x) = R (L (J (R x))) by rw [hRA]; rfl]
    exact ((rectMap A).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hRx)
  have h1 := norm_sub_norm_le (L x) (P (L x))
  have h2 := norm_sub_norm_le (P (L x)) (P (L (P x)))
  rw [hL, hn, hdy] at h1
  have hdiff : ‖P (L x) - P (L (P x))‖ ≤ ‖x j‖ := by
    rw [← map_sub, ← map_sub, hPnorm]
    exact (rect_coordJ_adj_le s _).trans (le_of_eq ((hL _).trans hdx))
  change 1 - ‖x j‖ - ‖(L x) j‖ ≤ ‖A‖
  rw [Matrix.cstar_norm_def, ← matrix_square_rect_eq]
  linarith
/-- A dense selector contains a unit input whose unitary image also has support there. -/
theorem dense_supported_vector (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (T : Finset ι) (hd : Fintype.card ι < 2 * T.card) :
    ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ (∀ i ∉ T, x i = 0) ∧
      (∀ i ∉ T, rectMap F x i = 0) := by
  let J := rectMap (coordJ T)
  let U := Unitary.linearIsometryEquiv
    ((Unitary.map (.ofClass (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)))) ⟨F,hF⟩)
  let S := LinearMap.range J.toLinearMap
  have hJ : ∀ x, ‖J x‖ = ‖x‖ := coord_rectMap_isometry T
  have hi : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    exact norm_eq_zero.mp (by rw [← hJ, hx, norm_zero])
  have hpos : 0 < Module.finrank ℂ (retained U S) := by
    have hh := retained_dimension U S
    change _ ≤ Module.finrank ℂ (retained U S) at hh
    have hdim : Module.finrank ℂ S = T.card := by
      rw [show S = LinearMap.range J.toLinearMap from rfl, LinearMap.finrank_range_of_inj hi,
        finrank_euclideanSpace, Fintype.card_coe]
    rw [hdim, finrank_euclideanSpace] at hh
    omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  let x : EuclideanSpace ℂ ι := ((‖v.val‖ : ℂ)⁻¹) • v.val
  have hvn : ‖x‖ = 1 := by
    simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  have hx : x ∈ retained U S := (retained U S).smul_mem _ v.property
  have hs (w : EuclideanSpace ℂ ι) (hw : w ∈ S) (i : ι) (hi : i ∉ T) : w i = 0 := by
    obtain ⟨z,hz⟩ := hw
    change J z = w at hz
    have hP : rectMap (coordP T) w = w := by
      rw [← hz]
      have hmat : coordP T * coordJ T = coordJ T := by
        rw [coordP, Matrix.mul_assoc, coordJ_star_self, Matrix.mul_one]
      have hh := congrArg (fun m : Matrix ι T ℂ => rectMap m z) hmat
      simpa only [rectMap_mul, ContinuousLinearMap.comp_apply] using hh
    rw [← hP, rect_coordP_apply, ite_eq_right hi]
  exact ⟨x,hvn,hs x hx.1,hs (U x) hx.2⟩

/-- Conditional counting bound for the erasures of one dense selector at every threshold. -/
theorem dense_bad_erasures (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (T : Finset ι) (hd : Fintype.card ι < 2 * T.card) (ε : ℝ) (hε : 0 < ε) :
    let bad := fun j : T => let s := T.erase (j : ι)
      ‖F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)‖ < 1 - ε
    (∑ j : T, if bad j then ε ^ 2 else 0) ≤ 4 := by
  classical
  dsimp only
  obtain ⟨x,hn,hx,hy⟩ := dense_supported_vector F hF T hd
  let y := rectMap F x
  have hyn : ‖y‖ = 1 := by
    let U := Unitary.linearIsometryEquiv
      ((Unitary.map (.ofClass (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)))) ⟨F,hF⟩)
    exact (U.norm_map x).trans hn
  have bound (j : T) :
      (if ‖F.submatrix (Subtype.val : T.erase j.val → ι) (Subtype.val : T.erase j.val → ι)‖ < 1 - ε
        then ε ^ 2 else 0) ≤ 2 * (‖x j‖ ^ 2 + ‖y j‖ ^ 2) := by
    split_ifs with h
    · have he := erase_principal_lower F hF T j x hn hx hy
      dsimp only at he
      change 1 - ‖x j‖ - ‖y j‖ ≤ _ at he
      have hle : ε ≤ ‖x j‖+‖y j‖ := by linarith
      have hh := sq_le_sq' (by linarith [norm_nonneg (x j), norm_nonneg (y j)] : - (‖x j‖+‖y j‖) ≤
        ε) hle
      nlinarith [sq_nonneg (‖x j‖-‖y j‖)]
    · positivity
  have hs (v : EuclideanSpace ℂ ι) (h : ‖v‖ = 1) :
      (∑ j : T, ‖v j‖^2) ≤ 1 := by
    rw [Finset.sum_coe_sort T (fun i : ι => ‖v i‖^2)]
    have he := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) v
    rw [h, one_pow] at he
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (by intros; positivity)
  calc
    _ ≤ ∑ j : T, 2 * (‖x j‖ ^ 2 + ‖y j‖ ^ 2) := Finset.sum_le_sum fun j _ => bound j
    _ = 2 * ((∑ j : T, ‖x j‖^2) + ∑ j : T, ‖y j‖^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 := by linarith [hs x hn, hs y hyn]

end Boundary

end RandomDenseCompression

end

end Papers.fourier_ten_percent
