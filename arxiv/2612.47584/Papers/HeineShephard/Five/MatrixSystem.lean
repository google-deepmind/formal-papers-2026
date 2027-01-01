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

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.HeineShephard.Five.MatrixBound
public import Papers.HeineShephard.VolumePolynomial.RationalPolytopeRepresentation

/-!
# Rational halfspaces for the matrix construction

Flatten the matrix coordinates, apply the rational Fourier–Motzkin
eliminator to the generating vertices and substitute `M = c cᵀ`.
Multiplying each constant term by the square of the coordinate sum
makes the resulting quadratic homogeneous.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials RationalElimination MvPolynomial

variable {ι : Type} [Fintype ι] {r : ℕ}

/-- Number the entries of a matrix using the prescribed bijection. -/
def flatten (e : Fin r ≃ ι × ι) : (ι → ι → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun M i := M (e i).1 (e i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem flatten_injective (e : Fin r ≃ ι × ι) : Function.Injective (flatten e) := by
  intro M N he
  funext i j
  simpa [flatten] using congrFun he (e.symm (i, j))

/-- Homogenize an affine inequality after substituting the outer product. -/
def substitute (e : Fin r ≃ ι × ι) (p : Inequality r) : MvPolynomial ι ℚ :=
  C p.bound * (∑ i, X i) ^ 2 -
    ∑ i, C (p.coefficient i) * (X (e i).1 * X (e i).2)

theorem homogeneous_substitute (e : Fin r ≃ ι × ι) (p : Inequality r) :
    (substitute e p).IsHomogeneous 2 := by
  have hs : (∑ i : ι, (X i : MvPolynomial ι ℚ)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X _ i)
  apply IsHomogeneous.sub
  · exact (hs.pow 2).C_mul _
  apply IsHomogeneous.sum
  intro i _
  exact ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _)).C_mul _

theorem eval_substitute (e : Fin r ≃ ι × ι) (p : Inequality r) {x : ι → ℝ}
    (hx : ∑ i, x i = 1) :
    p.Holds (flatten e (outer x x)) ↔ 0 ≤ eval₂ (algebraMap ℚ ℝ) x (substitute e p) := by
  change _ ↔ 0 ≤ eval₂Hom (algebraMap ℚ ℝ) x _
  simp [substitute, hx, Inequality.Holds, Inequality.value, flatten, outer]

/-- Every matrix hull of a finite rational generating set yields a finite
list of homogeneous quadratic inequalities on the sum-one hyperplane. -/
theorem finite_quadratics {V : Set (ι → ι → ℝ)} (hf : V.Finite)
    (hr : ∀ M ∈ V, ∀ i j, M i j ∈ rationalScalars) :
    ∃ Q : List (MvPolynomial ι ℚ), (∀ p ∈ Q, p.IsHomogeneous 2) ∧
      ∀ x : ι → ℝ, (∑ i, x i) = 1 → (outer x x ∈ convexHull ℝ V ↔
        ∀ p ∈ Q, 0 ≤ eval₂ (algebraMap ℚ ℝ) x p) := by
  classical
  let := hf.fintype
  let e := (Fintype.equivFin (ι × ι)).symm
  let f := (Fintype.equivFin V).symm
  have hv (t : Fin (Fintype.card V)) (i : Fin (Fintype.card (ι × ι))) :
      ∃ q : ℚ, (q : ℝ) = flatten e (f t) i := by
    obtain ⟨q, hq⟩ := hr _ (f t).property (e i).1 (e i).2
    exact ⟨q, hq⟩
  choose v he using hv
  have himg : Set.range (fun t => fun i => (v t i : ℝ)) = flatten e '' V := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (f t).property, (funext (he t)).symm⟩
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨t, ht⟩ := f.surjective ⟨M, hM⟩
      exact ⟨t, (funext (he t)).trans (by rw [ht])⟩
  refine ⟨(hullHalfspaces v).map (substitute e), ?_, fun x hx => ?_⟩
  · rw [List.forall_mem_map]
    exact fun p _ => homogeneous_substitute e p
  rw [List.forall_mem_map]
  simp_rw [← eval_substitute e _ hx]
  change _ ↔ Satisfies (hullHalfspaces v) (flatten e (outer x x))
  rw [hullHalfspaces_correct, himg, ← (flatten e).image_convexHull]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ => (flatten_injective e heq) ▸ h⟩

/-- Rationality and finiteness of the majorants pass through the cutting
step and the ordered outer products. -/
theorem matrix_system [Nonempty ι] {G : Set (ι → ℝ)} (s : ℕ) (hG : G.Finite)
    (hr : ∀ g ∈ G, ∀ i, g i ∈ rationalScalars) :
    ∃ Q : List (MvPolynomial ι ℚ), (∀ p ∈ Q, p.IsHomogeneous 2) ∧
      ∀ x : ι → ℝ, (∑ i, x i) = 1 → (outer x x ∈ matrixHull (pieces G s) ↔
        ∀ p ∈ Q, 0 ≤ eval₂ (algebraMap ℚ ℝ) x p) := by
  unfold matrixHull
  apply finite_quadratics
  · refine ((pieces_finite hG s).biUnion fun S hs =>
      (piece_finite hs).image2 outer (piece_finite hs)).subset ?_
    rintro _ ⟨S, hS, v, hv, w, hw, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨S, hS, v, hv, w, hw, rfl⟩
  · rintro _ ⟨S, hS, v, hv, w, hw, rfl⟩ i j
    exact rationalScalars.mul_mem (piece_rational hr hS hv i) (piece_rational hr hS hw j)

end Papers.HeineShephard.Comparison
end
