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

public import Papers.HeineShephard.PlanarRealization.HeineForms

/-!
# Four common directions in Proposition 3.5

The columns of the coefficient matrix correspond to segments shared by all
the summands. A zero column is allowed. Keeping the generators through each
nonnegative change of basis preserves the bound on their number.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory
namespace Papers.HeineShephard.Planar

open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarCorner Plucker

variable {m n : ℕ} {B : Mat n} {C : Mat m}

/-- A mixed-area matrix obtained from at most `k + 1` common segment directions.
Zero generators and zero coefficients are allowed. -/
def SegmentDirections (B : Mat n) (k : ℕ) : Prop :=
  ∃ (u : Fin (k + 1) → Point) (V : Matrix (Fin n) (Fin (k + 1)) ℝ),
    (∀ i j, 0 ≤ V i j) ∧ B = gram (mixedMatrix (segmentBody ∘ u)) V

theorem SegmentDirections.sums {k : ℕ} (h : SegmentDirections B k) :
    ∃ (u : Fin (k + 1) → Point) (V : Matrix (Fin n) (Fin (k + 1)) ℝ), (∀ i j, 0 ≤ V i j) ∧
      mixedMatrix (fun i => ∑ j, V i j • segmentBody (u j)) = B := by
  obtain ⟨u, V, hv, rfl⟩ := h
  refine ⟨u, V, hv, ?_⟩
  ext i j
  have he := form_eq_mixedArea volume (segmentBody ∘ u) (V i) (V j) (hv i) (hv j)
  rw [form_apply] at he
  erw [mixedMatrix_apply, gram_apply, pairing_sum]
  exact he.symm

/-- A mixed-area matrix obtained from at most four common segment directions. -/
def FourDirections (B : Mat n) : Prop :=
  SegmentDirections B 3

theorem FourDirections.sums (h : FourDirections B) :
    ∃ (u : Fin 4 → Point) (V : Matrix (Fin n) (Fin 4) ℝ), (∀ i j, 0 ≤ V i j) ∧
      mixedMatrix (fun i => ∑ j, V i j • segmentBody (u j)) = B :=
  SegmentDirections.sums h

theorem FourDirections.isMixed (h : FourDirections B) : IsMixedArea B := by
  obtain ⟨u, V, _, hV⟩ := h.sums
  exact Realized.isMixed ⟨_, hV⟩

theorem FourDirections.of_gram (h : FourDirections B) (W : Fin m → Vec n)
    (hw : ∀ i j, 0 ≤ W i j) (he : ∀ i j, C i j = B.toBilin'Aux (W i) (W j)) :
    FourDirections C := by
  obtain ⟨u, V, hv, rfl⟩ := h
  let D := mixedMatrix (segmentBody ∘ u)
  refine ⟨u, Matrix.of W * V, fun i j => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw i k) (hv k j)
  · erw [show C = gram (gram D V) W from Matrix.ext he, gram_eq, gram_eq, gram_eq]
    change Matrix.of W * (V * D * Vᵀ) * (Matrix.of W)ᵀ =
      (Matrix.of W * V) * D * (Matrix.of W * V)ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem FourDirections.pullback (h : FourDirections B) (W : Fin m → Vec n)
    (hw : ∀ i j, 0 ≤ W i j) : FourDirections (gram B W) :=
  h.of_gram W hw fun _ _ => rfl

theorem FourDirections.reindex (h : FourDirections B) (φ : Fin m → Fin n) :
    FourDirections (B.submatrix φ φ) := by
  obtain ⟨u, V, hv, rfl⟩ := h
  exact ⟨u, V.submatrix φ id, fun i j => hv _ _, rfl⟩

theorem FourDirections.of_reindex (φ : Equiv.Perm (Fin n))
    (h : FourDirections (B.submatrix φ φ)) : FourDirections B := by
  simpa [Matrix.submatrix_submatrix] using h.reindex φ.symm

/-- Add a zero column to the three fixed generators of Corollary 3.4. -/
theorem ThreeForms.fourDirections (h : ThreeForms B) : FourDirections B := by
  obtain ⟨V, hv, rfl⟩ := h
  refine ⟨Fin.cons 0 generators, Matrix.of (fun i => Fin.cons 0 (V i)), ?_, ?_⟩
  · intro i j
    cases j using Fin.cases
    · exact le_rfl
    · exact hv _ _
  · ext i j
    erw [gram_apply, gram_apply, pairing_sum, pairing_sum, ← generator_mixed]
    simp [Fin.sum_univ_succ, mixedMatrix_apply]

/-- Every realization with zero diagonal can be replaced by four segments, one
per body. A polygon of area zero has the same mixed areas as a segment. -/
theorem FourDirections.of_hollow {A : Mat 4} (h : Realized A) (hz : ∀ i, A i i = 0) :
    FourDirections A := by
  obtain ⟨_, _, _, ⟨P⟩⟩ := ((mixedMatrix_iff_orderedGram (B := A) (by decide)).mp h).boundary
  obtain ⟨K, hK, rfl⟩ := P.realize
  have hp (i) := Polygon.of_rep (hK i)
  choose u hu using fun i => Probes.zero_segment (hp i)
    (show 2 * mixedMatrix K i i = 0 by rw [hz, mul_zero])
  refine ⟨u, 1, fun i j => ?_, ?_⟩
  · rw [Matrix.one_apply]
    split <;> simp
  · erw [gram_eq]
    change mixedMatrix K = 1 * mixedMatrix (segmentBody ∘ u) * (1 : Mat 4)ᵀ
    rw [one_mul, transpose_one, mul_one]
    ext i j
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    change M (K i) (K j) = M (segmentBody (u i)) (segmentBody (u j))
    rw [hu i _ (hp j), M_comm, hu j _ (polygon_seg _), M_comm]

end Papers.HeineShephard.Planar

end

end
