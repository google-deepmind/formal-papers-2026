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

public import Papers.HeineShephard.Five.GridProducts
public import Papers.HeineShephard.Five.MatrixSystem

/-!
# The rational inequalities of the matrix hull

The rational Fourier–Motzkin program reads the rows of the generating
matrix in an arbitrary fixed order. The proof identifies its actual
output with the homogeneous polynomials appearing in the test.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials MixedVolume Represented

namespace GridAlgorithm

variable {ι : Type} [Fintype ι] {m : ℕ}

open MvPolynomial
variable {r : ℕ} (e : ι ≃ Fin m) (b : Fin r ≃ ι × ι)

/-- Reassemble a row with r coefficients from the output of the eliminator. -/
def row (r : ℕ) (p : EffectiveElimination.Inequality) : RationalElimination.Inequality r :=
  ⟨fun i => EffectiveElimination.coefficient p i.val, p.2⟩

theorem row_pack (p : RationalElimination.Inequality r) :
    row r (EliminationCorrectness.pack p) = p := by
  simp [row]
  rfl

/-- Homogenize and substitute the outer product in a row of the matrix test. -/
def quadratic (p : EffectiveElimination.Inequality) : MvPolynomial ι ℚ := substitute b (row r p)

theorem quadratic_homogeneous (p : EffectiveElimination.Inequality) :
    (quadratic b p).IsHomogeneous 2 := homogeneous_substitute b _

theorem elimination (L : List (Fin r → ℚ)) (x : ι → ℝ) (hx : ∑ i, x i = 1) :
    (∀ p ∈ EffectiveElimination.hullHalfspaces r L,
      0 ≤ eval₂ (algebraMap ℚ ℝ) x (quadratic b p)) ↔
      flatten b (outer x x) ∈ convexHull ℝ (RationalHulls.vertices L) := by
  rw [EliminationCorrectness.hullHalfspaces_pack, List.forall_mem_map]
  simp only [quadratic, row_pack, ← eval_substitute b _ hx]
  rw [RationalHulls.vertices_eq_range]
  exact RationalElimination.hullHalfspaces_correct L.get _

variable [DecidableEq ι]

/-- Rows at a single level before homogenization. -/
def rows (s : ℕ) (G : List (Fin m → ℚ)) : List EffectiveElimination.Inequality :=
  EffectiveElimination.hullHalfspaces r (matrixGenerators e b s G)

theorem rows_primitive :
    Primitive (fun p : ℕ × List (Fin m → ℚ) => rows e b p.1 p.2) := by
  have h := (EffectiveElimination.hullHalfspaces_primitive r).comp (matrixGenerators_primitive e b)
  exact h.of_eq fun _ => rfl

theorem rows_spec [Nonempty ι] (s : ℕ) {G : List (Fin m → ℚ)} {B : Set (ι → ℝ)}
    (h : values e '' {g | g ∈ G} = B) (x : ι → ℝ) (hx : ∑ i, x i = 1) :
    (∀ p ∈ rows e b s G, 0 ≤ eval₂ (algebraMap ℚ ℝ) x (quadratic b p)) ↔
      outer x x ∈ matrixHull (pieces B s) := by
  have hi : RationalHulls.vertices (matrixGenerators e b s G) = flatten b ''
      {M | ∃ S ∈ pieces B s, ∃ v ∈ S, ∃ w ∈ S, M = outer v w} := by
    rw [matrixGenerators_spec e b s h]
    ext t
    constructor
    · rintro ⟨S, hS, v, hv, w, hw, rfl⟩
      exact ⟨_, ⟨S, hS, v, hv, w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨S, hS, v, hv, w, hw, rfl⟩, rfl⟩
      exact ⟨S, hS, v, hv, w, hw, rfl⟩
  rw [rows, elimination b _ _ hx, hi, ← (flatten b).image_convexHull]
  exact ⟨fun ⟨_, hM, he⟩ => (flatten_injective b he) ▸ hM, fun hM => ⟨_, hM, rfl⟩⟩

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
