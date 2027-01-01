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

public import Papers.HeineShephard.Five.GridMajorants
public import Papers.HeineShephard.Five.GridInequalities
public import Papers.HeineShephard.Five.MatrixLevels

/-!
# The effective coefficient-only system of Theorem 2(ii)

For each n and d a computable function takes s to the full list of
homogeneous rational quadratics for the manuscript's E* at level s.
A row encodes the constant and the ordered matrix coefficients.
The code is unchanged by varying the point to be tested.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials RationalHulls MixedVolume Represented

namespace GridAlgorithm

variable {n d k : ℕ}

open MvPolynomial CoefficientCoding CoeffSpace

/-- Number the matrix entries once, independently of the level. -/
def numbering (n d : ℕ) :
    Fin (Fintype.card (MultiIndex n d × MultiIndex n d)) ≃
      MultiIndex n d × MultiIndex n d :=
  (Fintype.equivFin _).symm

/-- One complete matrix test, with k indexed from zero. -/
def matrixStep (n d k : ℕ) : List EffectiveElimination.Inequality :=
  rows (coordinateEquiv n d) (numbering n d) (k + 1) (kept n d k)

theorem matrixStep_effective (n d : ℕ) : Effective (matrixStep n d) := by
  have hs := (Primitive.id (α := ℕ)).nat_add (Primitive.const 1)
  have he := (rows_primitive (coordinateEquiv n d) (numbering n d)).effective.comp
    (hs.effective.pair (kept_effective n d))
  exact he.of_eq fun _ => rfl

/-- All tests through level s in a single list. -/
def matrixSystems (n d s : ℕ) : List EffectiveElimination.Inequality :=
  (List.range s).flatMap (matrixStep n d)

theorem matrixSystems_effective (n d : ℕ) : Effective (matrixSystems n d) := by
  have hs := (matrixStep_effective n d).comp (Effective.snd (α := ℕ) (β := ℕ))
  have hl := Effective.list_map (Effective.list_range Effective.id) hs
  have hf : Primitive (List.flatten : List (List EffectiveElimination.Inequality) →
      List EffectiveElimination.Inequality) := by
    exact (Primitive.list_flatMap Primitive.id Primitive.snd).of_eq fun _ => by simp
  exact (hf.effective.comp hl).of_eq fun _ => by simp [matrixSystems, List.flatMap_def]

theorem matrixSystems_correct (hn : 0 < n) (d s : ℕ) (x : Coefficients n d) :
    x ∈ matrixLevel n d s ↔ InSimplex x ∧ ∀ p ∈ matrixSystems n d s,
      0 ≤ eval₂ (algebraMap ℚ ℝ) x (quadratic (numbering n d) p) := by
  let : Nonempty (MultiIndex n d) := ⟨Approximation.pureIndex d ⟨0, hn⟩⟩
  apply and_congr_right
  intro hx
  simp only [matrixSystems, List.forall_mem_flatMap, List.mem_range]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  exact (rows_spec (coordinateEquiv n d) (numbering n d) _ (kept_spec n d k) x hx.2).symm

/-- Theorem 2(ii), for the matrix construction of §5.4. -/
theorem effective_matrix_tests (hn : 0 < n) (d : ℕ) :
    Effective (matrixSystems n d) ∧
    (∀ p, (quadratic (numbering n d) p).IsHomogeneous 2) ∧
    ∀ s x, x ∈ matrixLevel n d s ↔ InSimplex x ∧ ∀ p ∈ matrixSystems n d s,
      0 ≤ eval₂ (algebraMap ℚ ℝ) x (quadratic (numbering n d) p) :=
  ⟨matrixSystems_effective n d, quadratic_homogeneous _, matrixSystems_correct hn d⟩

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
