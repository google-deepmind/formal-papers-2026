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

public import Papers.HeineShephard.Five.GridLists
public import Papers.HeineShephard.Five.Enumerate

/-!
# Listing the rational majorants in §5.4

The mass cutoff is tested in the rational numbers. The proof of
completeness identifies the resulting list with the geometric set
of coefficient vectors, including repeated and zero polytopes.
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

open CoefficientCoding

/-- Rational vectors in the same order used for coding the membership problem. -/
abbrev Vector (n d : ℕ) := Fin (coordinateCount n d) → ℚ

/-- Read the numbered array as an ordinary real coefficient vector. -/
def read (n d : ℕ) (g : Vector n d) : Coefficients n d :=
  fun i => (g (coordinateEquiv n d i) : ℝ)

/-- The coefficient vectors for all choices of grid hulls and allowed dilations. -/
def allMajorants (n d k : ℕ) : List (Vector n d) :=
  (Finset.univ : Finset (Dilations n d)).toList.flatMap fun v =>
    (candidateTuples n d 1 k).map fun L i => coefficient v k L ((coordinateEquiv n d).symm i)

theorem allMajorants_effective (n d : ℕ) : Effective (allMajorants n d) := by
  have hc : Primitive (candidateTuples n d 1) :=
    (EffectiveGrids.candidateTuples_primitive n d 1).of_eq
      (fun k => GridCorrectness.candidateTuples_eq n d 1 k)
  unfold allMajorants
  apply effective_family
  intro v
  have hv := Effective.fin_function (fun i =>
    coefficient_effective v ((coordinateEquiv n d).symm i))
  exact (Effective.list_map hc.effective hv).of_eq (fun _ => rfl)

/-- Apply the exact coefficient-sum test before subdivision. -/
def trim (d : ℕ) {m : ℕ} (p : ℕ × List (Fin m → ℚ)) : List (Fin m → ℚ) :=
  p.2.filter fun x => (∑ i, x i) ≤ (1 + (8 * (d : ℚ) ^ 2) / (p.1 + 1)) ^ d

theorem trim_primitive (d m : ℕ) : Primitive (@trim d m) := by
  let A := ℕ × List (Fin m → ℚ)
  have hk := ((Primitive.fst (α := ℕ) (β := List (Fin m → ℚ))).comp
    (Primitive.fst (α := A) (β := Fin m → ℚ))).nat.add (Primitive.const 1)
  have hs := Primitive.finite_sum fun i : Fin m =>
    Primitive.fin_app.comp ((Primitive.snd (α := A) (β := Fin m → ℚ)).pair (Primitive.const i))
  have ht := ((Primitive.const 1).add
    ((Primitive.const (8 * (d : ℚ) ^ 2)).div hk)).pow_nat (Primitive.const d)
  exact (Primitive.list_filter Primitive.snd (PrimitivePred.le hs ht)).of_eq fun _ => rfl

/-- The list of majorants at level k+1. -/
def kept (n d k : ℕ) : List (Vector n d) := trim d (k, allMajorants n d k)

theorem kept_effective (n d : ℕ) : Effective (kept n d) := by
  have h := (trim_primitive d (coordinateCount n d)).effective.comp
    (Effective.id.pair (allMajorants_effective n d))
  exact h.of_eq fun _ => rfl

private theorem sum_test (g : Vector n d) :
    (∑ i, g i) ≤ (1 + (8 * (d : ℚ) ^ 2) / (k + 1)) ^ d ↔
      (∑ i, read n d g i) ≤ (1 + 8 * (d : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ)) ^ d := by
  unfold read
  rw [Equiv.sum_comp (coordinateEquiv n d) (fun i => (g i : ℝ)), ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem kept_spec (n d k : ℕ) :
    read n d '' {g | g ∈ kept n d k} = majorants n d (k + 1) := by
  ext c
  simp only [Set.mem_image, Set.mem_ofPred, kept, trim, List.mem_filter, decide_eq_true_eq,
    allMajorants, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map, majorants, Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨g, ⟨⟨v, L, hL, rfl⟩, h⟩, rfl⟩
    obtain ⟨a, ha⟩ := realizes_list v hL
    refine ⟨⟨a, ?_⟩, (sum_test _).mp h⟩
    funext α
    simp [read, ha]
  · rintro ⟨⟨a, rfl⟩, h⟩
    obtain ⟨v, L, hL, he⟩ := realizes_choice a
    let g : Vector n d := fun i => coefficient v k L ((coordinateEquiv n d).symm i)
    have hg : read n d g = coefficientMap a.tuple := by ext; simp [read, g, he]
    exact ⟨g, ⟨⟨v, L, hL, rfl⟩, (sum_test _).mpr (by rw [hg]; exact h)⟩, hg⟩

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
