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

public import Papers.HeineShephard.Five.MatrixBound
public import Papers.HeineShephard.Five.Enumerate

/-!
# Listing the vertices of each piece

The index type of the simplex is kept abstract. Only the data
communicated to the algorithm use a fixed numbering of its coordinates.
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

/-- A pair of rational endpoints in each coordinate. -/
abbrev Limits (m : ℕ) := (Fin m → ℚ) × (Fin m → ℚ)

/-- Return to real coordinates in the given indexing. -/
def values (e : ι ≃ Fin m) (x : Fin m → ℚ) (i : ι) := (x (e i) : ℝ)

/-- The rational pivot candidate in the numbering used by the algorithm. -/
def trial (e : ι ≃ Fin m) (p : ι × (ι → Bool)) (b : Limits m) (i : Fin m) :=
  candidate (b.1 ∘ e) (b.2 ∘ e) p (e.symm i)

theorem trial_primitive (e : ι ≃ Fin m) (p : ι × (ι → Bool)) :
    Primitive (trial e p) := by
  classical
  have ha (j : ι) : Primitive (fun b : Limits m => if p.2 j then b.2 (e j) else b.1 (e j)) := by
    cases h : p.2 j
    · simpa only [h, Bool.false_eq_true, ite_false] using
        (Primitive.fin_app.comp ((Primitive.fst (α := Fin m → ℚ) (β := Fin m → ℚ)).pair
          (Primitive.const (e j))))
    · simpa only [h, ite_true] using
        (Primitive.fin_app.comp ((Primitive.snd (α := Fin m → ℚ) (β := Fin m → ℚ)).pair
          (Primitive.const (e j))))
  apply Primitive.fin_function
  intro i
  by_cases hi : e.symm i = p.1
  · have hs := Primitive.finset_sum (Finset.univ.erase p.1)
      (fun j _ => ha j)
    exact ((Primitive.const 1).sub hs).of_eq (fun b => by simp [trial, candidate, hi])
  exact (ha (e.symm i)).of_eq (fun b => by simp [trial, candidate, hi])

theorem values_trial (e : ι ≃ Fin m) (p : ι × (ι → Bool)) (b : Limits m) :
    values e (trial e p b) = candidate (values e b.1) (values e b.2) p := by
  classical
  ext i
  simp [values, trial, candidate, apply_ite (Rat.cast : ℚ → ℝ)]

/-- Check the bounds. The choice of the pivot already ensures total mass one. -/
def fits (b : Limits m) (x : Fin m → ℚ) : Prop := ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i

private theorem fits_primitive (m : ℕ) :
    PrimitivePred (fun p : Limits m × (Fin m → ℚ) => fits p.1 p.2) := by
  apply primitive_forall
  intro i
  have hl := Primitive.fin_app.comp (((Primitive.fst (α := Fin m → ℚ) (β := Fin m → ℚ)).comp
    (Primitive.fst (α := Limits m) (β := Fin m → ℚ))).pair (Primitive.const i))
  have hu := Primitive.fin_app.comp (((Primitive.snd (α := Fin m → ℚ) (β := Fin m → ℚ)).comp
    (Primitive.fst (α := Limits m) (β := Fin m → ℚ))).pair (Primitive.const i))
  have hx := Primitive.fin_app.comp ((Primitive.snd (α := Limits m) (β := Fin m → ℚ)).pair
    (Primitive.const i))
  exact (PrimitivePred.le hl hx).and (PrimitivePred.le hx hu)

variable [DecidableEq ι]

/-- Vertices of the clipped box, with harmless repetitions allowed. -/
def sliceVertices (e : ι ≃ Fin m) (b : Limits m) : List (Fin m → ℚ) :=
  ((Finset.univ : Finset (ι × (ι → Bool))).toList.flatMap
    (fun p => [trial e p b])).filter (fun x => ∀ i, b.1 i ≤ x i ∧ x i ≤ b.2 i)

theorem sliceVertices_primitive (e : ι ≃ Fin m) : Primitive (sliceVertices e) := by
  have h := primitive_family (Finset.univ : Finset (ι × (ι → Bool))).toList
    (f := fun b p => [trial e p b])
    (fun p => (trial_primitive e p).list_cons (Primitive.const []))
  exact Primitive.list_filter (p := fun p : Limits m × (Fin m → ℚ) =>
    ∀ i, p.1.1 i ≤ p.2 i ∧ p.2 i ≤ p.1.2 i) h (fits_primitive m)

omit [DecidableEq ι] in
private theorem candidate_sum (l u : ι → ℝ) (p : ι × (ι → Bool)) :
    ∑ i, candidate l u p i = 1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
  have he : ∀ i ∈ Finset.univ.erase p.1, candidate l u p i =
      if p.2 i then u i else l i := by
    intro i hi
    simp [candidate, (Finset.mem_erase.mp hi).1]
  rw [Finset.sum_congr rfl he]
  simp [candidate]

theorem sliceVertices_spec [Nonempty ι] (e : ι ≃ Fin m) (b : Limits m) :
    values e '' {x | x ∈ sliceVertices e b} =
      (slice (values e b.1) (values e b.2)).extremePoints ℝ := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred, sliceVertices, List.mem_filter, List.mem_flatMap,
    List.mem_singleton,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨p, rfl⟩, h⟩, rfl⟩
    rw [values_trial]
    apply extreme_of_candidate
    refine ⟨candidate_sum .., ?_⟩
    rw [← values_trial]
    exact ⟨fun i => Rat.cast_le.mpr (h (e i)).1, fun i => Rat.cast_le.mpr (h (e i)).2⟩
  · intro hy
    obtain ⟨p, rfl⟩ := candidate_of_extreme hy
    have hh := (extremePoints_subset hy).2
    rw [← values_trial] at hh
    refine ⟨_, ⟨⟨p, rfl⟩, fun i => ?_⟩, values_trial e p b⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨(Rat.cast_le (K := ℝ)).mp (hh.1 j), (Rat.cast_le (K := ℝ)).mp (hh.2 j)⟩

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
