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

public import Papers.HeineShephard.Five.IntegralCone

/-!
# Extracting an integer sublist with the same real span

The integer determinant test decides real linear independence.
Greedy extraction preserves the span without changing the entries.
-/

@[expose] public section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Matrix

namespace IntegralCone

variable {ι : Type} [Fintype ι]

/-- View each integer coordinate as a real number. -/
noncomputable def toReal (v : ι → ℤ) := fun i => (v i : ℝ)

/-- Test independence by computing the integral Gram determinant. -/
def independent (L : List (ι → ℤ)) : Bool :=
  let M := Matrix.of (fun i (j : Fin L.length) => L.get j i)
  decide ((Mᵀ * M).det ≠ 0)

theorem independent_iff (L : List (ι → ℤ)) :
    independent L ↔ LinearIndependent ℝ (toReal ∘ L.get) := by
  let M := Matrix.of (fun i (j : Fin L.length) => L.get j i)
  let A := realMatrix M
  have he : (((Mᵀ * M).det : ℤ) : ℝ) = (Aᵀ * A).det := by
    change Int.castRingHom ℝ (Mᵀ * M).det = _
    rw [RingHom.map_det]
    change ((Mᵀ * M).map (Int.castRingHom ℝ)).det = _
    rw [Matrix.map_mul]
    rfl
  change decide ((Mᵀ * M).det ≠ 0) ↔ _
  rw [decide_eq_true_eq, ← Int.cast_ne_zero (α := ℝ), he,
    ← Matrix.toMatrix'_mulVecLin (Aᵀ * A), LinearMap.det_toMatrix', Ne,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, ker_mulVecLin_transpose_mul_self,
    LinearMap.ker_eq_bot]
  exact Matrix.mulVec_injective_iff (M := A)

/-- Retain a column only when it increases the span of the retained suffix. -/
def extract : List (ι → ℤ) → List (ι → ℤ)
  | [] => []
  | v :: L =>
    let B := extract L
    if independent (v :: B) then v :: B else B

omit [Fintype ι] in
private theorem cons_columns (v : ι → ℤ) (L : List (ι → ℤ)) :
    toReal ∘ (v :: L).get = Fin.cons (toReal v) (toReal ∘ L.get) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]
    rfl
  · rw [Fin.cons_succ]
    rfl

theorem extract_independent (L : List (ι → ℤ)) :
    LinearIndependent ℝ (toReal ∘ (extract L).get) := by
  induction L with
  | nil =>
    rw [extract]
    let _ : IsEmpty (Fin ([] : List (ι → ℤ)).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact linearIndependent_empty_type
  | cons v L ih =>
    rw [extract]
    dsimp only
    by_cases h : independent (v :: extract L)
    · rw [ite_eq_left h]
      exact (independent_iff _).mp h
    · rw [ite_eq_right h]
      exact ih

theorem extract_length (L : List (ι → ℤ)) : (extract L).length ≤ Fintype.card ι := by
  simpa only [Fintype.card_fin, finrank_pi] using (extract_independent L).fintype_card_le_finrank

theorem mem_of_mem_extract {L : List (ι → ℤ)} {x : ι → ℤ} (h : x ∈ extract L) : x ∈ L := by
  induction L with
  | nil => exact h
  | cons v L ih =>
    rw [extract] at h
    dsimp only at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
    · exact List.mem_cons_of_mem _ (ih h)

theorem extract_span {L : List (ι → ℤ)} {x : ι → ℤ} (hx : x ∈ L) :
    toReal x ∈ Submodule.span ℝ (range (toReal ∘ (extract L).get)) := by
  induction L with
  | nil => simp at hx
  | cons v L ih =>
    rw [extract]
    dsimp only
    by_cases h : independent (v :: extract L)
    · rw [ite_eq_left h, cons_columns, Fin.range_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · exact Submodule.subset_span (mem_insert _ _)
      · exact Submodule.span_mono (subset_insert _ _) (ih h)
    · rw [ite_eq_right h]
      have hh : toReal v ∈ Submodule.span ℝ (range (toReal ∘ (extract L).get)) := by
        by_contra hn
        apply h
        rw [independent_iff, cons_columns, linearIndependent_finCons]
        exact ⟨extract_independent _, hn⟩
      rcases List.mem_cons.mp hx with rfl | h
      · exact hh
      · exact ih h

end IntegralCone

end Papers.HeineShephard.Comparison

end
