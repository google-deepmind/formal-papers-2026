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

public import Papers.HeineShephard.Five.GridVertices

/-!
# Rational subdivision of each lower set

A cell carries one index per monomial. The endpoint cell on each
coordinate is retained, in agreement with the closed slices in §5.4.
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

/-- All indices of the grid of mesh 1/(ms), in a fixed order. -/
def indices (m s : ℕ) : List (Fin m → ℕ) :=
  RationalHulls.selections fun _ => List.range (m * s + 1)

theorem indices_primitive (m : ℕ) : Primitive (indices m) := by
  have hh := Primitive.list_range (((Primitive.const m).nat_mul
    (Primitive.id (α := ℕ))).nat_add (Primitive.const 1))
  have hs := (EffectiveGrids.selections_primitive (α := ℕ) m).comp
    (Primitive.fin_function (fun _ => hh))
  exact hs.of_eq fun s => GridCorrectness.selections_eq _

theorem mem_indices {s : ℕ} (j : Fin m → ℕ) :
    j ∈ indices m s ↔ ∀ i, j i < m * s + 1 := by
  simp [indices, RationalHulls.mem_selections]

/-- Endpoints clipped by g on the upper side. -/
def limits (s : ℕ) (g : Fin m → ℚ) (j : Fin m → ℕ) : Limits m :=
  (fun i => (j i : ℚ) / (m * (s : ℚ)),
   fun i => min (g i) (((j i : ℚ) + 1) / (m * (s : ℚ))))

theorem limits_primitive (m : ℕ) :
    Primitive (fun p : (ℕ × (Fin m → ℚ)) × (Fin m → ℕ) => limits p.1.1 p.1.2 p.2) := by
  let A := ℕ × (Fin m → ℚ)
  have ht := (Primitive.fst (α := ℕ) (β := Fin m → ℚ)).comp
    (Primitive.fst (α := A) (β := Fin m → ℕ))
  have hr := (Primitive.const (m : ℚ)).mul ht.nat
  have hg := (Primitive.snd (α := ℕ) (β := Fin m → ℚ)).comp
    (Primitive.fst (α := A) (β := Fin m → ℕ))
  have hj (i : Fin m) :=
    (Primitive.fin_app.comp ((Primitive.snd (α := A) (β := Fin m → ℕ)).pair
      (Primitive.const i))).nat
  have hl := Primitive.fin_function fun i => (hj i).div hr
  refine hl.pair (Primitive.fin_function ?_)
  intro i
  have h := Primitive.fin_app.comp (hg.pair (Primitive.const i))
  have hu := ((hj i).add (Primitive.const 1)).div hr
  exact (Primitive.ite (PrimitivePred.le h hu) h hu).of_eq fun _ => (min_def _ _).symm

/-- Encode a geometric cell using a chosen numbering of the variables. -/
def encodeCell (e : ι ≃ Fin m) {s : ℕ} (j : Cell ι s) (i : Fin m) : ℕ :=
  (j (e.symm i)).val

theorem encoded (e : ι ≃ Fin m) {s : ℕ} (j : Cell ι s) :
    encodeCell e j ∈ indices m s := by
  have h : Fintype.card ι = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  exact (mem_indices _).mpr fun i =>
    (j (e.symm i)).isLt.trans_eq (congrArg (fun x => x * s + 1) h)

theorem decoded (e : ι ≃ Fin m) {s : ℕ} {a : Fin m → ℕ} (ha : a ∈ indices m s) :
    ∃ j : Cell ι s, a = encodeCell e j := by
  have h : Fintype.card ι = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  refine ⟨fun i => ⟨a (e i), by rw [h]; exact (mem_indices _).mp ha _⟩, ?_⟩
  ext i
  simp [encodeCell]

variable [DecidableEq ι]

theorem cell_spec [Nonempty ι] (e : ι ≃ Fin m) {s : ℕ} (j : Cell ι s) (g : Fin m → ℚ) :
    values e '' {v | v ∈ sliceVertices e (limits s g (encodeCell e j))} =
      (slice (lower s j) (upper s (values e g) j)).extremePoints ℝ := by
  have h : Fintype.card ι = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  rw [sliceVertices_spec]
  have hl : values e (limits s g (encodeCell e j)).1 = lower s j := by
    ext i
    simp [values, limits, encodeCell, lower, h]
  have hu : values e (limits s g (encodeCell e j)).2 = upper s (values e g) j := by
    ext i
    simp [values, limits, encodeCell, upper, h]
  rw [hl, hu]

/-- All lists of vertices for a single majorant. -/
def clipped (e : ι ≃ Fin m) (s : ℕ) (g : Fin m → ℚ) : List (List (Fin m → ℚ)) :=
  (indices m s).map fun j => sliceVertices e (limits s g j)

theorem clipped_primitive (e : ι ≃ Fin m) :
    Primitive (fun p : ℕ × (Fin m → ℚ) => clipped e p.1 p.2) := by
  have ht := (indices_primitive m).comp (Primitive.fst (α := ℕ) (β := Fin m → ℚ))
  have hu := (sliceVertices_primitive e).comp (limits_primitive m)
  exact (Primitive.list_map ht hu).of_eq fun _ => rfl

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
