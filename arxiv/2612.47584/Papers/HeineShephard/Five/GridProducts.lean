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

public import Papers.HeineShephard.Five.GridBoxes

/-!
# Enumerating the ordered pairs in the matrix construction

Two vertices occur together only when they belong to the same piece.
Numbering the matrix entries lets us reuse the elimination algorithm.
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

variable {r : ℕ} (e : ι ≃ Fin m) (b : Fin r ≃ ι × ι)

/-- Ordinary rational coordinates of an ordered outer product. -/
def entries (x y : Fin m → ℚ) (i : Fin r) : ℚ := x (e (b i).1) * y (e (b i).2)

/-- All ordered pairs in one piece, including the diagonal. -/
def products (L : List (Fin m → ℚ)) : List (Fin r → ℚ) :=
  L.flatMap fun x => L.map (entries e b x)

omit [Fintype ι] in
theorem products_primitive : Primitive (products e b) := by
  let V := Fin m → ℚ
  let A := List V × V
  have hx := (Primitive.snd (α := List V) (β := V)).comp
    (Primitive.fst (α := A) (β := V))
  have hy := Primitive.snd (α := A) (β := V)
  have he := Primitive.fin_function fun i : Fin r =>
    (Primitive.fin_app.comp (hx.pair (Primitive.const (e (b i).1)))).mul
      (Primitive.fin_app.comp (hy.pair (Primitive.const (e (b i).2))))
  have h := Primitive.list_map (Primitive.fst (α := List V) (β := V)) he
  exact (Primitive.list_flatMap Primitive.id h).of_eq (fun _ => rfl)

omit [Fintype ι] in
theorem products_spec {L : List (Fin m → ℚ)} {S : Set (ι → ℝ)}
    (h : values e '' {v | v ∈ L} = S) :
    RationalHulls.vertices (products e b L) =
      {t | ∃ x ∈ S, ∃ y ∈ S, t = fun i => outer x y (b i).1 (b i).2} := by
  rw [← h]
  ext t
  simp only [RationalHulls.vertices, Set.mem_image, Set.mem_ofPred, products,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by ext; simp [RationalHulls.realPoint,
      entries, values, outer]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, by ext; simp [RationalHulls.realPoint, entries, values, outer]⟩

variable [DecidableEq ι]

/-- Every generator of D at level s, written as a single column. -/
def matrixGenerators (s : ℕ) (G : List (Fin m → ℚ)) : List (Fin r → ℚ) :=
  (G.flatMap (clipped e s)).flatMap (products e b)

theorem matrixGenerators_primitive :
    Primitive (fun p : ℕ × List (Fin m → ℚ) => matrixGenerators e b p.1 p.2) := by
  let V := Fin m → ℚ
  let A := ℕ × List V
  have hs := (Primitive.fst (α := ℕ) (β := List V)).comp (Primitive.fst (α := A) (β := V))
  have hc := Primitive.list_flatMap (Primitive.snd (α := ℕ) (β := List V))
    ((clipped_primitive e).comp (hs.pair Primitive.snd))
  exact (hc.list_flatMap ((products_primitive e b).comp Primitive.snd)).of_eq fun _ => rfl

theorem matrixGenerators_spec [Nonempty ι] (s : ℕ) {G : List (Fin m → ℚ)} {B : Set (ι → ℝ)}
    (h : values e '' {g | g ∈ G} = B) :
    RationalHulls.vertices (matrixGenerators e b s G) =
      {t | ∃ S ∈ pieces B s, ∃ x ∈ S, ∃ y ∈ S, t = fun i => outer x y (b i).1 (b i).2} := by
  rw [← h]
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨L, hL, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨g, hg, hL⟩ := List.mem_flatMap.mp hL
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hL
    obtain ⟨j, rfl⟩ := decoded e ha
    refine ⟨_, Set.mem_iUnion₂.mpr ⟨_, ⟨g, hg, rfl⟩, j, rfl⟩, ?_⟩
    have hh : RationalHulls.realPoint v ∈ RationalHulls.vertices (products e b
        (sliceVertices e (limits s g (encodeCell e j)))) := ⟨_, hv, rfl⟩
    rw [products_spec e b (cell_spec e j g)] at hh
    exact hh
  · rintro ⟨S, hS, hx⟩
    obtain ⟨_, ⟨g, hg, rfl⟩, j, rfl⟩ := Set.mem_iUnion₂.mp hS
    have ht : t ∈ RationalHulls.vertices (products e b (sliceVertices e
        (limits s g (encodeCell e j)))) := by rw [products_spec e b (cell_spec e j g)]; exact hx
    obtain ⟨v, hv, rfl⟩ := ht
    refine ⟨v, List.mem_flatMap.mpr ⟨_, List.mem_flatMap.mpr ⟨g, hg, ?_⟩, hv⟩, rfl⟩
    exact List.mem_map.mpr ⟨_, encoded e j, rfl⟩

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
