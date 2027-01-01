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

public import Papers.HeineShephard.Effective.EffectiveNets

/-!
# Effective concatenation of fixed finite families

The index type need not be represented. For each fixed n and d the
dilations and pivot choices belong to finite type spaces.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open MixedVolume.Represented

namespace GridAlgorithm

variable {α β ι : Type} [Representation α] [Representation β]

theorem primitive_family (l : List ι) {f : α → ι → List β}
    (h : ∀ i, Primitive (fun x => f x i)) :
    Primitive (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => simpa only [List.flatMap_nil] using (Primitive.const (α := α) ([] : List β))
  | cons i l ih => simpa only [List.flatMap_cons] using (h i).list_append ih

theorem effective_family (l : List ι) {f : α → ι → List β}
    (h : ∀ i, Effective (fun x => f x i)) :
    Effective (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => simpa only [List.flatMap_nil] using (Effective.const (α := α) ([] : List β))
  | cons i l ih =>
    have hcat := (Primitive.list_append (Primitive.fst (α := List β) (β := List β))
      Primitive.snd).effective
    simpa only [List.flatMap_cons] using hcat.comp ((h i).pair ih)

theorem primitive_forall [Finite ι] {p : α → ι → Prop}
    (h : ∀ i, PrimitivePred (fun x => p x i)) : PrimitivePred (fun x => ∀ i, p x i) := by
  classical
  let := Fintype.ofFinite ι
  suffices hi : ∀ s : Finset ι, PrimitivePred (fun x => ∀ i ∈ s, p x i) by
    simpa using hi Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (PrimitivePred.le (Primitive.const (α := α) (0 : ℚ)) (Primitive.const 0)).of_eq
      (fun _ => by simp)
  | @insert i s hi ih => exact ((h i).and ih).of_eq (fun _ => by simp)

end GridAlgorithm

end Comparison

end

end

end Papers.HeineShephard
