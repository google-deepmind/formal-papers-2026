/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.ElementaryModel
public import Papers.arxiv_2612_40165.ConeSeven.Seven

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The point in the relative interior of the third facet

For a fixed free set `A`, all but `2^(8 - |visible ∖ A|)` sign words have a
fixed visible positive sign. Sum first over the free sets, so the two
small computations are over 8 singletons and 28 pairs.
-/

open Set Cubical.ConeSeven
open PolytopeGeometry
open PolytopeGeometry.BoxFaces

noncomputable section

namespace Cubical.ConeSeven.Elementary

/-- The eight coordinates of the cube before projection. -/
abbrev Index := Fin 8
/-- A vertex of the source eight-cube, encoded by its signs. -/
abbrev Word := Bits Index

/-- The three coordinates in which the viewpoint lies beyond the positive facet. -/
def visible : Finset Index := {0, 1, 2}

/-- The projection data for the two-elementary seven-polytope. -/
def data : ElementaryData.Data 7 := ⟨visible, by decide, by decide⟩

/-- The sign vectors retained on the projected boundary. -/
abbrev Label := ElementaryData.Label data

/-- The concrete seven-dimensional configuration used on the third facet. -/
abbrev exampleConfig := ElementaryData.config data

theorem dimension : exampleConfig.poly.dim = 7 := ElementaryData.dimension _

theorem cubical : IsCubical exampleConfig.poly := ElementaryData.cubical _ (by decide)

/-- Some visible coordinate remains fixed with its positive sign. -/
def Fixed (s : Word) (A : Finset Index) : Prop :=
  ∃ i ∈ visible, i ∉ A ∧ s i = true

instance (s : Word) (A : Finset Index) : Decidable (Fixed s A) := by
  unfold Fixed
  infer_instance

private theorem fixed_inactive {A : Finset Index} (hA : A.card ≤ 2) :
    ∃ j ∉ visible, j ∉ A := by
  have hc : (visible ∪ A).card < (Finset.univ : Finset Index).card := by
    have := Finset.card_union_le visible A
    have hv : visible.card = 3 := by decide
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset
    ((Finset.subset_univ (visible ∪ A)).ssubset_of_ne (fun he => hc.ne (congrArg Finset.card he)))
  exact ⟨j, fun h => hj (Finset.mem_union.mpr (Or.inl h)),
    fun h => hj (Finset.mem_union.mpr (Or.inr h))⟩

/-- In ranks zero through two an inactive coordinate always remains fixed. -/
theorem mixed {s : Word} {A : Finset Index} (hA : A.card ≤ 2) :
    ElementaryData.Fixed data.visible s A ↔ Fixed s A := by
  obtain ⟨j, hj, hj'⟩ := fixed_inactive hA
  exact ⟨fun h => h.1, fun h => ⟨h, j, hj', Or.inl hj⟩⟩

private theorem fixed_iff (s : Word) (A : Finset Index) :
    Fixed s A ↔ s ∉ box (fun _ => false) (visible \ A)ᶜ := by
  simp [Fixed, box, Finset.mem_sdiff]

theorem fixed_card (A : Finset Index) :
    Fintype.card {v : Label // Fixed v.val A} = 256 - 2 ^ (8 - (visible \ A).card) := by
  classical
  let R := (visible \ A)ᶜ
  let T := box (fun _ => false) R
  let e : {v : Label // Fixed v.val A} ≃ {s : Word // s ∉ T} :=
    { toFun := fun v => ⟨v.val.val, (fixed_iff v.val.val A).mp v.property⟩
      invFun := fun s => by
        have h := (fixed_iff s.val A).mpr s.property
        have ha : ElementaryData.Fixed data.visible s.val ∅ := by
          apply (mixed (by simp)).mpr
          obtain ⟨i, hi, _, he⟩ := h
          exact ⟨i, hi, by simp, he⟩
        exact ⟨⟨s.val, ha⟩, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl (fun s => s ∈ T)]
  have he : Fintype.card ↥T = 2 ^ R.card := by
    rw [Fintype.card_congr (boxEquiv (fun _ => false) R)]
    simp [Cubical.Cube.Vertex]
  have hw : Fintype.card Word = 256 := by simp [Word, Bits, Index]
  rw [he, hw, show R.card = 8 - (visible \ A).card by rw [Finset.card_compl, Fintype.card_fin]]

theorem vertices : exampleConfig.poly.vertices.card = 224 := by
  have he := fixed_card ∅
  have heq : Fintype.card {v : Label // Fixed v.val ∅} = Fintype.card Label := by
    have hu (v : Label) : Fixed v.val ∅ := v.property.1
    rw [Fintype.card_subtype]
    simp [hu]
  rw [Configuration.card, ← heq, he, Finset.sdiff_empty, show visible.card = 3 by decide]
  rfl

theorem incidence (k : ℕ) (hk : k ≤ 2) :
    faceNumber exampleConfig.poly k * 2 ^ k =
      ∑ A ∈ (Finset.univ : Finset Index).powersetCard k,
        (256 - 2 ^ (8 - (visible \ A).card)) := by
  rw [ElementaryData.incidence data (by decide) k (by omega)]
  refine Finset.sum_congr rfl fun A ha => ?_
  have hA := (Finset.mem_powersetCard.mp ha).2.trans_le hk
  rw [← fixed_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun v : Label => mixed (s := v.val) hA)

theorem edges : faceNumber exampleConfig.poly 1 = 848 := by
  have he := incidence 1 (by decide)
  have hc : (∑ A ∈ (Finset.univ : Finset Index).powersetCard 1,
      (256 - 2 ^ (8 - (visible \ A).card) : ℕ)) = 1696 := by decide
  rw [hc] at he
  omega

theorem squares : faceNumber exampleConfig.poly 2 = 1376 := by
  have he := incidence 2 (by decide)
  have hc : (∑ A ∈ (Finset.univ : Finset Index).powersetCard 2,
      (256 - 2 ^ (8 - (visible \ A).card) : ℕ)) = 5504 := by decide
  rw [hc] at he
  omega

/-- A two-elementary example on the third coordinate facet of the cone in Corollary 5.4. -/
theorem vector : gSeven exampleConfig.poly = ![96, 32, 0] := by
  ext i
  fin_cases i <;> norm_num [edges, squares, vertices]

theorem generator : ![96, 32, 0] ∈ cubicalGeneratorsSeven :=
  ⟨7, exampleConfig.poly, cubical, dimension, vector⟩

end Cubical.ConeSeven.Elementary

end
end Papers.arxiv_2612_40165
