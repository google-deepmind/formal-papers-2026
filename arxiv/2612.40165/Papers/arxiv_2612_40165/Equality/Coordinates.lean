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

public import Papers.arxiv_2612_40165.Equality.Tile
public import Papers.arxiv_2612_40165.Cube.Labels

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Labelling an induced cube at a prescribed corner

A direction at the base vertex determines one flipped bit. Distinct
directions give distinct bits, and the dimension makes this indexing a
bijection. Reading arbitrary subsets of directions gives a tile.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical

variable {V I : Type*} [DecidableEq I] {G : SimpleGraph V} {i : I} {m : ℕ}

/-- The coordinates remaining after coordinate i has been fixed. -/
abbrev Free (i : I) := {j : I // j ≠ i}

theorem card_free [Fintype I] (i : I) : Fintype.card (Free i) = Fintype.card I - 1 := by
  exact (Fintype.card_subtype_compl (fun j => j = i)).trans (by rw [Fintype.card_subtype_eq])

namespace Tile

open Cube

variable (o : Vertex m) (e : Free i ≃ Fin m)

/-- Read the free bits of a label in the chosen coordinate order. -/
def code (s : Finset I) : Vertex m :=
  fun l => if (e.symm l).val ∈ s then !(o l) else o l

@[simp] theorem code_empty : code o e ∅ = o := by
  ext l
  simp [code]

@[simp] theorem code_erase (s : Finset I) : code o e (s.erase i) = code o e s := by
  ext l
  simp [code, (e.symm l).property]

theorem code_insert (s : Finset I) (j : Free i) (hj : j.val ∉ s) :
    code o e (insert j.val s) = flip (code o e s) (e j) := by
  ext l
  by_cases h : l = e j
  · subst l
    simp [code, hj]
  · have hne : (e.symm l).val ≠ j.val := fun he =>
      h ((e.apply_symm_apply l).symm.trans (congrArg e (Subtype.ext he)))
    rw [flip_other _ _ _ h]
    simp [code, hne]

theorem code_same {s t : Finset I} (j : Free i)
    (h : code o e s (e j) = code o e t (e j)) : j.val ∈ s ↔ j.val ∈ t := by
  by_cases hs : j.val ∈ s <;> by_cases ht : j.val ∈ t <;>
    simp [code, hs, ht] at h ⊢

theorem code_surjective : Function.Surjective (code o e) := by
  intro z
  let s := (univ.filter fun l => z l ≠ o l).image (fun l => (e.symm l).val)
  have he (l : Fin m) : (e.symm l).val ∈ s ↔ z l ≠ o l := by
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
      have ha' := e.symm.injective (Subtype.ext he)
      exact ha' ▸ (Finset.mem_filter.mp ha).2
    · exact fun h => Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  refine ⟨s, ?_⟩
  ext l
  simp only [code, he]
  cases z l <;> cases o l <;> decide

/-- Use an induced labelled cube to construct a tile. -/
def ofCube (f : Vertex m → V) (hf : Function.Injective f)
    (hg : ∀ a b, G.Adj (f a) (f b) ↔ (graph m).Adj a b) : Tile G i where
  map s := f (code o e s)
  erase s := congrArg f (code_erase _ _ _)
  adjacent s j hji hj := (hg _ _).mpr ⟨e ⟨j, hji⟩, code_insert _ _ s ⟨j, hji⟩ hj⟩
  separate s t j hji hj ht h :=
    ht ((code_same o e ⟨j, hji⟩ (congrFun (hf h) _)).mp hj)
  detects s t h := by
    obtain ⟨l, hl⟩ := (hg _ _).mp h
    refine ⟨(e.symm l).val, ?_⟩
    intro j hji hjl
    let a : Free i := ⟨j, hji⟩
    have hne : e a ≠ l := by
      intro he
      exact hjl (congrArg Subtype.val ((e.symm_apply_apply a).symm.trans (congrArg e.symm he)))
    apply code_same o e a
    rw [hl, flip_other _ _ _ hne]

theorem exists_tile [Fintype I] (hm : Fintype.card I - 1 = m)
    (f : Vertex m → V) (hf : Function.Injective f)
    (hg : ∀ a b, G.Adj (f a) (f b) ↔ (graph m).Adj a b)
    (a : Free i → V) (ha : Function.Injective a)
    (hadj : ∀ j, G.Adj (f o) (a j)) (ha' : ∀ j, a j ∈ Set.range f) :
    ∃ T : Tile G i, T.map ∅ = f o ∧ (∀ j : Free i, T.map {j.val} = a j) ∧
      Set.range T.map = Set.range f := by
  have hex (j : Free i) : ∃ l : Fin m, f (flip o l) = a j := by
    obtain ⟨z, hz⟩ := ha' j
    obtain ⟨l, hl⟩ := (hg o z).mp (hz.symm ▸ hadj j)
    exact ⟨l, hl ▸ hz⟩
  choose g h using hex
  have hi : Function.Injective g := fun j k he =>
    ha ((h j).symm.trans ((congrArg (fun l => f (flip o l)) he).trans (h k)))
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi, by rw [card_free, Fintype.card_fin, hm]⟩
  let e := Equiv.ofBijective g hb
  refine ⟨ofCube o e f hf hg, congrArg f (code_empty _ _), ?_, ?_⟩
  · intro j
    change f (code o e (insert j.val ∅)) = _
    rw [code_insert _ _ _ j (notMem_empty _), code_empty]
    exact h j
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨code o e s, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := code_surjective o e z
      exact ⟨s, rfl⟩

end Tile
end Cubical

end
end Papers.arxiv_2612_40165
