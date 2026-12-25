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
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

public import Papers.arxiv_2612_40165.Cube.Labels
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace Papers.arxiv_2612_40165

/-! # The ordinary coordinate face poset of a cube -/

namespace Cubical.Cube

/-- Status of one coordinate on a cube face. -/
inductive FaceCoordinate where
  /-- The coordinate can vary along the face. -/
  | free
  /-- The coordinate has the specified Boolean value throughout the face. -/
  | fixed (bit : Bool)
  deriving DecidableEq, Fintype

namespace FaceCoordinate

instance : PartialOrder FaceCoordinate where
  le a b := b = free ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hbc with h | h
    · exact Or.inl h
    · exact h ▸ hab
  le_antisymm a b hab hba := by
    rcases hab with h | h
    · subst b
      rcases hba with h | h
      · exact h
      · exact h.symm
    · exact h

@[simp] theorem le_free (a : FaceCoordinate) : a ≤ free := Or.inl rfl

@[simp] theorem le_fixed_iff (a : FaceCoordinate) (b : Bool) :
    a ≤ fixed b ↔ a = fixed b := by
  change (fixed b = free ∨ a = fixed b) ↔ _
  simp

end FaceCoordinate

/-- A choice of free or fixed status for every coordinate. -/
abbrev FaceCode (d : ℕ) := Fin d → FaceCoordinate

/-- A vertex agrees with every fixed coordinate of a face. -/
def Matches {d : ℕ} (p : FaceCode d) (s : Vertex d) : Prop :=
  ∀ i, p i = .free ∨ p i = .fixed (s i)

/-- A distinguished vertex of the encoded face. -/
def baseCode {d : ℕ} (p : FaceCode d) : Vertex d :=
  fun i => match p i with
    | .free => false
    | .fixed b => b

theorem baseCode_matches {d : ℕ} (p : FaceCode d) : Matches p (baseCode p) := by
  intro i
  cases h : p i <;> simp [baseCode, h]

/-- Indices of the coordinates that vary along the encoded face. -/
def freeCoords {d : ℕ} (p : FaceCode d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => p i = .free)

@[simp] theorem mem_freeCoords {d : ℕ} (p : FaceCode d) (i : Fin d) :
    i ∈ freeCoords p ↔ p i = .free := by simp [freeCoords]

/-- Free precisely the specified coordinates of a vertex. -/
def faceCode {d : ℕ} (s : Vertex d) (A : Finset (Fin d)) : FaceCode d :=
  fun i => if i ∈ A then .free else .fixed (s i)

@[simp] theorem freeCoords_faceCode {d : ℕ} (s : Vertex d) (A : Finset (Fin d)) :
    freeCoords (faceCode s A) = A := by
  ext i
  by_cases hi : i ∈ A <;> simp [faceCode, hi]

theorem matches_faceCode_iff {d : ℕ} (s t : Vertex d) (A : Finset (Fin d)) :
    Matches (faceCode s A) t ↔ t ∈ FaceAt s A := by
  constructor
  · intro h i hi
    have hh := h i
    simpa [faceCode, hi, eq_comm] using hh
  · intro h i
    by_cases hi : i ∈ A
    · simp [faceCode, hi]
    · simp [faceCode, hi, h i hi]

theorem matches_of_le {d : ℕ} {p q : FaceCode d} (hpq : p ≤ q)
    {s : Vertex d} (hs : Matches p s) : Matches q s := by
  intro i
  rcases hpq i with h | h
  · exact Or.inl h
  · rw [← h]
    exact hs i

theorem le_of_matches {d : ℕ} {p q : FaceCode d}
    (h : ∀ s, Matches p s → Matches q s) : p ≤ q := by
  intro i
  cases hq : q i with
  | free => exact Or.inl rfl
  | fixed b =>
    apply Or.inr
    cases hp : p i with
    | fixed a =>
      have hh := h (baseCode p) (baseCode_matches p) i
      simpa [hq, baseCode, hp, eq_comm] using hh
    | free =>
      let s : Vertex d := Function.update (baseCode p) i (!b)
      have hs : Matches p s := by
        intro j
        by_cases hji : j = i
        · subst j
          exact Or.inl hp
        · simpa [s, hji] using baseCode_matches p j
      have hh := h s hs i
      simp [hq, s] at hh

theorem faceCode_le_iff {d : ℕ} (p q : FaceCode d) :
    p ≤ q ↔ ∀ s, Matches p s → Matches q s :=
  ⟨fun h _ => matches_of_le h, le_of_matches⟩

theorem faceCode_eq_iff {d : ℕ} (p q : FaceCode d) :
    p = q ↔ ∀ s, Matches p s ↔ Matches q s := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact le_antisymm (le_of_matches fun s => (h s).mp)
      (le_of_matches fun s => (h s).mpr)

end Cubical.Cube

end Papers.arxiv_2612_40165
