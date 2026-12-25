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

public import Papers.arxiv_2612_40165.Stacking.Cubical

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Stacking on a simplicial facet

We use face orders including the empty and whole faces. Starting from a
Boolean lattice, delete a facet and cone over its boundary. In the new
cells the Boolean coordinate records whether the new apex belongs to the
face. In particular the cone over the empty face is the new vertex.
-/

open Set

noncomputable section

namespace Cubical.ConeSeven.SimplexStacking

variable {A B : Type} [PartialOrder A] [PartialOrder B]

/-- Upper interval with the chosen element as bottom. -/
abbrev Above (a : A) := {x : A // a ≤ x}

/-- A face strictly below some other face. -/
def Proper (a : A) : Prop := ∃ x, a < x

/-- A maximal proper face. -/
def Facet (a : A) : Prop := Proper a ∧ ∀ x, a < x → ¬Proper x

/-- Old faces except for the deleted facet, and cones on all its proper
subfaces. -/
abbrev Cell (a : A) :=
  {p : A × Bool // if p.2 then p.1 < a else Proper p.1 ∧ p.1 ≠ a}

/-- Stacked simplex boundaries, defined entirely by face incidence. -/
inductive Stacked : (A : Type) → [PartialOrder A] → Prop
  /-- Start with the Boolean face lattice of a simplex. -/
  | simplex {R : Type} [PartialOrder R] {d : ℕ} (hd : 1 ≤ d)
      (e : R ≃o (Fin d → Bool)) : Stacked R
  /-- Remove one facet and cone over its boundary. -/
  | stack {R T : Type} [PartialOrder R] [PartialOrder T]
      (h : Stacked T) (g : T) (hg : Facet g) (e : R ≃o WithTop (Cell g)) : Stacked R

theorem Stacked.transport (h : Stacked A) (e : B ≃o A) : Stacked B := by
  cases h with
  | simplex hd f => exact .simplex hd (e.trans f)
  | stack h g hg f => exact .stack h g hg (e.trans f)

/-- A surjective map preserving and reflecting order is an isomorphism. -/
def iso (f : A → B) (ho : ∀ a b, f a ≤ f b ↔ a ≤ b) (hs : Function.Surjective f) :
    A ≃o B where
  __ := Equiv.ofBijective f ⟨fun a b he =>
    le_antisymm ((ho a b).mp he.le) ((ho b a).mp he.ge), hs⟩
  map_rel_iff' := ho _ _

/-- Restrict an order isomorphism to corresponding upper intervals. -/
def aboveCongr (e : A ≃o B) (a : A) : Above a ≃o Above (e a) where
  __ := e.toEquiv.subtypeEquiv (fun _ => e.le_iff_le.symm)
  map_rel_iff' := e.le_iff_le

/-- Extend an identification of all proper faces by the greatest face. -/
def topExtend (t : B) (ht : ∀ y, y ≤ t) (f : A → B)
    (ho : ∀ a b, f a ≤ f b ↔ a ≤ b) (hl : ∀ a, f a < t)
    (hs : ∀ y, y < t → ∃ a, f a = y) : WithTop A ≃o B := by
  apply iso (WithTop.recTopCoe (motive := fun _ : WithTop A => B) t f)
  · intro a b
    induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe with
    | top => exact iff_of_true (ht _) le_top
    | coe b =>
      first
      | exact iff_of_false (hl b).not_ge (WithTop.not_top_le_coe _)
      | exact (ho _ _).trans WithTop.coe_le_coe.symm
  · intro y
    rcases (ht y).eq_or_lt with rfl | hy
    · exact ⟨⊤, rfl⟩
    obtain ⟨a, rfl⟩ := hs y hy
    exact ⟨a, rfl⟩

/-- Extend a face identification by adjoining the least face. -/
def botExtend (t : B) (ht : ∀ y, t ≤ y) (f : A → B)
    (ho : ∀ a b, f a ≤ f b ↔ a ≤ b) (hl : ∀ a, t < f a)
    (hs : ∀ y, t < y → ∃ a, f a = y) : WithBot A ≃o B := by
  apply iso (WithBot.recBotCoe (motive := fun _ : WithBot A => B) t f)
  · intro a b
    induction a using WithBot.recBotCoe with
    | bot => exact iff_of_true (ht _) bot_le
    | coe a =>
      induction b using WithBot.recBotCoe with
      | bot => exact iff_of_false (hl a).not_ge (WithBot.not_coe_le_bot _)
      | coe b => exact (ho a b).trans WithBot.coe_le_coe.symm
  · intro y
    rcases (ht y).eq_or_lt with rfl | hy
    · exact ⟨⊥, rfl⟩
    obtain ⟨a, rfl⟩ := hs y hy
    exact ⟨a, rfl⟩

/-- Identify the upper interval after adjoining a greatest element. -/
def aboveWithTop (a : A) : WithTop (Above a) ≃o Above (a : WithTop A) := by
  apply topExtend ⟨⊤, le_top⟩ (fun x => show x.val ≤ (⊤ : WithTop A) from le_top)
    (fun x => ⟨x.val, WithTop.coe_le_coe.mpr x.property⟩)
    (fun _ _ => WithTop.coe_le_coe) (fun _ => WithTop.coe_lt_top _)
  rintro ⟨y, hy⟩ hlt
  induction y using WithTop.recTopCoe with
  | top => exact (lt_irrefl _ hlt).elim
  | coe y => exact ⟨⟨y, WithTop.coe_le_coe.mp hy⟩, rfl⟩

/-- Place the extra Boolean factor first in the new coordinate order. -/
def addBoolean (d : ℕ) : ((Fin d → Bool) × Bool) ≃o (Fin (d + 1) → Bool) := by
  apply iso (fun p => Fin.cons p.2 p.1)
  · intro a b
    constructor
    · intro h
      exact ⟨fun j => by simpa using h j.succ, h 0⟩
    rintro ⟨h, h'⟩ i
    cases i using Fin.cases with
    | zero => exact h'
    | succ i => simpa using h i
  exact fun y => ⟨(Fin.tail y, y 0), Fin.cons_self_tail _⟩

end Cubical.ConeSeven.SimplexStacking

end
end Papers.arxiv_2612_40165
