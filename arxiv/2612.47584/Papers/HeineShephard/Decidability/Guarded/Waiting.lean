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

/- Additional source paper attribution (adapted work):
   Vesa Halava and Ville Salo, The Post Correspondence Problem with Four Pairs.
   https://arxiv.org/abs/2612.09469v2 (10 December 2026).
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   New Lean proofs from the mathematical argument. See README.md for adaptations.
-/

public import Papers.HeineShephard.Decidability.Guarded.Read

/-!
# Silent pads and finite waiting times

Traversing the silent prefix appends more pads, all behind the
rest of the queue. Thus no waiting data bit can be postponed forever.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

theorem bits_append (X Y : List Block) : bits (X ++ Y) = bits X ++ bits Y :=
  List.filterMap_append

theorem ordinary_append {X Y : List Block} :
    Ordinary (X ++ Y) ↔ Ordinary X ∧ Ordinary Y := by
  simp [Ordinary, or_imp, forall_and]

theorem ordinary_cons {x : Block} {X : List Block} :
    Ordinary (x :: X) ↔ x.1 ≠ .halt ∧ Ordinary X := by
  simp [Ordinary]

/-- A list consisting entirely of silent pads. -/
def Silent (X : List Block) : Prop := Ordinary X ∧ bits X = []

theorem Silent.append {X Y : List Block} (h : Silent X) (k : Silent Y) : Silent (X ++ Y) :=
  ⟨ordinary_append.mpr ⟨h.1,k.1⟩, by rw [bits_append, h.2, k.2]; rfl⟩

theorem split_bit {X : List Block} {b : Bool} {w : List Bool}
    (ho : Ordinary X) (hb : bits X = b :: w) :
    ∃ (Y : List Block) (r : Bool) (Z : List Block),
      X = Y ++ (.bit b, r) :: Z ∧ Silent Y ∧ Ordinary Z ∧ bits Z = w := by
  induction X with
  | nil => contradiction
  | cons x X ih =>
    obtain ⟨hx, hX⟩ := ordinary_cons.mp ho
    rcases x with ⟨a, e⟩
    cases a with
    | halt => exact (hx rfl).elim
    | bit c =>
      change c :: bits X = b :: w at hb
      obtain ⟨rfl, h⟩ := List.cons.inj hb
      exact ⟨[], e, X, rfl, ⟨by simp [Ordinary], rfl⟩, hX, h⟩
    | pad l =>
      obtain ⟨Y, r, Z, he, hs, hz, ht⟩ := ih hX hb
      exact ⟨(.pad l, e) :: Y, r, Z, congrArg (List.cons _) he,
        ⟨ordinary_cons.mpr ⟨hx, hs.1⟩, hs.2⟩, hz, ht⟩

namespace Program

variable {p : ℕ} (C : CyclicTag p) (h : Fin p) (w : List Bool)

theorem initial_bits : Ordinary (initial C h w) ∧ bits (initial C h w) = w :=
  ordinary_pack_bits _ _ _ _

theorem emitted_pad (i : Fin p) (l e : Bool) :
    Silent (emitted C h w i (.pad l, e)) := ordinary_pack_bits _ _ _ []

theorem emitted_bit (i : Fin p) (b e : Bool) (hb : b = true → i ≠ h) :
    Ordinary (emitted C h w i (.bit b, e)) ∧
      bits (emitted C h w i (.bit b, e)) = if b then C.appendant i else [] := by
  unfold emitted
  cases b with
  | false => exact ordinary_pack_bits _ _ _ []
  | true =>
    rw [message, ite_eq_right (hb rfl)]
    exact ordinary_pack_bits _ _ _ (C.appendant i)

/-- Once the old pads have been traversed, every new pad is behind X. -/
theorem wait_pads (hp : 2 ≤ p) (i : Fin p) {Y : List Block} (hs : Silent Y) (X : List Block) :
    ∃ Z, Silent Z ∧ Relation.ReflTransGen (step C h w)
      (queue C h w i (Y ++ X)) (queue C h w i (X ++ Z)) := by
  induction Y generalizing X with
  | nil => exact ⟨[], ⟨by simp [Ordinary], rfl⟩, by rw [List.append_nil]; exact .refl⟩
  | cons y Y ih =>
    obtain ⟨hy, hY⟩ := ordinary_cons.mp hs.1
    rcases y with ⟨a, e⟩
    cases a with
    | bit b => exact (List.cons_ne_nil b (bits Y) hs.2).elim
    | halt => exact (hy rfl).elim
    | pad l =>
      let E := emitted C h w i (.pad l, e)
      obtain ⟨Z, hz, hreach⟩ := ih ⟨hY, hs.2⟩ (X ++ E)
      have hr := read C h w hp i (x := (.pad l, e)) hy (Y ++ X)
      change Relation.TransGen _ _ (queue C h w i (Y ++ X ++ E)) at hr
      rw [List.append_assoc] at hr hreach
      exact ⟨E ++ Z, (emitted_pad C h w i l e).append hz, hr.to_reflTransGen.trans hreach⟩

end Program

end Papers.HeineShephard.Machines.Guarded
