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

public import Papers.HeineShephard.Decidability.Guarded.Tiles

/-!
# Grouping the four-pair instance

A group consists of k deletions followed by a production. The upper and
lower rows of a group encode the tag words v x and b Uₓ respectively.
The fixed length of v x lets us recover the groups from the decoded top.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Arithmetic.Radix

/-- D or C, according to the letter on the upper side. -/
def deletion : TagLetter → Digit
  | .b => 1
  | .c => 2

/-- B or A, according to the letter on the upper side. -/
def production : TagLetter → Digit
  | .b => 0
  | .c => 3

/-- The upper tag letter of each of the four tiles. -/
def letter : Digit → TagLetter := ![.b, .b, .c, .c]

/-- The decoded lower word of a group ending in the indicated letter. -/
def groupOutput (U : List TagLetter) (x : TagLetter) : List TagLetter := .b :: nearyBody U x

theorem output_rotate (U : List TagLetter) (x : TagLetter) :
    groupOutput U x ++ [.b] = .b :: tagOutput U x := rfl

/-- A block of k deletion tiles followed by one production tile. -/
structure TileGroup (k : ℕ) where
  /-- The k letters on the deletion tiles. -/
  v : List TagLetter
  /-- The letter on the production tile. -/
  x : TagLetter
  /-- Exactly k deletions. -/
  len : v.length = k

variable {k : ℕ} {U : List TagLetter}

/-- The tag letters decoded on the top of a group. -/
def TileGroup.row (g : TileGroup k) := g.v ++ [g.x]

/-- The sequence of tile indices representing a group. -/
def TileGroup.tiles (g : TileGroup k) := g.v.map deletion ++ [production g.x]

@[simp] theorem TileGroup.row_length (g : TileGroup k) : g.row.length = k + 1 := by
  simp [row, g.len]

@[simp] theorem TileGroup.tiles_length (g : TileGroup k) : g.tiles.length = k + 1 := by
  simp [tiles, g.len]

theorem TileGroup.row_injective : Function.Injective (TileGroup.row (k := k)) := by
  rintro ⟨v,x,hv⟩ ⟨w,y,hw⟩ h
  obtain ⟨rfl, e⟩ := List.append_inj h (hv.trans hw.symm)
  obtain rfl : x = y := List.cons.inj e |>.1
  rfl

/-- Concatenated decoded top row. -/
def upper (G : List (TileGroup k)) := G.flatMap TileGroup.row

/-- Concatenated decoded bottom row. -/
def lower (U : List TagLetter) (G : List (TileGroup k)) := G.flatMap (fun g => groupOutput U g.x)

@[simp] theorem upper_cons (g : TileGroup k) (G : List (TileGroup k)) :
    upper (g :: G) = g.row ++ upper G := rfl

@[simp] theorem lower_cons (U : List TagLetter) (g : TileGroup k) (G : List (TileGroup k)) :
    lower U (g :: G) = groupOutput U g.x ++ lower U G := rfl

theorem upper_append (G H : List (TileGroup k)) : upper (G ++ H) = upper G ++ upper H :=
  List.flatMap_append

theorem lower_append (U : List TagLetter) (G H : List (TileGroup k)) :
    lower U (G ++ H) = lower U G ++ lower U H := List.flatMap_append

theorem upper_injective : Function.Injective (upper (k := k)) := by
  intro G H e
  induction G generalizing H with
  | nil =>
    cases H with
    | nil => rfl
    | cons h H => simp [upper, TileGroup.row] at e
  | cons g G ih =>
    cases H with
    | nil => simp [upper, TileGroup.row] at e
    | cons h H =>
      obtain ⟨eg, e'⟩ := List.append_inj e (g.row_length.trans h.row_length.symm)
      rw [TileGroup.row_injective eg, ih e']

private theorem upper_deletions (k : ℕ) (U v : List TagLetter) :
    spell (pairs k U).1 (v.map deletion) = encode k v := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    change (pairs k U).1 (deletion x) ++ spell (pairs k U).1 (v.map deletion) = _
    rw [ih, encode_cons]
    cases x <;> rfl

private theorem lower_deletions (k : ℕ) (U v : List TagLetter) :
    spell (pairs k U).2 (v.map deletion) = List.replicate (2 * v.length) false := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    change (pairs k U).2 (deletion x) ++ spell (pairs k U).2 (v.map deletion) = _
    rw [ih, List.length_cons, show 2 * (v.length + 1) = 2 + 2 * v.length by omega,
      List.replicate_add]
    cases x <;> rfl

private theorem lower_run (k : ℕ) (U v : List TagLetter) (x : TagLetter) (w : Digits) :
    spell (pairs k U).2 (v.map deletion ++ production x :: w) =
      List.replicate (2 * v.length) false ++ [false, true, true, false] ++
        (encode k (nearyBody U x) ++ spell (pairs k U).2 w) := by
  rw [spell_append, lower_deletions, List.append_assoc]
  cases x <;> rfl

theorem TileGroup.upper_word (U : List TagLetter) (g : TileGroup k) :
    spell (pairs k U).1 g.tiles = encode k g.row := by
  rw [tiles, spell_append, upper_deletions, row, encode_append]
  congr 1
  cases g.x <;> rfl

theorem TileGroup.lower_word (U : List TagLetter) (g : TileGroup k) :
    spell (pairs k U).2 g.tiles = encode k (groupOutput U g.x) := by
  rw [tiles, lower_run, g.len, groupOutput, encode_cons, code, show spell _ [] = [] from rfl,
    List.append_nil]

theorem group_rows (k : ℕ) (U : List TagLetter) (G : List (TileGroup k)) :
    spell (pairs k U).1 (G.flatMap TileGroup.tiles) = encode k (upper G) ∧
    spell (pairs k U).2 (G.flatMap TileGroup.tiles) = encode k (lower U G) := by
  induction G with
  | nil => exact ⟨rfl, rfl⟩
  | cons g G ih =>
    rw [List.flatMap_cons, spell_append, spell_append, g.upper_word, g.lower_word,
      ih.1, ih.2, upper_cons, lower_cons, encode_append, encode_append]
    exact ⟨rfl, rfl⟩

private theorem split_tiles (w : Digits) :
    (∃ v : List TagLetter, w = v.map deletion) ∨
      ∃ v : List TagLetter, ∃ x t, w = v.map deletion ++ production x :: t := by
  have hd (d : Digit) : (∃ x, d = production x) ∨ ∃ x, d = deletion x := by
    fin_cases d
    · exact .inl ⟨.b, rfl⟩
    · exact .inr ⟨.b, rfl⟩
    · exact .inr ⟨.c, rfl⟩
    · exact .inl ⟨.c, rfl⟩
  induction w with
  | nil => exact .inl ⟨[], rfl⟩
  | cons d w ih =>
    rcases hd d with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact .inr ⟨[], x, w, rfl⟩
    rcases ih with ⟨v, rfl⟩ | ⟨v, y, t, rfl⟩
    · exact .inl ⟨x :: v, rfl⟩
    · exact .inr ⟨x :: v, y, t, rfl⟩

private theorem parsed (hk : 0 < k) (U : List TagLetter) (w : Digits)
    (y : List TagLetter) (he : spell (pairs k U).2 w = encode k y) :
    ∃ G : List (TileGroup k), w = G.flatMap TileGroup.tiles := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w y
  rename_i n ih
  rcases split_tiles w with ⟨v, rfl⟩ | ⟨v, x, t, rfl⟩
  · rw [lower_deletions] at he
    obtain rfl : v = [] := List.length_eq_zero_iff.mp (deletions_only he)
    exact ⟨[], rfl⟩
  · rw [lower_run] at he
    have hg := deletion_count he
    rw [hg, ← List.append_assoc] at he
    obtain ⟨z, hz⟩ := suffix_encoded hk (u := groupOutput U x) he
    have hlt : t.length < n := by
      rw [← hn, List.length_append, List.length_cons]
      omega
    obtain ⟨G, hG⟩ := ih _ hlt t z hz rfl
    exact ⟨⟨v, x, hg⟩ :: G, by simp [hG, TileGroup.tiles]⟩

private theorem top_encoded (k : ℕ) (U : List TagLetter) (w : Digits) :
    spell (pairs k U).1 w = encode k (w.map letter) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (pairs k U).1 a ++ spell (pairs k U).1 w = code k (letter a) ++ _
    rw [ih]
    fin_cases a <;> rfl

/-- Lemma 4 of Halava–Salo. Every matching row factors uniquely into groups. -/
theorem grouping (hk : 0 < k) {w : Digits} (h : IsPCPSolution (pairs k U).1 (pairs k U).2 w) :
    ∃! G : List (TileGroup k), w = G.flatMap TileGroup.tiles := by
  obtain ⟨G, e⟩ := parsed hk U w _ (h.2.symm.trans (top_encoded k U w))
  refine ⟨G, e, fun H hH => upper_injective (encode_injective hk ?_)⟩
  rw [← (group_rows k U H).1, ← (group_rows k U G).1, ← hH, ← e]

/-- Ordinary binary PCP has a solution exactly when the two decoded rows
agree for a nonempty list of groups. -/
theorem pcp_iff_groups (hk : 0 < k) (U : List TagLetter) :
    (∃ w, IsPCPSolution (pairs k U).1 (pairs k U).2 w) ↔
      ∃ G : List (TileGroup k), G ≠ [] ∧ upper G = lower U G := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨G, rfl, _⟩ := grouping hk hw
    refine ⟨G, fun he => hw.1 (by rw [he]; rfl), encode_injective hk ?_⟩
    rw [← (group_rows k U G).1, ← (group_rows k U G).2, hw.2]
  · rintro ⟨G, hn, he⟩
    refine ⟨G.flatMap TileGroup.tiles, ?_, ?_⟩
    · cases G with
      | nil => contradiction
      | cons g G => simp [TileGroup.tiles]
    · rw [(group_rows k U G).1, (group_rows k U G).2, he]

end Papers.HeineShephard.Machines.Guarded
