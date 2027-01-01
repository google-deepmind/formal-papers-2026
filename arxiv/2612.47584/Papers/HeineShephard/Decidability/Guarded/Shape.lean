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

public import Papers.HeineShephard.Decidability.Guarded.Packing

/-!
# Reading the padded tracks

Erasing padding and variants recovers the prescribed data. A halt track
has a single halt token preceded by silent padding. The ordinary tracks
fit after removing the samples supplied by the two ends of the block.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

private def readKind : Kind → Option Bool
  | .bit b => some b
  | _ => none

private theorem bits_map (X : List Block) : bits X = (X.map Prod.fst).filterMap readKind := by
  rw [List.filterMap_map]
  rfl

private theorem pad_bits (n : ℕ) (b : Bool) :
    (List.replicate n (Kind.pad b)).filterMap readKind = [] := by
  simp [readKind]

private theorem bit_bits (w : List Bool) : (w.map Kind.bit).filterMap readKind = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [readKind, ih]

private theorem ordinary_iff (X : List Block) :
    Ordinary X ↔ Kind.halt ∉ X.map Prod.fst := by
  constructor
  · intro h hm
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    exact h x hx he
  · intro h x hx he
    exact h (List.mem_map.mpr ⟨x, hx, he⟩)

theorem ordinary_pack_bits (d N r : ℕ) (w : List Bool) :
    Ordinary (pack d (w.map Kind.bit) N r) ∧ bits (pack d (w.map Kind.bit) N r) = w := by
  obtain ⟨A, B, h⟩ := pack_shape d (w.map Kind.bit) N r
  rw [ordinary_iff, bits_map, h]
  constructor
  · simp [List.mem_replicate]
  · change (w.map Kind.bit ++ List.replicate A (Kind.pad false) ++
      List.replicate B (Kind.pad true) ++ [Kind.pad false]).filterMap readKind = w
    simp only [List.filterMap_append, pad_bits, bit_bits]
    simp [readKind]

private theorem split_map {X : List Block} {x : Kind} {L : List Kind}
    (h : X.map Prod.fst = x :: L) :
    ∃ (e : Bool) (Y : List Block), X = (x, e) :: Y ∧ Y.map Prod.fst = L := by
  cases X with
  | nil => contradiction
  | cons a X =>
    rcases a with ⟨k, e⟩
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨e, X, by rw [h.1], h.2⟩

theorem halt_pack (d N r : ℕ) :
    ∃ (Y : List Block) (v : Bool) (Z : List Block),
      pack d [.halt] N r = Y ++ (.halt, v) :: Z ∧ Ordinary Y ∧ bits Y = [] ∧ Ordinary Z := by
  obtain ⟨A, B, h⟩ := pack_shape d [.halt] N r
  obtain ⟨e, X, he, hx⟩ := split_map h
  simp only [List.cons_append, List.nil_append] at hx
  obtain ⟨v, Z, hv, hz⟩ := split_map hx
  refine ⟨[(.pad false, e)], v, Z, by rw [he, hv]; rfl, ?_, rfl, ?_⟩
  · simp [Ordinary]
  · rw [ordinary_iff, hz]
    simp [List.mem_replicate]

/-- The single leading sample and the final t samples come from the physical
padding. Removing them leaves exactly the s letters to store in the track. -/
theorem trim_pack {d s t : ℕ} {L : List Kind} (hd : 48 ≤ d) (hs : d + 2 ≤ s)
    (hN : required d L ≤ s + 1 + t) (ht : t ≤ 3) (r : ℕ) :
    let V := tokens d (pack d L (s + 1 + t) r)
    TagLetter.b :: ((V.drop 1).take s ++ List.replicate t TagLetter.b) = V := by
  intro V
  have h₁ : V.take 1 = [.b] := by
    have hh : V.take d = List.replicate d .b := pack_take hd L _ r
    rw [← min_eq_left (show 1 ≤ d by omega), ← List.take_take, hh, List.take_replicate,
      min_eq_left (show 1 ≤ d by omega)]
    rfl
  have h₂ : (V.drop 1).drop s = List.replicate t .b := by
    have hh : V.drop (s + 1 + t - d) = List.replicate d .b := pack_drop hd hN r
    rw [List.drop_drop, show 1 + s = s + 1 + t - d + (d - t) by omega, ← List.drop_drop,
      hh, List.drop_replicate, show d - (d - t) = t by omega]
  rw [← h₂, List.take_append_drop]
  simpa only [h₁, List.singleton_append] using List.take_append_drop 1 V

end Papers.HeineShephard.Machines.Guarded
