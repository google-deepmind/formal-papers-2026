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

public import Papers.HeineShephard.Decidability.Guarded.Groups

/-!
# Nonnegative decoded balance

If the upper row leads by r k letters, the next production cannot restore
nonnegative balance. Its upper c would face a b in position (r + 1)k of
the rotated appendant. Induction excludes every negative balance that
could be followed by a solution.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

variable {k : ℕ} {U : List TagLetter}

theorem split_prefix {p a q b : List TagLetter} (he : p ++ a = q ++ b)
    (hl : p.length ≤ q.length) : ∃ t, q = p ++ t ∧ a = t ++ b := by
  obtain ⟨t, ht⟩ := common_prefix_of_length_le ⟨a, rfl⟩ ⟨b, he.symm⟩ hl
  rw [← ht, List.append_assoc] at he
  exact ⟨t, ht.symm, List.append_cancel_left he⟩

theorem Valid.size_le (h : Valid k U) : 2 * k ≤ U.length := by
  obtain ⟨q, hq, e⟩ := h.size
  exact (Nat.mul_le_mul_right k hq).trans_eq e.symm

theorem Valid.size_dvd (h : Valid k U) : k ∣ U.length := by
  obtain ⟨q, _, e⟩ := h.size
  exact ⟨q, e.trans (Nat.mul_comm _ _)⟩

theorem Valid.output_dvd (h : Valid k U) (x : TagLetter) : k ∣ (nearyBody U x).length := by
  cases x
  · exact dvd_zero _
  · exact h.size_dvd

theorem TileGroup.last (g : TileGroup k) : g.row[k]? = some g.x := by
  rw [TileGroup.row, List.getElem?_append_right g.len.le, g.len, Nat.sub_self]
  rfl

theorem Valid.guard_rotated (h : Valid k U) (j : ℕ) (hj : 2 ≤ j) (hl : j * k ≤ U.length) :
    (groupOutput U .c)[j * k]? = some .b := by
  change (TagLetter.b :: U)[j * k]? = _
  have hp := Nat.mul_pos (by omega : 0 < j) (show 0 < k by have := h.two; omega)
  conv_lhs => arg 2; rw [← Nat.sub_add_cancel hp]
  exact h.guard j hj hl

private theorem cannot_close (h : Valid k U) (g : TileGroup k) {a b s : List TagLetter}
    (hs : 0 < s.length) (hd : k ∣ s.length)
    (he : (s ++ g.row) ++ a = groupOutput U g.x ++ b) :
    (groupOutput U g.x).length < (s ++ g.row).length := by
  obtain ⟨r, hr⟩ := hd
  rw [Nat.mul_comm] at hr
  have hr' : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [e, zero_mul] at hr; omega)
  by_contra! hle
  cases hx : g.x with
  | b =>
    rw [hx] at hle
    simp [groupOutput, nearyBody] at hle
    omega
  | c =>
    rw [hx] at he hle
    have e : s.length + k = (r + 1) * k := by rw [hr, Nat.succ_mul]
    have hl : (r + 1) * k ≤ U.length := by
      simp only [groupOutput, nearyBody, List.length_cons, List.length_append, g.row_length] at hle
      omega
    have hp : s.length + k < (s ++ g.row).length := by simp
    have eq := congrArg (fun w : List TagLetter => w[s.length + k]?) he
    rw [List.getElem?_append_left hp, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, g.last, hx, List.getElem?_append_left (hp.trans_le hle),
      e, h.guard_rotated _ (by omega) hl] at eq
    contradiction

private theorem no_overhang (h : Valid k U) (G : List (TileGroup k)) {s : List TagLetter}
    (hs : 0 < s.length) (hd : k ∣ s.length) (he : s ++ upper G = lower U G) : False := by
  induction G generalizing s with
  | nil => simp [upper, lower] at he; simp [he] at hs
  | cons g G ih =>
    rw [upper_cons, lower_cons, ← List.append_assoc] at he
    have hlt := cannot_close h g hs hd he
    obtain ⟨t, ht, he'⟩ := split_prefix he.symm hlt.le
    have e := congrArg List.length ht
    simp only [List.length_append] at e hlt
    refine ih (s := t) (by omega) ?_ he'.symm
    rw [g.row_length, groupOutput, List.length_cons] at e
    rw [show t.length = s.length + k - (nearyBody U g.x).length by omega]
    exact Nat.dvd_sub (dvd_add hd (dvd_refl _)) (h.output_dvd _)

private theorem row_mod (h : Valid k U) (G : List (TileGroup k)) :
    (upper G).length ≡ (lower U G).length [MOD k] := by
  induction G with
  | nil => exact Nat.ModEq.refl _
  | cons g G ih =>
    rw [upper_cons, lower_cons, List.length_append, List.length_append, g.row_length,
      groupOutput, List.length_cons]
    refine Nat.ModEq.add (Nat.ModEq.add ?_ (Nat.ModEq.refl 1)) ih
    simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd (h.output_dvd g.x)]

/-- Halava–Salo, Lemma 6, for every split of the sequence of groups. -/
theorem balance (h : Valid k U) {G H : List (TileGroup k)}
    (he : upper (G ++ H) = lower U (G ++ H)) :
    (upper G).length ≤ (lower U G).length := by
  by_contra! hl
  rw [upper_append, lower_append] at he
  obtain ⟨s, hs, e⟩ := split_prefix he.symm hl.le
  have hd := (Nat.modEq_iff_dvd' hl.le).mp (row_mod h G).symm
  rw [hs, List.length_append, Nat.add_sub_cancel_left] at hd
  rw [hs, List.length_append] at hl
  exact no_overhang h H (by omega) hd e.symm

end Papers.HeineShephard.Machines.Guarded
