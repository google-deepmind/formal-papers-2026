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

public import Papers.HeineShephard.Decidability.Guarded.Balance

/-!
# The queue carried by an unmatched suffix

The extra b turns the lower word of a group into the genuine tag output.
After deleting the first k letters the production letter becomes the head
of the next tag stroke. A positive unmatched suffix of length k is the
terminal case, including a computation that halts without taking a step.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

variable {k : ℕ} {U S : List TagLetter}

/-- A pending suffix contains a positive multiple of k letters. -/
def Pending (k : ℕ) (S : List TagLetter) : Prop := k ≤ S.length ∧ k ∣ S.length

/-- The representation (6) of Halava–Salo. -/
def queue (k : ℕ) (S : List TagLetter) := (S ++ [TagLetter.b]).drop k

theorem Pending.short_or_long (h : Pending k S) : S.length = k ∨ 2 * k ≤ S.length := by
  obtain ⟨hl, m, hm⟩ := h
  rw [Nat.mul_comm] at hm
  rcases Nat.lt_or_ge m 2 with hm' | hm'
  · left
    interval_cases m <;> simp_all
  · exact .inr ((Nat.mul_le_mul_right k hm').trans_eq hm.symm)

theorem queue_short (hs : S.length = k) : queue k S = [.b] := by
  rw [queue, ← hs, List.drop_left]

theorem queue_long (hs : 2 * k ≤ S.length) : k + 1 ≤ (queue k S).length := by
  rw [queue, List.length_drop, List.length_append, List.length_singleton]
  omega

theorem take_block (hs : k < S.length) : ∃ g : TileGroup k, ∃ t, S = g.row ++ t := by
  refine ⟨⟨S.take k, S[k], by simp [Nat.min_eq_left hs.le]⟩, S.drop (k + 1), ?_⟩
  simp [TileGroup.row]

/-- At every long suffix there is exactly one compatible upper block.
Its entire row lies inside the unmatched suffix. -/
theorem next_unique (hk : 0 < k) (hs : 2 * k ≤ S.length) :
    ∃! g : TileGroup k, g.row <+: S := by
  obtain ⟨g, t, e⟩ := take_block (k := k) (S := S) (by omega)
  refine ⟨g, ⟨t, e.symm⟩, fun g' hg => TileGroup.row_injective ?_⟩
  obtain ⟨u, hu⟩ := hg
  exact List.append_inj_left (hu.trans e) (g'.row_length.trans g.row_length.symm)

/-- At the last suffix the only possible next group closes the two rows. -/
theorem close_unique (hs : S.length = k) (g : TileGroup k)
    (he : g.row <+: S ++ groupOutput U g.x) :
    g.v = S ∧ g.x = .b ∧ g.row = S ++ groupOutput U g.x := by
  obtain ⟨t, ht⟩ := he
  rw [TileGroup.row, List.append_assoc] at ht
  obtain ⟨hv, hx⟩ := List.append_inj ht (g.len.trans hs.symm)
  have ex : g.x = .b := (List.cons.inj hx).1
  exact ⟨hv, ex, by rw [TileGroup.row, hv, ex]; rfl⟩

/-- Halava–Salo, Lemma 5. Removing a full block updates the encoded
queue by exactly one tag step. -/
theorem advance_queue (h : Valid k U) (g : TileGroup k) (t : List TagLetter)
    (hs : Pending k (g.row ++ t)) :
    Pending k (t ++ groupOutput U g.x) ∧
      TagStep (k + 1) (tagOutput U) (queue k (g.row ++ t)) (queue k (t ++ groupOutput U g.x)) := by
  have ht : k ≤ (t ++ [TagLetter.b]).length := by
    rcases hs.short_or_long with he | he <;>
      simp only [List.length_append, g.row_length, List.length_singleton] at he ⊢ <;> omega
  constructor
  · rw [Pending, groupOutput, List.length_append, List.length_cons]
    rw [List.length_append, List.length_singleton] at ht
    refine ⟨by omega, ?_⟩
    have hd := hs.2
    rw [List.length_append, g.row_length, add_assoc, Nat.dvd_add_right (dvd_refl _)] at hd
    rw [show t.length + ((nearyBody U g.x).length + 1) =
      1 + t.length + (nearyBody U g.x).length by omega]
    exact dvd_add hd (h.output_dvd _)
  · let r := t ++ [TagLetter.b]
    refine ⟨⟨g.x, r.take k, by rw [List.length_take, Nat.min_eq_left ht]⟩, r.drop k, ?_, ?_⟩
    · have eq : queue k (g.row ++ t) = g.x :: r := by
        rw [queue, TileGroup.row, List.append_assoc, List.append_assoc,
          List.drop_append_of_le_length g.len.ge, List.drop_eq_nil_of_le g.len.le, List.nil_append]
        rfl
      rw [eq]
      change _ = (g.x :: r.take k) ++ r.drop k
      rw [List.cons_append, List.take_append_drop]
    · have eq : (t ++ groupOutput U g.x) ++ [.b] = r ++ tagOutput U g.x := by
        rw [List.append_assoc, output_rotate]
        simp [r]
      rw [queue, eq, List.drop_append_of_le_length ht]

private theorem complete (h : Valid k U) (hs : Pending k S)
    (ht : TagHaltsFrom (k + 1) (tagOutput U) (queue k S)) :
    ∃ G : List (TileGroup k), upper G = S ++ lower U G := by
  generalize he : queue k S = q at ht
  induction ht generalizing S with
  | stop hq =>
    have hl := hs.short_or_long.resolve_right (fun hl =>
      hq.not_ge (he ▸ queue_long hl))
    refine ⟨[⟨S, .b, hl⟩], ?_⟩
    simp [upper, lower, TileGroup.row, groupOutput, nearyBody]
  | step step _ ih =>
    subst_vars
    have hl := Undecidability.tagStep_width_le step
    have hs' := hs.short_or_long.resolve_left (by
      intro e
      rw [queue_short e, List.length_singleton] at hl
      have := h.two
      omega)
    obtain ⟨g, t, rfl⟩ := take_block (k := k) (S := S) (by have := h.two; omega)
    obtain ⟨hs'', actual⟩ := advance_queue h g t hs
    obtain ⟨G, hG⟩ := ih hs'' (tagStep_deterministic actual step)
    exact ⟨g :: G, by simp [hG]⟩

private theorem sound (h : Valid k U) (hs : Pending k S) (G : List (TileGroup k))
    (he : upper G = S ++ lower U G) :
    TagHaltsFrom (k + 1) (tagOutput U) (queue k S) := by
  induction G generalizing S with
  | nil =>
    have hlen := hs.1
    have hs' : S = [] := by simpa [upper, lower] using he.symm
    rw [hs', List.length_nil] at hlen
    have := h.two
    omega
  | cons g G ih =>
    rcases hs.short_or_long with hl | hl
    · apply TagHaltsFrom.stop
      rw [queue_short hl, List.length_singleton]
      have := h.two
      omega
    rw [upper_cons, lower_cons] at he
    obtain ⟨t, rfl, e⟩ := split_prefix he (by rw [g.row_length]; have := h.two; omega)
    obtain ⟨hs', step⟩ := advance_queue h g t hs
    rw [← List.append_assoc] at e
    exact .step step (ih hs' e)

/-- The first equality closes a finite computation, regardless of any
subsequent groups in the same solution. -/
theorem pending_iff (h : Valid k U) (hs : Pending k S) :
    (∃ G : List (TileGroup k), upper G = S ++ lower U G) ↔
      TagHaltsFrom (k + 1) (tagOutput U) (queue k S) :=
  ⟨fun ⟨G, he⟩ => sound h hs G he, complete h hs⟩

end Papers.HeineShephard.Machines.Guarded
