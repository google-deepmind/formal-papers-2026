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

public import Papers.HeineShephard.Decidability.Guarded.Waiting

/-!
# Correctness of the cyclic simulation

Cook's encoding of the terminal two-tag queue reaches the exact singleton
pulse. At that pulse the halt block has only pads ahead of and behind it.
For the converse every ordinary block makes strict progress, even in a
queue consisting entirely of pads.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

namespace Program

variable {p : ℕ} (C : CyclicTag p) (h : Fin p) (w : List Bool)

theorem simulate (hp : 2 ≤ p) {z : CyclicTag.Config p}
    (path : C.FiringAvoidingReaches h ⟨w, ⟨0, by omega⟩⟩ z) :
    ∃ X, Ordinary X ∧ bits X = z.data ∧
      Relation.ReflTransGen (step C h w) (start C h w) (queue C h w z.phase X) := by
  induction path with
  | refl =>
    obtain ⟨ho, he⟩ := initial_bits C h w
    exact ⟨_, ho, he, (begin_run C h w hp).to_reflTransGen⟩
  | tail _ st ih =>
    obtain ⟨X, ho, he, hr⟩ := ih
    cases st with
    | advance i b t hb =>
      obtain ⟨Y, e, Z, rfl, hs, hz, ht⟩ := split_bit ho he
      obtain ⟨W, hw, hw'⟩ := wait_pads C h w hp i hs ((.bit b, e) :: Z)
      obtain ⟨ho', he'⟩ := emitted_bit C h w i b e hb
      have hstep := read C h w hp i (x := (.bit b, e)) (by simp) (Z ++ W)
      refine ⟨_, ordinary_append.mpr ⟨ordinary_append.mpr ⟨hz, hw.1⟩, ho'⟩, ?_,
        (hr.trans hw').trans hstep.to_reflTransGen⟩
      rw [bits_append, bits_append, hw.2, List.append_nil, ht, he']

/-- A final true pulse with no remaining data bit triggers the odd-track drain. -/
theorem halts (hp : 2 ≤ p)
    (path : C.FiringAvoidingReaches h ⟨w, ⟨0, by omega⟩⟩ ⟨[true], h⟩) :
    TagHaltsFrom (24 * p) (tagOutput (output C h w)) (start C h w) := by
  obtain ⟨X, ho, he, hr⟩ := simulate C h w hp path
  obtain ⟨Y, e, Z, rfl, hs, hz, ht⟩ := split_bit ho he
  obtain ⟨W, hw, hw'⟩ := wait_pads C h w hp h hs ((.bit true, e) :: Z)
  have hstep := read C h w hp h (x := (.bit true, e)) (by simp) (Z ++ W)
  apply tagHaltsFrom_of_reaches ((hr.trans hw').trans hstep.to_reflTransGen)
  have hh : ∃ (A : List Block) (r : Bool) (B : List Block),
      emitted C h w h (.bit true, e) = A ++ (.halt,r) :: B ∧
      Ordinary A ∧ bits A = [] ∧ Ordinary B := by
    unfold emitted
    rw [message, ite_eq_left rfl]
    exact halt_pack _ _ _
  obtain ⟨A, r, B, ha, ho', he', hb⟩ := hh
  have hfirst : Silent (Z ++ W ++ A) := (Silent.append ⟨hz, ht⟩ hw).append ⟨ho', he'⟩
  rw [ha, ← List.append_assoc]
  obtain ⟨W', hw'', hreach⟩ := wait_pads C h w hp (CyclicTag.shift h 1) hfirst ((.halt, r) :: B)
  exact tagHaltsFrom_of_reaches hreach (drain C h w hp _ (ordinary_append.mpr ⟨hb, hw''.1⟩) r)

/-- A tag computation can terminate only if the cyclic program fires. -/
theorem fires (hp : 2 ≤ p)
    (ht : TagHaltsFrom (24 * p) (tagOutput (output C h w)) (start C h w)) :
    ∃ z, C.FiringAvoidingReaches h ⟨w, ⟨0, by omega⟩⟩ z ∧ CyclicTag.FiresAt h z := by
  by_contra hn
  let alive (u : List TagLetter) := ∃ i X, u = queue C h w i X ∧ X ≠ [] ∧ Ordinary X ∧
    C.FiringAvoidingReaches h ⟨w, ⟨0, by omega⟩⟩ ⟨bits X, i⟩
  have ha : alive (queue C h w ⟨0, by omega⟩ (initial C h w)) := by
    obtain ⟨ho, he⟩ := initial_bits C h w
    refine ⟨_, _, rfl, pack_ne_nil _ _ _ _, ho, ?_⟩
    rw [he]
  have hh := tagHaltsFrom_after_reaches (begin_run C h w hp).to_reflTransGen ht
  refine not_tagHaltsFrom_of_transGen_progress alive ?_ ha hh
  rintro _ ⟨i, X, rfl, hx, ho, hr⟩
  cases X with
  | nil => contradiction
  | cons x X =>
    obtain ⟨hy, hX⟩ := ordinary_cons.mp ho
    have hg := read C h w hp i hy X
    refine ⟨_, ⟨_, _, rfl, ?_, ?_⟩, hg⟩
    · exact fun he => pack_ne_nil _ _ _ _ (List.append_eq_nil_iff.mp he).2
    rcases x with ⟨a, e⟩
    cases a with
    | halt => exact (hy rfl).elim
    | pad l =>
      have he := emitted_pad C h w i l e
      refine ⟨ordinary_append.mpr ⟨hX, he.1⟩, ?_⟩
      rw [bits_append, he.2, List.append_nil]
      exact hr
    | bit b =>
      have hb : b = true → i ≠ h := by
        rintro rfl rfl
        exact hn ⟨_, hr, bits X, rfl, rfl⟩
      obtain ⟨he, hu⟩ := emitted_bit C h w i b e hb
      refine ⟨ordinary_append.mpr ⟨hX, he⟩, ?_⟩
      rw [bits_append, hu]
      exact hr.tail (.advance i b (bits X) hb)

end Program

end Papers.HeineShephard.Machines.Guarded
