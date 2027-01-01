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

public import Papers.HeineShephard.Decidability.Guarded.Basic
public import Papers.HeineShephard.Reduction.Radix.Opening

/-!
# Four binary pairs from guarded tag data

We combine the two codes in §3.1 of Halava–Salo. Each bit pair 00
represents a deletion. Every occurrence of 01 10 ending a long codeword
is preceded by exactly k deletion pairs within that codeword.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Arithmetic.Radix

/-- The two codewords, with 0, a and z already encoded as 00, 01 and 10. -/
def code (k : ℕ) : TagLetter → List Bool
  | .b => List.replicate (2 * k) false ++ [false, true, true, false]
  | .c => [false, true]

/-- Concatenation of codewords. -/
def encode (k : ℕ) (v : List TagLetter) : List Bool := spell (code k) v

/-- Binary pairs in the index order B, D, C, A. -/
def pairs (k : ℕ) (U : List TagLetter) : Tiles × Tiles :=
  (HalavaSalo.top k, HalavaSalo.bottom (encode k U))

/-- Producing all eight binary words is primitive recursive. -/
theorem pairs_primrec (k : ℕ) : Primrec (pairs k) := by
  have he : Primrec (encode k) :=
    (Primrec.list_flatMap Primrec.id ((Primrec.dom_finite (code k)).comp₂ Primrec₂.right)).of_eq
      (fun _ => rfl)
  suffices hp : Primrec₂ fun i U => HalavaSalo.bottom (encode k U) i from
    (Primrec.const (HalavaSalo.top k)).pair (Primrec.fin_curry.mpr hp.swap)
  apply Primrec.fin_curry₁.mpr
  intro i
  fin_cases i
  · exact Primrec.const _
  · exact Primrec.const _
  · exact Primrec.const _
  · exact Primrec.list_append.comp (Primrec.const _) he

@[simp] theorem encode_nil (k : ℕ) : encode k [] = [] := rfl

@[simp] theorem encode_cons (k : ℕ) (x : TagLetter) (v : List TagLetter) :
    encode k (x :: v) = code k x ++ encode k v := rfl

theorem encode_append (k : ℕ) (v w : List TagLetter) :
    encode k (v ++ w) = encode k v ++ encode k w := spell_append _ _ _

private theorem code_head (k : ℕ) (v : List TagLetter) (t : List Bool) :
    encode k v ≠ true :: t := by
  cases v with
  | nil => simp
  | cons x v =>
    cases x with
    | c => simp [code]
    | b => cases h : 2 * k <;> simp [code, h, List.replicate_succ]

private theorem long_ne_short (k m : ℕ) (t : List Bool) (v : List TagLetter) :
    List.replicate m false ++ [false, true, true, false] ++ t ≠
      [false, true] ++ encode k v := by
  cases m with
  | zero => simpa using (code_head k v (false :: t)).symm
  | succ m => cases m <;> simp [List.replicate_succ]

private theorem split_code {k : ℕ} (hk : 0 < k) {u v : List TagLetter} {t : List Bool}
    (h : encode k u ++ t = encode k v) : ∃ w, v = u ++ w ∧ t = encode k w := by
  induction u generalizing v with
  | nil => exact ⟨v, rfl, h⟩
  | cons x u ih =>
    cases v with
    | nil =>
      cases x <;> simp [code] at h
    | cons y v =>
      have he : x = y := by
        obtain ⟨r, hr⟩ : ∃ r, 2 * k = r + 2 := ⟨2 * k - 2, by omega⟩
        cases x <;> cases y <;> first | rfl | simp [code, hr, List.replicate_succ] at h
      subst y
      rw [encode_cons, encode_cons, List.append_assoc] at h
      obtain ⟨w, hw, ht⟩ := ih (List.append_cancel_left h)
      exact ⟨w, by rw [hw]; rfl, ht⟩

theorem suffix_encoded {k : ℕ} (hk : 0 < k) {u v : List TagLetter} {t : List Bool}
    (h : encode k u ++ t = encode k v) : ∃ w, t = encode k w := by
  obtain ⟨w, _, e⟩ := split_code hk h
  exact ⟨w, e⟩

theorem encode_injective {k : ℕ} (hk : 0 < k) : Function.Injective (encode k) := by
  intro u v h
  obtain ⟨w, rfl, hw⟩ := split_code hk ((List.append_nil _).trans h)
  cases w with
  | nil => simp
  | cons x w =>
    cases x <;> simp [code] at hw

private theorem zeros_unique {m n : ℕ} {u v : List Bool}
    (h : List.replicate m false ++ [false, true, true, false] ++ u =
      List.replicate n false ++ [false, true, true, false] ++ v) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => cases n <;> simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => cases m <;> simp [List.replicate_succ] at h
    | succ n =>
      apply congrArg Nat.succ
      apply ih
      simpa only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] using h

/-- The deletion run preceding the first production has exactly k tiles. -/
theorem deletion_count {m k : ℕ} {v : List TagLetter} {t : List Bool}
    (h : List.replicate (2 * m) false ++ [false, true, true, false] ++ t = encode k v) :
    m = k := by
  cases v with
  | nil => simp at h
  | cons x v =>
    cases x with
    | c => exact (long_ne_short _ _ _ _ h).elim
    | b =>
      have he : 2 * m = 2 * k := zeros_unique (v := encode k v) h
      omega

/-- A nonempty string of deletion pairs is never an encoded word. -/
theorem deletions_only {m k : ℕ} {v : List TagLetter}
    (h : List.replicate (2 * m) false = encode k v) : m = 0 := by
  cases v with
  | nil => simpa using h
  | cons x v =>
    have he : true ∈ List.replicate (2 * m) false := by
      rw [h]
      cases x <;> simp [code]
    simp at he

end Papers.HeineShephard.Machines.Guarded
