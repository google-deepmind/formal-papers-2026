module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PolyOption

/-!
# Linear-size list encodings and their lexicographic order
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

section

variable {A : Type} [Store A]

/-- Lists are right spines, one node per entry. -/
@[expose] def pack : List A → Word
  | [] => .nil
  | a :: xs => .pair (code a) (pack xs)

/-- Store each list element once. -/
instance : Store (List A) := ⟨pack⟩

theorem code_nil : code ([] : List A) = .nil := rfl

theorem code_cons (a : A) (xs : List A) : code (a :: xs) = .pair (code a) (code xs) := rfl

instance [Separates A] : Separates (List A) where
  inj := by
    intro l r h
    induction l generalizing r with
    | nil => cases r <;> first | rfl | contradiction
    | cons a l ih =>
      cases r with
      | nil => contradiction
      | cons b r =>
        rw [code_cons, code_cons, Word.pair.injEq, Separates.inj.eq_iff] at h
        exact congrArg₂ List.cons h.1 (ih h.2)

instance [LinearOrder A] [Ordered A] : Ordered (List A) where
  strict := by
    intro l r h
    change List.Lex (· < ·) l r at h
    induction h with
    | nil => exact Word.nil_lt _ _
    | rel h => exact Word.pair_lt.mpr (.inl (Ordered.strict h))
    | cons _ ih => exact Word.pair_lt.mpr (.inr ⟨rfl, ih⟩)

theorem size_nil : (code ([] : List A)).size = 1 := rfl

theorem size_cons (a : A) (l : List A) :
    (code (a :: l)).size = (code a).size + (code l).size + 1 := rfl

theorem length_le (l : List A) : l.length ≤ (code l).size := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => rw [List.length_cons, size_cons]; omega

theorem size_mem {a : A} {l : List A} (h : a ∈ l) : (code a).size ≤ (code l).size := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [size_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact (ih h).trans (by omega)

theorem size_suffix {l r : List A} (h : r <:+ l) : (code r).size ≤ (code l).size := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact le_rfl
  | cons a t ih => rw [List.cons_append, size_cons]; omega

theorem size_list (l : List A) (b : ℕ) (h : ∀ a ∈ l, (code a).size ≤ b) :
    (code l).size ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => simp [size_nil]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun u hu ↦ h u (List.mem_cons_of_mem a hu))
    rw [List.length_cons, size_cons, Nat.succ_mul]
    omega

end

variable {Γ : World} {A : Γ → Type} [∀ i, Store (A i)]
  {x : ∀ i, A i} {l r : ∀ i, List (A i)}

theorem Fast.nil (Γ : World) (A : Γ → Type) [∀ i, Store (A i)] :
    Fast Γ (fun i ↦ ([] : List (A i))) := Builds.empty Γ

theorem Fast.cons (hx : Fast Γ x) (hl : Fast Γ l) : Fast Γ (fun i ↦ x i :: l i) :=
  hx.raw.pair hl.raw

theorem Fits.cons (hx : Fits Γ x) (hl : Fits Γ l) : Fits Γ (fun i ↦ x i :: l i) :=
  (Small.add hx hl).add (.const Γ 1)

theorem Fits.length (hl : Fits Γ l) : Small Γ (fun i ↦ (l i).length) :=
  Small.mono hl fun i ↦ length_le (l i)

theorem Fits.mem (hl : Fits Γ l) (h : ∀ i, x i ∈ l i) : Fits Γ x :=
  Small.mono hl fun i ↦ size_mem (h i)

theorem Fits.suffix (hl : Fits Γ l) (h : ∀ i, r i <:+ l i) : Fits Γ r :=
  Small.mono hl fun i ↦ size_suffix (h i)

end

end

end Papers.arxiv_2611_05981.Time
