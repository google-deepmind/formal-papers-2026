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

public import Papers.arxiv_2611_05981.PolyChoice
public import Mathlib.Data.Nat.Log

/-!
# Binary row addresses for the local machine
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Time

variable {d n a b : ℕ}

/-- Fixed length binary keys, with the least significant bit on the right. -/
@[expose] def binary : ℕ → ℕ → Word
  | 0, _ => .nil
  | d + 1, a => .pair (binary d (a / 2)) (.bit (decide (a % 2 = 1)))

/-- Read a binary address. This operation is used only by the record store. -/
@[expose] def number : Word → ℕ
  | .nil => 0
  | .pair x y => 2 * number x + if y.test then 1 else 0

theorem binary_size (d a : ℕ) : (binary d a).size ≤ 4 * d + 1 := by
  induction d generalizing a with
  | zero => exact le_rfl
  | succ d ih =>
    rw [binary, Word.size]
    have := Word.size_bit (decide (a % 2 = 1))
    have := ih (a / 2)
    omega

theorem number_binary (ha : a < 2 ^ d) : number (binary d a) = a := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at ha
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).symm
  | succ d ih =>
    rw [pow_succ] at ha
    rw [binary, number, ih (by omega), Word.test_bit]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem binary_strict (hab : a < b) (hb : b < 2 ^ d) : binary d a < binary d b := by
  induction d generalizing a b with
  | zero => rw [pow_zero] at hb; omega
  | succ d ih =>
    rw [pow_succ] at hb
    rw [binary, binary, Word.pair_lt]
    rcases (Nat.div_le_div_right hab.le (c := 2)).eq_or_lt with he | hl
    · right
      refine ⟨congrArg _ he, ?_⟩
      rw [show a % 2 = 0 by omega, show b % 2 = 1 by omega]
      exact Word.nil_lt _ _
    · exact Or.inl (ih hl (by omega))

/-- The width of an address in a table with n rows. -/
@[expose] def width (n : ℕ) := Nat.log 2 n + 1

theorem below (i : Fin n) : i.val < 2 ^ width n :=
  i.isLt.trans (Nat.lt_pow_succ_log_self (by decide) _)

/-- The local machine stores addresses as logarithmic size words. -/
scoped instance (priority := high) {n : ℕ} : Store (Fin n) :=
  ⟨fun i ↦ binary (width n) i.val⟩

scoped instance (priority := high) {n : ℕ} : Ordered (Fin n) where
  strict := fun _ b h ↦ binary_strict (Fin.lt_def.mp h) (below b)

theorem read_code (i : Fin n) : number (code i) = i.val :=
  number_binary (below i)

theorem size_code (i : Fin n) : (code i).size ≤ 4 * width n + 1 :=
  binary_size ..

end

end

end Papers.arxiv_2611_05981.LocalTime
