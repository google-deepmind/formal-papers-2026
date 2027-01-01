/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Bounds

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Signed leading coefficients at sixteen real roots

An integer Vieta recurrence computes each elementary symmetric polynomial
in the lower and upper endpoints of the scaled roots. All products at
order k carry the same scale Q^k. Thus no intermediate rounding is needed.
-/

namespace Paper46Poly

open Polynomial Finset Paper46Bounds

/-- Update the elementary symmetric sums after adjoining the integer u. -/
def step (u : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => a (k + 1) + u * a k

/-- Successive elementary symmetric sums, starting from the empty list. -/
def table (u : Fin 16 → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => step (u (Fin.ofNat 16 n)) (table u n)

/-- The elementary symmetric sum of order k in all sixteen entries. -/
def elem (u : Fin 16 → ℤ) (k : Fin 6) : ℤ := table u 16 k.val

private theorem table_nonneg {lo : Fin 16 → ℤ} (hlo : ∀ i, 0 ≤ lo i) (n k : ℕ) :
    0 ≤ table lo n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [table]
  | succ n ih =>
    cases k with
    | zero => rw [table, step]; exact zero_le_one
    | succ k =>
      rw [table, step]
      exact add_nonneg (ih (k + 1)) (mul_nonneg (hlo _) (ih k))

theorem elem_nonneg {lo : Fin 16 → ℤ} (hlo : ∀ i, 0 ≤ lo i) (k : Fin 6) :
    0 ≤ elem lo k :=
  table_nonneg hlo 16 k.val

noncomputable section

private def partialProduct (f : Fin 16 → ℝ) (n : ℕ) : ℝ[X] :=
  ∏ j : Fin n, (X - C (f (Fin.ofNat 16 j.val)))

private theorem partial_succ (f : Fin 16 → ℝ) (n : ℕ) :
    partialProduct f (n + 1) = partialProduct f n * (X - C (f (Fin.ofNat 16 n))) := by
  unfold partialProduct
  simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private theorem top (f : Fin 16 → ℝ) (n : ℕ) :
    (partialProduct f n).coeff n = 1 := by
  let v : Fin n → ℝ := fun j => f (Fin.ofNat 16 j.val)
  have hd : (partialProduct f n).natDegree = n := by
    change (Lagrange.nodal univ v).natDegree = n
    rw [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hm : (partialProduct f n).Monic := monic_prod_X_sub_C v univ
  have hc : (partialProduct f n).coeff (partialProduct f n).natDegree = 1 := hm
  rwa [hd] at hc

private def leading (q : ℝ) (f : Fin 16 → ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then (-q) ^ k * (partialProduct f n).coeff (n - k) else 0

private theorem leading_zero (q : ℝ) (f : Fin 16 → ℝ) (n : ℕ) :
    leading q f n 0 = 1 := by
  simp [leading, top]

private theorem leading_step (q : ℝ) (f : Fin 16 → ℝ) (n k : ℕ) :
    leading q f (n + 1) (k + 1) =
      leading q f n (k + 1) + (q * f (Fin.ofNat 16 n)) * leading q f n k := by
  unfold leading
  rcases lt_trichotomy k n with h | h | h
  · rw [ite_eq_left (by omega : k + 1 ≤ n + 1), ite_eq_left (by omega : k + 1 ≤ n),
      ite_eq_left h.le, partial_succ, show n + 1 - (k + 1) = n - (k + 1) + 1 by omega,
      show n - k = n - (k + 1) + 1 by omega, coeff_mul_X_sub_C, pow_succ]
    ring
  · subst k
    rw [ite_eq_left (le_refl _), ite_eq_right (by omega : ¬ n + 1 ≤ n), ite_eq_left (le_refl _),
      Nat.sub_self, Nat.sub_self, partial_succ, mul_sub, coeff_sub, coeff_mul_X_zero,
      coeff_mul_C, pow_succ]
    ring
  · rw [ite_eq_right (by omega : ¬ k + 1 ≤ n + 1), ite_eq_right (by omega : ¬ k + 1 ≤ n),
      ite_eq_right (by omega : ¬ k ≤ n), mul_zero, add_zero]

private theorem prefix_bounds {f : Fin 16 → ℝ} {lo hi : Fin 16 → ℤ} {q : ℝ}
    (hlo : ∀ i, 0 ≤ lo i)
    (hl : ∀ i, (lo i : ℝ) ≤ q * f i) (hu : ∀ i, q * f i ≤ (hi i : ℝ))
    (n k : ℕ) :
    (table lo n k : ℝ) ≤ leading q f n k ∧ leading q f n k ≤ (table hi n k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [table, leading_zero]
    | succ k => simp [table, leading]
  | succ n ih =>
    cases k with
    | zero => simp [table, step, leading_zero]
    | succ k =>
      let i := Fin.ofNat 16 n
      have ha : (0 : ℝ) ≤ lo i := by exact_mod_cast hlo i
      have hb : (0 : ℝ) ≤ table lo n k := by exact_mod_cast table_nonneg hlo n k
      rw [leading_step]
      simp only [table, step, Int.cast_add, Int.cast_mul]
      exact ⟨add_le_add (ih (k + 1)).1
          (mul_le_mul (hl i) (ih k).1 hb (ha.trans (hl i))),
        add_le_add (ih (k + 1)).2
          (mul_le_mul (hu i) (ih k).2 (hb.trans (ih k).1) ((ha.trans (hl i)).trans (hu i)))⟩

/-- Enclose all six sign-corrected leading coefficients. Neither simplicity
nor ordering of the sixteen roots is required. -/
theorem coord_bounds {f : Fin 16 → ℝ} {lo hi : Fin 16 → ℤ} {Q : ℤ}
    (_hQ : 0 < Q) (hlo : ∀ i, 0 ≤ lo i)
    (hl : ∀ i, (lo i : ℝ) ≤ (Q : ℝ) * f i)
    (hu : ∀ i, (Q : ℝ) * f i ≤ (hi i : ℝ)) (k : Fin 6) :
    (elem lo k : ℝ) ≤ (Q : ℝ) ^ k.val * coord (∏ i : Fin 16, (X - C (f i))) k ∧
    (Q : ℝ) ^ k.val * coord (∏ i : Fin 16, (X - C (f i))) k ≤ (elem hi k : ℝ) := by
  have h := prefix_bounds hlo hl hu 16 k.val
  rw [leading, ite_eq_left (by omega : k.val ≤ 16)] at h
  have he : partialProduct f 16 = ∏ i : Fin 16, (X - C (f i)) := by
    simp only [partialProduct, Fin.ofNat_val_eq_self]
  rw [he, show -(Q : ℝ) = (Q : ℝ) * (-1) by ring, mul_pow, mul_assoc] at h
  exact h

end
end Paper46Poly

end

end Papers.other_five_squarings
