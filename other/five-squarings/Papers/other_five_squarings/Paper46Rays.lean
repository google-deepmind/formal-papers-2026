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

public import Papers.other_five_squarings.Paper46RaysCore
public import Papers.other_five_squarings.Paper46Poly

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Exact interval bounds for the seventeen normalized Lagrange rays

The degree-sixteen numerator is the product over the other squared
contacts. Each contact interval uses scale D². The product and the k-th
elementary symmetric polynomial consequently have scales (D²)^16 and
(D²)^k. We keep both factors in the comparisons so all 204 endpoints
are certified by integer arithmetic, with no division or rounding in Lean.
-/

namespace Paper46Rays

open Polynomial Finset Paper46Simplex Paper46Weights Paper46Bounds Paper46Rows
open Paper46Bridge Paper46Scalar Paper46Origins Paper46Witness Paper46Poly

private def Q : ℤ := D ^ 2

private def lo (i : Fin 17) (j : Fin 16) : ℤ := lower (i.succAbove j) ^ 2

private def hi (i : Fin 17) (j : Fin 16) : ℤ := upper (i.succAbove j) ^ 2

private def multiply (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => multiply a n * a n

private def den (a : Fin 16 → ℤ) : ℤ :=
  multiply (fun j => a (Fin.ofNat 16 j)) 16

private theorem multiply_eq (a : ℕ → ℤ) (n : ℕ) :
    multiply a n = ∏ j : Fin n, a j.val := by
  induction n with
  | zero => rw [multiply, Fin.prod_univ_zero]
  | succ n ih =>
    rw [multiply, ih]
    exact (Fin.prod_univ_castSucc (fun j : Fin (n + 1) => a j.val)).symm

private theorem den_eq (a : Fin 16 → ℤ) : den a = ∏ j, a j := by
  rw [den, multiply_eq]
  simp only [Fin.ofNat_val_eq_self]

private theorem integer_bounds (k : Fin 6) (i : Fin 17) :
    intRows baseLower k i.succ * den (hi i) * Q ^ k.val ≤
        2 ^ 64 * Q ^ 16 * elem (lo i) k ∧
    2 ^ 64 * Q ^ 16 * elem (hi i) k ≤
        intRows baseUpper k i.succ * den (lo i) * Q ^ k.val := by
  fin_cases i <;> fin_cases k <;> decide +kernel

noncomputable section

private theorem den_bounds {f : Fin 16 → ℝ} {a b : Fin 16 → ℤ}
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, (a i : ℝ) ≤ (Q : ℝ) * f i)
    (hu : ∀ i, (Q : ℝ) * f i ≤ (b i : ℝ)) :
    (den a : ℝ) ≤ (Q : ℝ) ^ 16 * (∏ j, f j) ∧
    (Q : ℝ) ^ 16 * (∏ j, f j) ≤ (den b : ℝ) := by
  have hc : ∀ i, (0 : ℝ) ≤ a i := fun i => by exact_mod_cast ha i
  have he : ∏ j, ((Q : ℝ) * f j) = (Q : ℝ) ^ 16 * ∏ j, f j := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [den_eq, den_eq, Int.cast_prod, Int.cast_prod, ← he]
  exact ⟨prod_le_prod₀ (fun i _ => hc i) (fun i _ => hl i),
    prod_le_prod₀ (fun i _ => (hc i).trans (hl i)) (fun i _ => hu i)⟩

private theorem scaled {q S L U a b l u : ℤ} {v r p : ℝ} {k : ℕ}
    (hq : 0 < q) (hS : 0 < S) (hp : 0 < p) (hL : (0 : ℝ) ≤ L) (hU : (0 : ℝ) ≤ U)
    (hd : (a : ℝ) ≤ (q : ℝ) ^ 16 * p ∧ (q : ℝ) ^ 16 * p ≤ b)
    (hn : (l : ℝ) ≤ (q : ℝ) ^ k * r ∧ (q : ℝ) ^ k * r ≤ u)
    (he : p * v = r)
    (hit : L * b * q ^ k ≤ S * q ^ 16 * l ∧ S * q ^ 16 * u ≤ U * a * q ^ k) :
    (L : ℝ) ≤ (S : ℝ) * v ∧ (S : ℝ) * v ≤ U := by
  have hqr : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have hSr : (0 : ℝ) < S := Int.cast_pos.mpr hS
  refine Paper46Rays.transfer (S := (S : ℝ)) hp (pow_pos hqr 16) (pow_pos hqr k)
    hSr hL hU hn.1 hn.2 hd.1 hd.2 he ?_ ?_
  · exact_mod_cast hit.1
  · exact_mod_cast hit.2

private theorem bound_nonneg (m : Fin 6 → Fin 18 → ℕ) (k : Fin 6) (i : Fin 17) :
    (0 : ℝ) ≤ intRows m k i.succ := by
  rw [intRows, Int.cast_natCast]
  exact Nat.cast_nonneg _

/-- All 102 signed coordinates of the interpolation rays have the
advertised lower and upper endpoints throughout the contact cube. -/
theorem ray_bounds {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (k : Fin 6) (i : Fin 17) :
    (intRows baseLower k i.succ : ℝ) ≤ 2 ^ 64 * coord (ray (contact z) i) k ∧
    2 ^ 64 * coord (ray (contact z) i) k ≤ (intRows baseUpper k i.succ : ℝ) := by
  let f (j : Fin 16) := nodes (contact z) (i.succAbove j)
  have hQ : 0 < Q := sq_pos_of_pos D_pos
  have ha (j : Fin 16) : 0 ≤ lo i j := sq_nonneg _
  have hl (j : Fin 16) : (lo i j : ℝ) ≤ (Q : ℝ) * f j := by
    simpa only [lo, Q, f, Int.cast_pow] using (node_bounds hz (i.succAbove j)).1
  have hu (j : Fin 16) : (Q : ℝ) * f j ≤ hi i j := by
    simpa only [hi, Q, f, Int.cast_pow] using (node_bounds hz (i.succAbove j)).2
  have hd := den_bounds ha hl hu
  have hn := coord_bounds hQ ha hl hu k
  obtain ⟨hm, hx⟩ := contact_geometry z hz
  have hp : 0 < ∏ j, f j := prod_pos fun j _ => sq_pos_of_pos (hx (i.succAbove j)).1
  have he := ray_normalization hm (fun j => (hx j).1) i k
  have h := scaled hQ (by decide : 0 < (2 : ℤ) ^ 64) hp
    (bound_nonneg baseLower k i) (bound_nonneg baseUpper k i) hd hn he (integer_bounds k i)
  simpa only [Int.cast_pow, Int.cast_ofNat] using h

end
end Paper46Rays

end

end Papers.other_five_squarings
