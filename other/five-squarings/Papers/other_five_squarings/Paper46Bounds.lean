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

public import Papers.other_five_squarings.Paper46Simplex
public import Papers.other_five_squarings.Paper46Quintic
public import Mathlib.Tactic.GCongr

namespace Papers.other_five_squarings

@[expose] public section

/-!
# From integer coefficient boxes to separation on a whole simplex

Coordinates are (a,-b,c,-d,e,-f) in descending degree order. Lower
and upper bounds use the same positive scale at all eighteen vertices.
-/

namespace Paper46Bounds

open Polynomial Finset Paper46Simplex Paper46Quintic Paper46Closure

noncomputable section

/-- Sign-adjusted leading coefficient number k, starting at degree sixteen. -/
def coord (p : ℝ[X]) (k : Fin 6) : ℝ :=
  (-1 : ℝ) ^ k.val * p.coeff (16 - k.val)

/-- Evaluation of six integer rows at the barycentric weights. -/
def rows (L : Fin 6 → Fin 18 → ℤ) (a : Fin 18 → ℝ) (k : Fin 6) : ℝ :=
  ∑ j, (L k j : ℝ) * a j

private def positivePart (y : Fin 6 → ℝ) : ℝ :=
  1536 * (y 0 ^ 3 * (y 1 * y 4 + y 2 * y 3)) + 1232 * (y 0 * y 1 ^ 3 * y 2)

private def negativePart (y : Fin 6 → ℝ) : ℝ :=
  2048 * (y 0 ^ 4 * y 5) + 1344 * (y 0 ^ 2 * (y 1 ^ 2 * y 3 + y 1 * y 2 ^ 2)) +
    231 * y 1 ^ 5

private theorem positivePart_mono {y z : Fin 6 → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hle : ∀ i, y i ≤ z i) : positivePart y ≤ positivePart z := by
  have a := hy 0
  have b := hy 1
  have c := hy 2
  have d := hy 3
  have e := hy 4
  have a' := a.trans (hle 0)
  have b' := b.trans (hle 1)
  have c' := c.trans (hle 2)
  have d' := d.trans (hle 3)
  have e' := e.trans (hle 4)
  unfold positivePart
  gcongr <;> exact hle _

private theorem negativePart_mono {y z : Fin 6 → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hle : ∀ i, y i ≤ z i) : negativePart y ≤ negativePart z := by
  have a := hy 0
  have b := hy 1
  have c := hy 2
  have d := hy 3
  have f := hy 5
  have a' := a.trans (hle 0)
  have b' := b.trans (hle 1)
  have c' := c.trans (hle 2)
  have d' := d.trans (hle 3)
  have f' := f.trans (hle 5)
  unfold negativePart
  gcongr <;> exact hle _

private theorem eval_quintic (L U : Fin 6 → Fin 18 → ℤ) (a : Fin 18 → ℝ) :
    atPoint a (quintic L U) = positivePart (rows L a) - negativePart (rows U a) := by
  have hC (c : ℤ) : atPoint a (MvPolynomial.C c) = (c : ℝ) := by
    rw [atPoint, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
    rfl
  simp only [quintic, map_add, map_sub, map_mul, map_pow, hC, Int.cast_ofNat,
    atPoint_linear, rows, positivePart, negativePart]

private theorem coord_scaled (p : ℝ[X]) (s : ℝ) :
    positivePart (fun k => s * coord p k) - negativePart (fun k => s * coord p k) =
      s ^ 5 * obstruction p := by
  norm_num [positivePart, negativePart, coord, obstruction, obstructionPoly]
  ring

theorem coord_blend (v : Fin 18 → ℝ[X]) (a : Fin 18 → ℝ) (s : ℝ) (k : Fin 6) :
    s * coord (blend v a) k = ∑ j, (s * coord (v j) k) * a j := by
  simp only [coord, blend, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem bound_rows {v : Fin 18 → ℝ[X]} {a : Fin 18 → ℝ}
    {L U : Fin 6 → Fin 18 → ℤ} {s : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ k j, (L k j : ℝ) ≤ s * coord (v j) k ∧ s * coord (v j) k ≤ (U k j : ℝ))
    (k : Fin 6) :
    rows L a k ≤ s * coord (blend v a) k ∧ s * coord (blend v a) k ≤ rows U a k := by
  rw [coord_blend, rows, rows]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb k i).1 (ha i),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb k i).2 (ha i)⟩

/-- Soundness of the lower-coefficient test. Both input arrays are integer
endpoints for the sign-adjusted, scaled coordinates. The last arithmetic
test is restricted to the degree-five index set. -/
theorem obstruction_pos_of_boxes {v : Fin 18 → ℝ[X]} {a : Fin 18 → ℝ}
    {L U : Fin 6 → Fin 18 → ℤ} {s : ℝ}
    (hs : 0 < s) (hL : ∀ k j, 0 ≤ L k j)
    (hb : ∀ k j, (L k j : ℝ) ≤ s * coord (v j) k ∧ s * coord (v j) k ≤ (U k j : ℝ))
    (hc : ∀ m : Fin 18 →₀ ℕ, (∑ j, m j) = 5 → 0 < (quintic L U).coeff m)
    (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1) :
    0 < obstruction (blend v a) := by
  have hrow (k : Fin 6) : 0 ≤ rows L a k := by
    exact sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hL k j) (ha j)
  have hbound := bound_rows ha hb
  let y (k : Fin 6) := s * coord (blend v a) k
  have hy (k : Fin 6) : 0 ≤ y k := (hrow k).trans (hbound k).1
  have hpos := quintic_positive hc ha hsum
  rw [eval_quintic] at hpos
  have hlow : positivePart (rows L a) ≤ positivePart y :=
    positivePart_mono hrow fun k => (hbound k).1
  have hupp : negativePart y ≤ negativePart (rows U a) :=
    negativePart_mono hy fun k => (hbound k).2
  have hstrict : 0 < positivePart y - negativePart y :=
    hpos.trans_le (sub_le_sub hlow hupp)
  rw [show positivePart y - negativePart y = s ^ 5 * obstruction (blend v a) from
    coord_scaled _ _] at hstrict
  exact pos_of_mul_pos_right hstrict (pow_pos hs 5).le

/-- A zero-obstruction point in the convex hull forces a nonpositive integer
coefficient whenever the signed vertex enclosures hold. -/
theorem nonpositive_coefficient {v : Fin 18 → ℝ[X]} {a : Fin 18 → ℝ}
    {L U : Fin 6 → Fin 18 → ℤ} {s : ℝ}
    (hs : 0 < s) (hL : ∀ k j, 0 ≤ L k j)
    (hb : ∀ k j, (L k j : ℝ) ≤ s * coord (v j) k ∧ s * coord (v j) k ≤ (U k j : ℝ))
    (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1) (hz : obstruction (blend v a) = 0) :
    ∃ m : Fin 18 →₀ ℕ, (∑ j, m j) = 5 ∧ (quintic L U).coeff m ≤ 0 := by
  by_contra hn
  have hc (m : Fin 18 →₀ ℕ) (hm : (∑ j, m j) = 5) : 0 < (quintic L U).coeff m :=
    lt_of_not_ge fun h => hn ⟨m, hm, h⟩
  exact (obstruction_pos_of_boxes hs hL hb hc ha hsum).ne' hz

end
end Paper46Bounds

end

end Papers.other_five_squarings
