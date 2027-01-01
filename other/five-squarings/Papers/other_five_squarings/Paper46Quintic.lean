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

public import Papers.other_five_squarings.Paper46Limits
public import Mathlib.Algebra.MvPolynomial.CommRing

namespace Papers.other_five_squarings

@[expose] public section

/-!
# An integer quintic test for the six-coefficient obstruction

Each row specifies a linear form in eighteen barycentric variables. Positive
terms of the obstruction use lower rows and negative terms use upper rows.
Only coefficients with exponent sum five enter the test.
-/

namespace Paper46Quintic

open Finset MvPolynomial
open scoped Pointwise

noncomputable section

/-- Linear form with one coefficient per vertex. -/
def linear (c : Fin 18 → ℤ) : MvPolynomial (Fin 18) ℤ :=
  ∑ j, C (c j) * X j

/-- Integer polynomial computed by the lower-coefficient test. Rows run from
degree sixteen down to degree eleven, with signs corrected by alternating parity. -/
def quintic (L U : Fin 6 → Fin 18 → ℤ) : MvPolynomial (Fin 18) ℤ :=
  let v (k : Fin 6) := linear (L k)
  let w (k : Fin 6) := linear (U k)
  (C 1536 * (v 0 ^ 3 * (v 1 * v 4 + v 2 * v 3)) + C 1232 * (v 0 * v 1 ^ 3 * v 2)) -
    (C 2048 * (w 0 ^ 4 * w 5) + C 1344 * (w 0 ^ 2 * (w 1 ^ 2 * w 3 + w 1 * w 2 ^ 2))
      + C 231 * w 1 ^ 5)

private def Homogeneous (p : MvPolynomial (Fin 18) ℤ) (n : ℕ) : Prop :=
  ∀ m ∈ p.support, (∑ j, m j) = n

private theorem homogeneous_C (v : ℤ) : Homogeneous (C v) 0 := by
  intro m hm
  have he : m = 0 := mem_singleton.mp (support_monomial_subset hm)
  simp only [he, FunLike.coe_zero, Pi.zero_apply, sum_const_zero]

private theorem homogeneous_X (j : Fin 18) : Homogeneous (X j) 1 := by
  intro m hm
  rw [support_X, mem_singleton] at hm
  simp [hm, Finsupp.single_apply]

private theorem Homogeneous.add {p q : MvPolynomial (Fin 18) ℤ} {n : ℕ}
    (hp : Homogeneous p n) (hq : Homogeneous q n) : Homogeneous (p + q) n := by
  intro m hm
  rcases mem_union.mp (support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private theorem Homogeneous.sub {p q : MvPolynomial (Fin 18) ℤ} {n : ℕ}
    (hp : Homogeneous p n) (hq : Homogeneous q n) : Homogeneous (p - q) n := by
  intro m hm
  rcases mem_union.mp (support_sub (Fin 18) p q hm) with h | h
  · exact hp m h
  · exact hq m h

private theorem Homogeneous.mul {p q : MvPolynomial (Fin 18) ℤ} {n k : ℕ}
    (hp : Homogeneous p n) (hq : Homogeneous q k) : Homogeneous (p * q) (n + k) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  simp only [add_apply, Finset.sum_add_distrib, hp a ha, hq b hb]

private theorem Homogeneous.pow_one_degree {p : MvPolynomial (Fin 18) ℤ}
    (hp : Homogeneous p 1) (k : ℕ) : Homogeneous (p ^ k) k := by
  induction k with
  | zero =>
    rw [pow_zero]
    simpa only [map_one] using homogeneous_C 1
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hp

private theorem homogeneous_linear (c : Fin 18 → ℤ) : Homogeneous (linear c) 1 := by
  intro m hm
  unfold linear at hm
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (support_sum hm)
  exact ((homogeneous_C (c j)).mul (homogeneous_X j)) m hj

/-- The coefficient test need only consider a single homogeneous degree. -/
theorem quintic_degree (L U : Fin 6 → Fin 18 → ℤ)
    (m : Fin 18 →₀ ℕ) (hm : m ∈ (quintic L U).support) : (∑ j, m j) = 5 := by
  have l (k : Fin 6) := homogeneous_linear (L k)
  have u (k : Fin 6) := homogeneous_linear (U k)
  have ha := (homogeneous_C 1536).mul (((l 0).pow_one_degree 3).mul
    (((l 1).mul (l 4)).add ((l 2).mul (l 3))))
  have hb := (homogeneous_C 1232).mul (((l 0).mul ((l 1).pow_one_degree 3)).mul (l 2))
  have hc := (homogeneous_C 2048).mul (((u 0).pow_one_degree 4).mul (u 5))
  have hd := (homogeneous_C 1344).mul (((u 0).pow_one_degree 2).mul
    ((((u 1).pow_one_degree 2).mul (u 3)).add ((u 1).mul ((u 2).pow_one_degree 2))))
  have he := (homogeneous_C 231).mul ((u 1).pow_one_degree 5)
  exact ((ha.add hb).sub ((hc.add hd).add he)) m hm

/-- Evaluate integer multivariate coefficients at real barycentric weights. -/
def atPoint (a : Fin 18 → ℝ) : MvPolynomial (Fin 18) ℤ →+* ℝ :=
  (MvPolynomial.eval a).comp (MvPolynomial.map (Int.castRingHom ℝ))

private theorem atPoint_C (a : Fin 18 → ℝ) (c : ℤ) : atPoint a (C c) = (c : ℝ) := by
  rw [atPoint, RingHom.comp_apply, MvPolynomial.map_C, eval_C]
  rfl

theorem atPoint_linear (a : Fin 18 → ℝ) (c : Fin 18 → ℤ) :
    atPoint a (linear c) = ∑ j, (c j : ℝ) * a j := by
  rw [linear, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, atPoint_C, atPoint, RingHom.comp_apply, MvPolynomial.map_X, eval_X]

private theorem positive_eval {p : MvPolynomial (Fin 18) ℝ}
    (hp : ∀ m ∈ p.support, 0 ≤ p.coeff m)
    (hpure : ∀ i, 0 < p.coeff (Finsupp.single i 5))
    {a : Fin 18 → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : ∑ j, a j = 1) :
    0 < MvPolynomial.eval a p := by
  have hsum : 0 < ∑ j, a j := by rw [hs]; exact zero_lt_one
  obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg (fun j _ => ha j)).mp hsum
  rw [MvPolynomial.eval_eq']
  refine sum_pos' (fun m hm => mul_nonneg (hp m hm)
    (prod_nonneg fun j _ => pow_nonneg (ha j) _)) ?_
  refine ⟨Finsupp.single i 5, MvPolynomial.mem_support_iff.mpr (hpure i).ne',
    mul_pos (hpure i) ?_⟩
  rw [prod_eq_single i]
  · exact pow_pos hi _
  · intro j _ hji
    rw [Finsupp.single_eq_of_ne hji, pow_zero]
  · exact fun h => (h (mem_univ i)).elim

/-- A positive integer coefficient for every degree-five exponent suffices,
including faces of the simplex where some of the weights vanish. -/
theorem quintic_positive {L U : Fin 6 → Fin 18 → ℤ}
    (hc : ∀ m : Fin 18 →₀ ℕ, (∑ j, m j) = 5 → 0 < (quintic L U).coeff m)
    {a : Fin 18 → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : ∑ j, a j = 1) :
    0 < atPoint a (quintic L U) := by
  let f := Int.castRingHom ℝ
  have hcast (m : Fin 18 →₀ ℕ) (hm : (∑ j, m j) = 5) :
      0 < (MvPolynomial.map f (quintic L U)).coeff m := by
    rw [MvPolynomial.coeff_map]
    change 0 < ((quintic L U).coeff m : ℝ)
    exact_mod_cast hc m hm
  refine positive_eval (p := MvPolynomial.map f (quintic L U)) ?_ ?_ ha hs
  · exact fun m hm => (hcast m (quintic_degree L U m
      (MvPolynomial.support_map_subset f _ hm))).le
  · exact fun i => hcast _ (by simp [Finsupp.single_apply])

end
end Paper46Quintic

end

end Papers.other_five_squarings
