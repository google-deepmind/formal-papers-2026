module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.Rank3PlaneGeometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic & Combinatorial Core of Critical Curve Collapse (`Theorem A1-MAIN`) and `Theorem L2-1`

This module formalizes unconditionally (under standard Lean axioms `[propext, Classical.choice,
Quot.sound]`, with zero external algebraic-geometry axioms) the exact algebraic and combinatorial
core behind the critical `(1 / 3, 1 / 3)` curve-collapse refutation (`Theorem A1-MAIN`) and the
explicit Rank-3 semiprime-only barrier (`Theorem L2-1`):

* `Papers.rank2_umans_wang_refutation.siegel_exponent_P2_rat` / `siegel_exponent_P2` and
  `siegel_exponent_P3_rat` / `siegel_exponent_P3`: exact Siegel auxiliary-polynomial exponent
  identities `k / ((k + 2)(k + 1)/2 - 1) = 2 / (k + 3)` in `P^2` and
  `k / ((k + 3)(k + 2)(k + 1)/6 - 1) = 6 / (k^2 + 6k + 11)` in `P^3`.
* `Papers.rank2_umans_wang_refutation.degree_one_pencil_collapse`: exact `d = 1` pencil lemma
  showing that projectively distinct pairwise lattice-intersecting lines in `[0, L)^2` lying on a
  hyperplane `u A + v B - w C = 0` (`(u, v, w) ≠ 0`) have `|S'| ≤ 1` or concur at a single lattice
  point in `[0, L)^2`, hence point-packing weight `W(S') ≤ 1`.
* `Papers.rank2_umans_wang_refutation.central_conic_bilinear_coprime`: exact `d = 2` central conic
  bilinear coprimality `gcd(p₁, q₁) = 1 ∧ gcd(p₂, q₂) = 1 → gcd(p₁ p₂, p₁ q₂ + p₂ q₁, q₁ q₂) = 1`.
* `Papers.rank2_umans_wang_refutation.padic_K2_union_K2_outlier_collapse`: exact `d = 2` `p`-adic
  `K₂ ∪ K₂` outlier collapse lemma showing that any `S ⊆ ℤ` (`S.card ≠ 3`) with
  `p ^ e ∣ (x₁ - y₁) * (x₂ - y₂)` for all pairwise distinct `x₁, x₂, y₁, y₂ ∈ S` has at least
  `|S| - 1` elements in a single residue class modulo `p ^ ⌈e / 2⌉`.
* `Papers.rank2_umans_wang_refutation.one_separated_product_span_ge`,
  `one_separated_finset_card_le`, and `one_separated_half_weight_le`: exact 1-separated product
  span lower bound `span({z_i z_j : i ≠ j}) ≥ (M' / 2 - 1)(M' - 3)` yielding
  `|S'| ≤ √(2 L) + 3` and `W(S') ≤ (√2 / 2) √L + 3 / 2`.
* `Papers.rank2_umans_wang_refutation.rank3_semiprime_barrier_identity` and
  `rank3_semiprime_box_embedding` (**Theorem L2-1**): exact semiprime factorization
  `t^2 + t s (i + j) + s^2 (i j) = (t + i s)(t + j s)` and explicit Rank-3 box embedding achieving
  100% coverage of all `(2 K + 1)^2` semiprimes `(t + i s)(t + j s)` (`|i|, |j| ≤ K`).
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### 1. Exact Siegel Exponent Identities in `P^2` and `P^3` -/

private theorem two_dvd_mul_succ (k : ℕ) : 2 ∣ (k + 2) * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 3) * (m + 1), by ring⟩

private theorem six_dvd_mul_three_consec (k : ℕ) : 6 ∣ (k + 3) * (k + 2) * (k + 1) := by
  induction k with
  | zero => exact ⟨1, by decide⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    rcases two_dvd_mul_succ (k + 1) with ⟨r, hr⟩
    refine ⟨m + r, ?_⟩
    have hstep : (k + 1 + 3) * (k + 1 + 2) * (k + 1 + 1) =
        (k + 3) * (k + 2) * (k + 1) + 3 * ((k + 1 + 2) * (k + 1 + 1)) := by ring
    rw [hstep, hm, hr]; ring

/-- Exact `P^2` Siegel auxiliary-polynomial exponent identity over `ℚ`:
`k / ((k + 2)(k + 1)/2 - 1) = 2 / (k + 3)` for every `k ≥ 1`. -/
theorem siegel_exponent_P2_rat {k : ℕ} (hk : 1 ≤ k) :
    (k : ℚ) / ((((k + 2) * (k + 1) / 2 : ℕ) : ℚ) - 1) = 2 / ((k : ℚ) + 3) := by
  have hdvd : 2 ∣ (k + 2) * (k + 1) := two_dvd_mul_succ k
  have hdiv : (((k + 2) * (k + 1) / 2 : ℕ) : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) / 2 := by
    have hmul : 2 * ((k + 2) * (k + 1) / 2) = (k + 2) * (k + 1) := Nat.mul_div_cancel' hdvd
    have hq : (2 : ℚ) * (((k + 2) * (k + 1) / 2 : ℕ) : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) := by
      exact_mod_cast hmul
    linarith
  rw [hdiv]
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk3_ne : (k : ℚ) + 3 ≠ 0 := by positivity
  have hden : ((k : ℚ) + 2) * ((k : ℚ) + 1) / 2 - 1 = (k : ℚ) * ((k : ℚ) + 3) / 2 := by ring
  rw [hden]
  field_simp [hk_ne, hk3_ne]

/-- Exact `P^2` Siegel auxiliary-polynomial exponent identity over `ℝ`. -/
theorem siegel_exponent_P2 {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / ((((k + 2) * (k + 1) / 2 : ℕ) : ℝ) - 1) = 2 / ((k : ℝ) + 3) := by
  have h := congrArg (Rat.cast (K := ℝ)) (siegel_exponent_P2_rat hk)
  push_cast at h; exact h

/-- Exact `P^3` Siegel auxiliary-polynomial exponent identity over `ℚ`:
`k / ((k + 3)(k + 2)(k + 1)/6 - 1) = 6 / (k^2 + 6k + 11)` for every `k ≥ 1`. -/
theorem siegel_exponent_P3_rat {k : ℕ} (hk : 1 ≤ k) :
    (k : ℚ) / ((((k + 3) * (k + 2) * (k + 1) / 6 : ℕ) : ℚ) - 1) =
      6 / ((k : ℚ) ^ 2 + 6 * (k : ℚ) + 11) := by
  have hdvd : 6 ∣ (k + 3) * (k + 2) * (k + 1) := six_dvd_mul_three_consec k
  have hdiv : (((k + 3) * (k + 2) * (k + 1) / 6 : ℕ) : ℚ) =
      ((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k : ℚ) + 1) / 6 := by
    have hmul : 6 * ((k + 3) * (k + 2) * (k + 1) / 6) = (k + 3) * (k + 2) * (k + 1) :=
      Nat.mul_div_cancel' hdvd
    have hq : (6 : ℚ) * (((k + 3) * (k + 2) * (k + 1) / 6 : ℕ) : ℚ) =
        ((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k : ℚ) + 1) := by
      exact_mod_cast hmul
    linarith
  rw [hdiv]
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hq_ne : (k : ℚ) ^ 2 + 6 * (k : ℚ) + 11 ≠ 0 := by positivity
  have hden : ((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k : ℚ) + 1) / 6 - 1 =
      (k : ℚ) * ((k : ℚ) ^ 2 + 6 * (k : ℚ) + 11) / 6 := by ring
  rw [hden]
  field_simp [hk_ne, hq_ne]

/-- Exact `P^3` Siegel auxiliary-polynomial exponent identity over `ℝ`. -/
theorem siegel_exponent_P3 {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / ((((k + 3) * (k + 2) * (k + 1) / 6 : ℕ) : ℝ) - 1) =
      6 / ((k : ℝ) ^ 2 + 6 * (k : ℝ) + 11) := by
  have h := congrArg (Rat.cast (K := ℝ)) (siegel_exponent_P3_rat hk)
  push_cast at h; exact h

/-! ### 2. Degree-1 Pencil Lemma (`d = 1` Collapse) -/

/-- Incidence of a lattice point `p ∈ ℕ × ℕ` on an integer line `ℓ = (A, B, C)`
(`A x + B y = C`). -/
@[expose] def onIntLine (ℓ : ℤ × ℤ × ℤ) (p : ℕ × ℕ) : Prop :=
  ℓ.1 * (p.1 : ℤ) + ℓ.2.1 * (p.2 : ℤ) = ℓ.2.2

instance (ℓ : ℤ × ℤ × ℤ) (p : ℕ × ℕ) : Decidable (onIntLine ℓ p) :=
  inferInstanceAs (Decidable (_ = _))

/-- **Degree-1 Pencil Collapse Lemma (`d = 1`):**
Suppose `S'` is a finite family of projectively distinct integer lines `(A, B, C)` in `[0, L)^2`
where every line contains at least one point in `[0, L)^2` and every pair intersects at a lattice
point in `[0, L)^2`. If all lines in `S'` satisfy a nontrivial linear dual relation
`u A + v B - w₀ C = 0` (`(u, v, w₀) ≠ (0, 0, 0)`), then either `S'.card ≤ 1` or all lines in `S'`
pass through a single common lattice point `p ∈ [0, L)^2`. Consequently, under any point-packing
weight assignment (`∑_{ℓ ∋ p} w ℓ ≤ 1` for all `p ∈ [0, L)^2`), the total weight satisfies
`∑ ℓ ∈ S', w ℓ ≤ 1`. -/
theorem degree_one_pencil_collapse {L : ℕ} {S' : Finset (ℤ × ℤ × ℤ)} {w : ℤ × ℤ × ℤ → ℝ}
    {u v w₀ : ℤ}
    (hnondeg : u ≠ 0 ∨ v ≠ 0 ∨ w₀ ≠ 0)
    (hdist : ∀ ℓ₁ ∈ S', ∀ ℓ₂ ∈ S', ℓ₁ ≠ ℓ₂ →
      ℓ₁.1 * ℓ₂.2.1 ≠ ℓ₂.1 * ℓ₁.2.1 ∨
      ℓ₁.1 * ℓ₂.2.2 ≠ ℓ₂.1 * ℓ₁.2.2 ∨
      ℓ₁.2.1 * ℓ₂.2.2 ≠ ℓ₂.2.1 * ℓ₁.2.2)
    (hnonempty : ∀ ℓ ∈ S', ∃ p ∈ Finset.range L ×ˢ Finset.range L, onIntLine ℓ p)
    (hinter : ∀ ℓ₁ ∈ S', ∀ ℓ₂ ∈ S',
      ∃ p ∈ Finset.range L ×ˢ Finset.range L, onIntLine ℓ₁ p ∧ onIntLine ℓ₂ p)
    (hpencil : ∀ ℓ ∈ S', u * ℓ.1 + v * ℓ.2.1 - w₀ * ℓ.2.2 = 0)
    (_hw_nn : ∀ ℓ ∈ S', 0 ≤ w ℓ)
    (hpack : ∀ p ∈ Finset.range L ×ˢ Finset.range L,
      ∑ ℓ ∈ S'.filter (fun ℓ ↦ onIntLine ℓ p), w ℓ ≤ 1) :
    (S'.card ≤ 1 ∨ ∃ p ∈ Finset.range L ×ˢ Finset.range L, ∀ ℓ ∈ S', onIntLine ℓ p) ∧
    ∑ ℓ ∈ S', w ℓ ≤ 1 := by
  classical
  have hstruct : S'.card ≤ 1 ∨
      ∃ p ∈ Finset.range L ×ˢ Finset.range L, ∀ ℓ ∈ S', onIntLine ℓ p := by
    by_cases hle1 : S'.card ≤ 1
    · exact Or.inl hle1
    · right
      obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
      obtain ⟨p, hp_box, hp1, hp2⟩ := hinter ℓ₁ hℓ₁ ℓ₂ hℓ₂
      have hdet_ne : ℓ₁.1 * ℓ₂.2.1 - ℓ₂.1 * ℓ₁.2.1 ≠ 0 := by
        intro hdet
        have hAB : ℓ₁.1 * ℓ₂.2.1 = ℓ₂.1 * ℓ₁.2.1 := sub_eq_zero.mp hdet
        have hAC : ℓ₁.1 * ℓ₂.2.2 = ℓ₂.1 * ℓ₁.2.2 := by
          unfold onIntLine at hp1 hp2
          calc ℓ₁.1 * ℓ₂.2.2 = ℓ₁.1 * (ℓ₂.1 * (p.1 : ℤ) + ℓ₂.2.1 * (p.2 : ℤ)) := by rw [hp2]
            _ = ℓ₂.1 * (ℓ₁.1 * (p.1 : ℤ)) + (ℓ₁.1 * ℓ₂.2.1) * (p.2 : ℤ) := by ring
            _ = ℓ₂.1 * (ℓ₁.1 * (p.1 : ℤ)) + (ℓ₂.1 * ℓ₁.2.1) * (p.2 : ℤ) := by rw [hAB]
            _ = ℓ₂.1 * (ℓ₁.1 * (p.1 : ℤ) + ℓ₁.2.1 * (p.2 : ℤ)) := by ring
            _ = ℓ₂.1 * ℓ₁.2.2 := by rw [hp1]
        have hBC : ℓ₁.2.1 * ℓ₂.2.2 = ℓ₂.2.1 * ℓ₁.2.2 := by
          unfold onIntLine at hp1 hp2
          calc ℓ₁.2.1 * ℓ₂.2.2 = ℓ₁.2.1 * (ℓ₂.1 * (p.1 : ℤ) + ℓ₂.2.1 * (p.2 : ℤ)) := by rw [hp2]
            _ = (ℓ₂.1 * ℓ₁.2.1) * (p.1 : ℤ) + ℓ₂.2.1 * (ℓ₁.2.1 * (p.2 : ℤ)) := by ring
            _ = (ℓ₁.1 * ℓ₂.2.1) * (p.1 : ℤ) + ℓ₂.2.1 * (ℓ₁.2.1 * (p.2 : ℤ)) := by rw [← hAB]
            _ = ℓ₂.2.1 * (ℓ₁.1 * (p.1 : ℤ) + ℓ₁.2.1 * (p.2 : ℤ)) := by ring
            _ = ℓ₂.2.1 * ℓ₁.2.2 := by rw [hp1]
        rcases hdist ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne with h | h | h
        · exact h hAB
        · exact h hAC
        · exact h hBC
      have heq1 : (u - w₀ * (p.1 : ℤ)) * ℓ₁.1 + (v - w₀ * (p.2 : ℤ)) * ℓ₁.2.1 = 0 := by
        have h1 := hpencil ℓ₁ hℓ₁
        unfold onIntLine at hp1
        linear_combination h1 - w₀ * hp1
      have heq2 : (u - w₀ * (p.1 : ℤ)) * ℓ₂.1 + (v - w₀ * (p.2 : ℤ)) * ℓ₂.2.1 = 0 := by
        have h2 := hpencil ℓ₂ hℓ₂
        unfold onIntLine at hp2
        linear_combination h2 - w₀ * hp2
      have hcu : (ℓ₁.1 * ℓ₂.2.1 - ℓ₂.1 * ℓ₁.2.1) * (u - w₀ * (p.1 : ℤ)) = 0 := by
        linear_combination ℓ₂.2.1 * heq1 - ℓ₁.2.1 * heq2
      have hcv : (ℓ₁.1 * ℓ₂.2.1 - ℓ₂.1 * ℓ₁.2.1) * (v - w₀ * (p.2 : ℤ)) = 0 := by
        linear_combination ℓ₁.1 * heq2 - ℓ₂.1 * heq1
      have hu_eq : u = w₀ * (p.1 : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hcu).resolve_left hdet_ne)
      have hv_eq : v = w₀ * (p.2 : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hcv).resolve_left hdet_ne)
      have hw₀_ne : w₀ ≠ 0 := by
        intro hw0
        subst hw0
        simp only [zero_mul] at hu_eq hv_eq
        rcases hnondeg with h | h | h
        · exact h hu_eq
        · exact h hv_eq
        · exact h rfl
      refine ⟨p, hp_box, fun ℓ hℓ ↦ ?_⟩
      have hl := hpencil ℓ hℓ
      have hmul : w₀ * (ℓ.1 * (p.1 : ℤ) + ℓ.2.1 * (p.2 : ℤ) - ℓ.2.2) = 0 := by
        rw [hu_eq, hv_eq] at hl; linear_combination hl
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hw₀_ne)
  refine ⟨hstruct, ?_⟩
  rcases hstruct with hle1 | ⟨p, hp_box, hall⟩
  · rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨ℓ₀, hsub⟩
    by_cases hmem : ℓ₀ ∈ S'
    · have hS'eq : S' = {ℓ₀} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      obtain ⟨p, hp_box, hp_on⟩ := hnonempty ℓ₀ hmem
      have hfilt : S'.filter (fun ℓ ↦ onIntLine ℓ p) = {ℓ₀} := by
        rw [hS'eq]; ext ℓ
        simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact hp_on
      rw [hS'eq, ← hfilt]
      exact hpack p hp_box
    · have hS'empty : S' = ∅ := by
        ext ℓ; simp only [Finset.notMem_empty, iff_false]
        intro hℓ
        have := Finset.mem_singleton.mp (hsub hℓ)
        subst this; exact hmem hℓ
      rw [hS'empty, Finset.sum_empty]; norm_num
  · have hfilt : S'.filter (fun ℓ ↦ onIntLine ℓ p) = S' :=
      Finset.filter_true_of_mem hall
    rw [← hfilt]
    exact hpack p hp_box

/-! ### 3. Degree-2 Central Conic Bilinear Coprimality Lemma -/

/-- **Central Conic Bilinear Coprimality Lemma (`d = 2`):**
If `gcd(p₁, q₁) = 1` and `gcd(p₂, q₂) = 1`, then the three homogeneous quadratic coefficients
`(p₁ p₂, p₁ q₂ + p₂ q₁, q₁ q₂)` have greatest common divisor `1`. -/
theorem central_conic_bilinear_coprime {p₁ q₁ p₂ q₂ : ℤ}
    (h₁ : IsCoprime p₁ q₁) (h₂ : IsCoprime p₂ q₂) :
    Int.gcd (p₁ * p₂) (Int.gcd (p₁ * q₂ + p₂ * q₁) (q₁ * q₂)) = 1 := by
  set g := Int.gcd (p₁ * p₂) (Int.gcd (p₁ * q₂ + p₂ * q₁) (q₁ * q₂))
  by_contra hne
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr_prime
  have hr_p : (r : ℤ) ∣ p₁ * p₂ := dvd_trans (Int.natCast_dvd_natCast.mpr hr_dvd)
    (Int.gcd_dvd_left _ _)
  have hr_g2 : (r : ℤ) ∣ (Int.gcd (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hr_dvd) (Int.gcd_dvd_right _ _)
  have hr_mid : (r : ℤ) ∣ p₁ * q₂ + p₂ * q₁ :=
    dvd_trans hr_g2 (Int.gcd_dvd_left _ _)
  have hr_q : (r : ℤ) ∣ q₁ * q₂ :=
    dvd_trans hr_g2 (Int.gcd_dvd_right _ _)
  have hnot_both : ∀ {a b : ℤ}, IsCoprime a b → (r : ℤ) ∣ a → ¬ (r : ℤ) ∣ b := by
    intro a b hcop ha hb
    rcases hcop with ⟨x, y, hxy⟩
    have h1 : (r : ℤ) ∣ 1 := by
      rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y)
    exact hr_int.not_isUnit (isUnit_of_dvd_one h1)
  rcases hr_int.dvd_or_dvd hr_p with hr_p1 | hr_p2
  · have hnq1 : ¬ (r : ℤ) ∣ q₁ := hnot_both h₁ hr_p1
    have hr_q2 : (r : ℤ) ∣ q₂ := (hr_int.dvd_or_dvd hr_q).resolve_left hnq1
    have hnp2 : ¬ (r : ℤ) ∣ p₂ := hnot_both h₂.symm hr_q2
    have hr_p2q1 : (r : ℤ) ∣ p₂ * q₁ := by
      have h := dvd_sub hr_mid (dvd_mul_of_dvd_left hr_p1 q₂)
      rwa [add_sub_cancel_left] at h
    rcases hr_int.dvd_or_dvd hr_p2q1 with h | h
    · exact hnp2 h
    · exact hnq1 h
  · have hnq2 : ¬ (r : ℤ) ∣ q₂ := hnot_both h₂ hr_p2
    have hr_q1 : (r : ℤ) ∣ q₁ := (hr_int.dvd_or_dvd hr_q).resolve_right hnq2
    have hnp1 : ¬ (r : ℤ) ∣ p₁ := hnot_both h₁.symm hr_q1
    have hr_p1q2 : (r : ℤ) ∣ p₁ * q₂ := by
      have h := dvd_sub hr_mid (dvd_mul_of_dvd_left hr_p2 q₁)
      rwa [add_sub_cancel_right] at h
    rcases hr_int.dvd_or_dvd hr_p1q2 with h | h
    · exact hnp1 h
    · exact hnq2 h

/-- `Int.gcd = 1` formulation of `central_conic_bilinear_coprime`. -/
theorem central_conic_bilinear_coprime_gcd {p₁ q₁ p₂ q₂ : ℤ}
    (h₁ : Int.gcd p₁ q₁ = 1) (h₂ : Int.gcd p₂ q₂ = 1) :
    Int.gcd (p₁ * p₂) (Int.gcd (p₁ * q₂ + p₂ * q₁) (q₁ * q₂)) = 1 :=
  central_conic_bilinear_coprime
    (Int.isCoprime_iff_gcd_eq_one.mpr h₁) (Int.isCoprime_iff_gcd_eq_one.mpr h₂)

/-! ### 4. `p`-adic `K₂ ∪ K₂` Outlier Collapse Lemma (`d = 2` Parabola) -/

private theorem not_prime_pow_dvd_mul_of_not_dvd_half {p e : ℕ} {a b : ℤ}
    (hp : Nat.Prime p) (_he : 1 ≤ e)
    (ha : ¬ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ a)
    (hb : ¬ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ b) :
    ¬ ((p ^ e : ℕ) : ℤ) ∣ a * b := by
  set c := (e + 1) / 2
  have ha_nat : ¬ p ^ c ∣ a.natAbs := fun h ↦ ha (Int.ofNat_dvd_left.mpr h)
  have hb_nat : ¬ p ^ c ∣ b.natAbs := fun h ↦ hb (Int.ofNat_dvd_left.mpr h)
  have ha0 : a.natAbs ≠ 0 := by intro h0; apply ha_nat; rw [h0]; exact dvd_zero _
  have hb0 : b.natAbs ≠ 0 := by intro h0; apply hb_nat; rw [h0]; exact dvd_zero _
  have hfa : a.natAbs.factorization p < c := by
    by_contra hge
    exact ha_nat ((hp.pow_dvd_iff_le_factorization ha0).mpr (by omega))
  have hfb : b.natAbs.factorization p < c := by
    by_contra hge
    exact hb_nat ((hp.pow_dvd_iff_le_factorization hb0).mpr (by omega))
  intro hdvd
  have hdvd_nat : p ^ e ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp hdvd
  rw [Int.natAbs_mul] at hdvd_nat
  have hab0 : a.natAbs * b.natAbs ≠ 0 := Nat.mul_ne_zero ha0 hb0
  have hle := (hp.pow_dvd_iff_le_factorization hab0).mp hdvd_nat
  rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at hle
  omega

/-- **`p`-adic `K₂ ∪ K₂` Outlier Collapse Lemma:**
Let `p` be prime, `e ≥ 1`, and `c = (e + 1) / 2 = ⌈e / 2⌉`. Suppose `S ⊆ ℤ` (`S.card ≠ 3`) has
the `K₂ ∪ K₂` divisibility property: for every 4 pairwise distinct elements `x₁, x₂, y₁, y₂ ∈ S`,
`(p ^ e : ℤ) ∣ (x₁ - y₁) * (x₂ - y₂)`. Then all but at most ONE element of `S` lie in a single
residue class modulo `p ^ c`. (The condition `S.card ≠ 3` is sharp: `{0, 1, 2}` satisfies the
4-element hypothesis vacuously for `p = 3, e = 1`.) -/
theorem padic_K2_union_K2_outlier_collapse {p e : ℕ} {S : Finset ℤ}
    (hp : Nat.Prime p) (he : 1 ≤ e) (hcard : S.card ≠ 3)
    (hK2 : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      x₁ ≠ x₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ → y₁ ≠ y₂ →
      ((p ^ e : ℕ) : ℤ) ∣ (x₁ - y₁) * (x₂ - y₂)) :
    ∃ r : ℤ, S.card - 1 ≤ (S.filter fun x ↦ ((p ^ ((e + 1) / 2) : ℕ) : ℤ) ∣ x - r).card := by
  set m : ℤ := ((p ^ ((e + 1) / 2) : ℕ) : ℤ)
  by_cases hle1 : S.card ≤ 1
  · exact ⟨0, by omega⟩
  by_cases hall : ∀ x ∈ S, ∀ y ∈ S, m ∣ x - y
  · obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨r, ?_⟩
    rw [Finset.filter_true_of_mem fun x hx ↦ hall x hx r hr]
    omega
  push Not at hall
  obtain ⟨a, ha, b, hb, hnab⟩ := hall
  have hab : a ≠ b := by intro h; subst h; exact hnab (by simp)
  set S' : Finset ℤ := (S.erase a).erase b
  have hS'_card : S'.card + 2 = S.card := by
    have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb_in
    have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
    omega
  have hS'_congr : ∀ u ∈ S', ∀ v ∈ S', m ∣ u - v := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp
    have huS : u ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
    have hvS : v ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
    have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
    have hub : u ≠ b := (Finset.mem_erase.mp hu).1
    have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
    have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
    have hdvd := hK2 a ha u huS b hb v hvS hua.symm hab hva.symm hub huv hvb.symm
    by_contra hnuv
    exact not_prime_pow_dvd_mul_of_not_dvd_half hp he hnab hnuv hdvd
  by_cases hS'0 : S'.card = 0
  · refine ⟨a, ?_⟩
    have h1 : 1 ≤ (S.filter fun x ↦ m ∣ x - a).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by simp⟩⟩
    omega
  have hS'2 : 2 ≤ S'.card := by omega
  obtain ⟨r, hr, r', hr', hrr'⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
  have hrS : r ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hr'S : r' ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr')
  have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
  have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
  have hr'a : r' ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr')).1
  have hr'b : r' ≠ b := (Finset.mem_erase.mp hr').1
  have hab_or : m ∣ a - r ∨ m ∣ b - r := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hnar, hnbr⟩
    have hnbr' : ¬ m ∣ b - r' := by
      intro hd
      have hrr'_d : m ∣ r' - r := hS'_congr r' hr' r hr
      have : b - r = (b - r') + (r' - r) := by ring
      rw [this] at hnbr
      exact hnbr (dvd_add hd hrr'_d)
    have hdvd := hK2 a ha b hb r hrS r' hr'S hab hra.symm hr'a.symm hrb.symm hr'b.symm hrr'
    exact not_prime_pow_dvd_mul_of_not_dvd_half hp he hnar hnbr' hdvd
  refine ⟨r, ?_⟩
  rcases hab_or with har | hbr
  · have hsub : insert a S' ⊆ S.filter fun x ↦ m ∣ x - r := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨ha, har⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'), hS'_congr x hx' r hr⟩
    have ha_nmem : a ∉ S' := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha_nmem] at hle
    omega
  · have hsub : insert b S' ⊆ S.filter fun x ↦ m ∣ x - r := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨hb, hbr⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'), hS'_congr x hx' r hr⟩
    have hb_nmem : b ∉ S' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb_nmem] at hle
    omega

/-- Constructive intended-domain sharpness witness for `padic_K2_union_K2_outlier_collapse`:
at `p = 3, e = 2` (`p ^ 1 = 3, p ^ 2 = 9`), `S = {0, 9, 18, 27, 1}` (`|S| = 5 ≠ 3`) has a genuine
outlier `1 ≢ 0 (mod 3)`, obeys the full `K₂ ∪ K₂` hypothesis, and attains exact sharpness
`4 = |S| - 1`. -/
private theorem padic_K2_union_K2_sharp_witness :
    let S : Finset ℤ := {0, 9, 18, 27, 1}
    S.card = 5 ∧
    (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      x₁ ≠ x₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ → y₁ ≠ y₂ →
      ((3 ^ 2 : ℕ) : ℤ) ∣ (x₁ - y₁) * (x₂ - y₂)) ∧
    (S.filter fun x ↦ ((3 ^ ((2 + 1) / 2) : ℕ) : ℤ) ∣ x - 0).card = S.card - 1 := by
  refine ⟨by decide, ?_, by decide⟩
  intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ h12 h13 h14 h23 h24 h34
  fin_cases hx₁ <;> fin_cases hx₂ <;> fin_cases hy₁ <;> fin_cases hy₂ <;>
    first | contradiction | decide

/-! ### 5. 1-Separated Product Span Lemma (`d = 2` Parabola Size & Weight Bounds) -/

private theorem one_sep_gap {M' : ℕ} {z : Fin M' → ℝ}
    (hsep : ∀ i j : Fin M', i < j → z i + 1 ≤ z j)
    {i j : Fin M'} (hij : i ≤ j) :
    z i + ((j : ℕ) - (i : ℕ) : ℕ) ≤ z j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction d generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | succ d ih =>
    have hlt_prev : (i : ℕ) + d < M' := by omega
    let prev : Fin M' := ⟨(i : ℕ) + d, hlt_prev⟩
    have h1 := ih (j := prev) (Fin.le_iff_val_le_val.mpr (by dsimp [prev]; omega)) rfl
    have h2 : z prev + 1 ≤ z j := hsep prev j (Fin.lt_def.mpr (by dsimp [prev]; omega))
    have hsub1 : (prev : ℕ) - (i : ℕ) = d := by dsimp [prev]; omega
    have hsub2 : (j : ℕ) - (i : ℕ) = d + 1 := by omega
    rw [hsub1] at h1; rw [hsub2]; push_cast; linarith

/-- **1-Separated Product Span Lower Bound:**
For any `M' ≥ 4` real numbers `z₀ < z₁ < ... < z_{M'-1}` with adjacent spacing `≥ 1`, there exist
distinct-index pairs `(i₁, j₁)` and `(i₂, j₂)` such that
`z i₁ * z j₁ - z i₂ * z j₂ ≥ ((M' - 1) / 2) * (M' - 2) ≥ (M' / 2 - 1) * (M' - 3)`. -/
theorem one_separated_product_span_ge {M' : ℕ} (hM : 4 ≤ M') {z : Fin M' → ℝ}
    (hsep : ∀ i j : Fin M', i < j → z i + 1 ≤ z j) :
    ∃ i₁ j₁ i₂ j₂ : Fin M', i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
      ((M' : ℝ) / 2 - 1) * ((M' : ℝ) - 3) ≤ z i₁ * z j₁ - z i₂ * z j₂ ∧
      (((M' : ℝ) - 1) / 2) * ((M' : ℝ) - 2) ≤ z i₁ * z j₁ - z i₂ * z j₂ := by
  let f0 : Fin M' := ⟨0, by omega⟩
  let f1 : Fin M' := ⟨1, by omega⟩
  let f2 : Fin M' := ⟨M' - 2, by omega⟩
  let fL : Fin M' := ⟨M' - 1, by omega⟩
  have hM_r : (4 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
  have hgapL0 : z f0 + ((M' : ℝ) - 1) ≤ z fL := by
    have h := one_sep_gap hsep (i := f0) (j := fL)
      (Fin.le_iff_val_le_val.mpr (by dsimp [f0, fL]; omega))
    have hs : (fL : ℕ) - (f0 : ℕ) = M' - 1 := rfl
    rw [hs] at h; rw [Nat.cast_sub (by omega : 1 ≤ M'), Nat.cast_one] at h; exact h
  have hgap20 : z f0 + ((M' : ℝ) - 2) ≤ z f2 := by
    have h := one_sep_gap hsep (i := f0) (j := f2)
      (Fin.le_iff_val_le_val.mpr (by dsimp [f0, f2]; omega))
    have hs : (f2 : ℕ) - (f0 : ℕ) = M' - 2 := rfl
    rw [hs, Nat.cast_sub (by omega : 2 ≤ M')] at h; simpa using h
  have hgapL1 : z f1 + ((M' : ℝ) - 2) ≤ z fL := by
    have h := one_sep_gap hsep (i := f1) (j := fL)
      (Fin.le_iff_val_le_val.mpr (by dsimp [f1, fL]; omega))
    have hs : (fL : ℕ) - (f1 : ℕ) = M' - 2 := by dsimp [f1, fL]; omega
    rw [hs, Nat.cast_sub (by omega : 2 ≤ M')] at h; simpa using h
  have hcmp : ((M' : ℝ) / 2 - 1) * ((M' : ℝ) - 3) ≤ (((M' : ℝ) - 1) / 2) * ((M' : ℝ) - 2) := by
    nlinarith
  by_cases hsign : 0 ≤ z f0 + z fL
  · refine ⟨fL, f2, fL, f0, by intro h; have := congrArg Fin.val h; dsimp [fL, f2] at this; omega,
      by intro h; have := congrArg Fin.val h; dsimp [fL, f0] at this; omega, ?_, ?_⟩
    · have hstrong : (((M' : ℝ) - 1) / 2) * ((M' : ℝ) - 2) ≤ z fL * z f2 - z fL * z f0 := by
        have hzfL : ((M' : ℝ) - 1) / 2 ≤ z fL := by linarith
        have hdiff : (M' : ℝ) - 2 ≤ z f2 - z f0 := by linarith
        have heq : z fL * z f2 - z fL * z f0 = z fL * (z f2 - z f0) := by ring
        rw [heq]; nlinarith
      exact hcmp.trans hstrong
    · have hzfL : ((M' : ℝ) - 1) / 2 ≤ z fL := by linarith
      have hdiff : (M' : ℝ) - 2 ≤ z f2 - z f0 := by linarith
      have heq : z fL * z f2 - z fL * z f0 = z fL * (z f2 - z f0) := by ring
      rw [heq]; nlinarith
  · push Not at hsign
    refine ⟨f0, f1, f0, fL, by intro h; have := congrArg Fin.val h; dsimp [f0, f1] at this; omega,
      by intro h; have := congrArg Fin.val h; dsimp [f0, fL] at this; omega, ?_, ?_⟩
    · have hstrong : (((M' : ℝ) - 1) / 2) * ((M' : ℝ) - 2) ≤ z f0 * z f1 - z f0 * z fL := by
        have hzf0 : ((M' : ℝ) - 1) / 2 ≤ -z f0 := by linarith
        have hdiff : (M' : ℝ) - 2 ≤ z fL - z f1 := by linarith
        have heq : z f0 * z f1 - z f0 * z fL = (-z f0) * (z fL - z f1) := by ring
        rw [heq]; nlinarith
      exact hcmp.trans hstrong
    · have hzf0 : ((M' : ℝ) - 1) / 2 ≤ -z f0 := by linarith
      have hdiff : (M' : ℝ) - 2 ≤ z fL - z f1 := by linarith
      have heq : z f0 * z f1 - z f0 * z fL = (-z f0) * (z fL - z f1) := by ring
      rw [heq]; nlinarith

/-- **Real-Shifted 1-Separated Product Span Cardinality Bound:**
If `S : Finset ℤ` and `β : ℝ` have all distinct-pair shifted products
`((a : ℝ) + β) * ((b : ℝ) + β)` (`a ≠ b ∈ S`) contained in an interval of length at most `L ≥ 0`,
then `|S| ≤ √(2 L) + 3`. -/
theorem one_separated_finset_shift_card_le {S : Finset ℤ} {β L : ℝ} (_hL : 0 ≤ L)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
      ((a : ℝ) + β) * ((b : ℝ) + β) - ((c : ℝ) + β) * ((d : ℝ) + β) ≤ L) :
    (S.card : ℝ) ≤ Real.sqrt (2 * L) + 3 := by
  by_cases hM : S.card < 4
  · have h3 : (S.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : S.card ≤ 3)
    linarith [Real.sqrt_nonneg (2 * L)]
  have hM4 : 4 ≤ S.card := by omega
  let e : Fin S.card ↪o ℤ := S.orderEmbOfFin rfl
  let z : Fin S.card → ℝ := fun i ↦ (e i : ℝ) + β
  have hsep : ∀ i j : Fin S.card, i < j → z i + 1 ≤ z j := by
    intro i j hij
    have hlt : e i < e j := e.strictMono hij
    have hle : (e i : ℝ) + 1 ≤ (e j : ℝ) := by exact_mod_cast (by omega : e i + 1 ≤ e j)
    dsimp only [z]; linarith
  obtain ⟨i₁, j₁, i₂, j₂, h1, h2, _, hstrong⟩ := one_separated_product_span_ge hM4 hsep
  have hbd : z i₁ * z j₁ - z i₂ * z j₂ ≤ L := by
    have hm1 : e i₁ ∈ S := Finset.orderEmbOfFin_mem S rfl i₁
    have hm2 : e j₁ ∈ S := Finset.orderEmbOfFin_mem S rfl j₁
    have hm3 : e i₂ ∈ S := Finset.orderEmbOfFin_mem S rfl i₂
    have hm4 : e j₂ ∈ S := Finset.orderEmbOfFin_mem S rfl j₂
    exact hspan _ hm1 _ hm2 _ hm3 _ hm4
      (fun heq ↦ h1 (e.injective heq)) (fun heq ↦ h2 (e.injective heq))
  have hM_r : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hM4
  have hsq : ((S.card : ℝ) - 2) ^ 2 ≤ 2 * L := by nlinarith
  have hrt : (S.card : ℝ) - 2 ≤ Real.sqrt (2 * L) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (S.card : ℝ) - 2)]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- **Integer 1-Separated Product Span Cardinality Bound:**
If `S : Finset ℤ` has all distinct-pair products `a * b` (`a ≠ b ∈ S`) contained in an interval of
length at most `L ≥ 0`, then `|S| ≤ √(2 L) + 3`. -/
theorem one_separated_finset_card_le {S : Finset ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
      ((a * b - c * d : ℤ) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ Real.sqrt (2 * L) + 3 :=
  one_separated_finset_shift_card_le (β := 0) hL fun a ha b hb c hc d hd hab hcd ↦ by
    simpa only [add_zero, Int.cast_sub, Int.cast_mul] using hspan a ha b hb c hc d hd hab hcd

/-- **Parabola Half-Weight Bound:**
Under the hypothesis of `one_separated_finset_card_le`, any weight function `w : ℤ → ℝ` with
`w x ≤ 1 / 2` satisfies `∑ x ∈ S, w x ≤ (√2 / 2) * √L + 3 / 2`. -/
theorem one_separated_half_weight_le {S : Finset ℤ} {w : ℤ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ x ∈ S, w x ≤ 1 / 2)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
      ((a * b - c * d : ℤ) : ℝ) ≤ L) :
    ∑ x ∈ S, w x ≤ (Real.sqrt 2 / 2) * Real.sqrt L + 3 / 2 := by
  have hsum : ∑ x ∈ S, w x ≤ (S.card : ℝ) * (1 / 2 : ℝ) := by
    calc ∑ x ∈ S, w x ≤ ∑ _x ∈ S, (1 / 2 : ℝ) := Finset.sum_le_sum hw
      _ = (S.card : ℝ) * (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := one_separated_finset_card_le hL hspan
  have hsqrt : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
  rw [hsqrt] at hcard
  linarith

/-! ### 6. Theorem L2-1: Explicit Rank-3 Semiprime-Only Barrier -/

/-- **Theorem L2-1 (Algebraic Semiprime Identity):**
`t^2 + t s (i + j) + s^2 (i j) = (t + i s)(t + j s)` for all integers `t, s, i, j`. -/
theorem rank3_semiprime_barrier_identity (t s i j : ℤ) :
    t ^ 2 + t * s * (i + j) + s ^ 2 * (i * j) = (t + i * s) * (t + j * s) := by
  ring

/-- **Theorem L2-1 (Explicit Rank-3 Box Embedding Covering 100% of Semiprimes):**
For any `K, L₁, L₂, L₃ : ℕ` with `4 * K < L₁`, `1 ≤ L₂`, `2 * K ^ 2 < L₂ * L₃`, and any `t, s : ℤ`,
the explicit Rank-3 affine form
`f(x, y, z) = (t^2 - 2 K t s - K^2 s^2) + (t s) x + s^2 y + (L₂ s^2) z`
evaluated on `box3 L₁ L₂ L₃` attains EVERY semiprime `(t + i s)(t + j s)` for all
`i, j ∈ [-K, K]` via the explicit base-`L₂` folding map
`u(i, j) = (i + j + 2 K, (i j + K^2) mod L₂, (i j + K^2) / L₂)`. -/
theorem rank3_semiprime_box_embedding {K L₁ L₂ L₃ : ℕ} (t s : ℤ)
    (hL₁ : 4 * K < L₁) (hL₂ : 1 ≤ L₂) (hL₂₃ : 2 * K ^ 2 < L₂ * L₃) :
    let c : ℤ := t ^ 2 - 2 * (K : ℤ) * t * s - (K : ℤ) ^ 2 * s ^ 2
    let a₁ : ℤ := t * s
    let a₂ : ℤ := s ^ 2
    let a₃ : ℤ := (L₂ : ℤ) * s ^ 2
    ∀ i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      let u : ℕ × ℕ × ℕ :=
        ((i + j + 2 * (K : ℤ)).toNat,
         (i * j + (K : ℤ) ^ 2).toNat % L₂,
         (i * j + (K : ℤ) ^ 2).toNat / L₂)
      u ∈ box3 L₁ L₂ L₃ ∧
      c + a₁ * (u.1 : ℤ) + a₂ * (u.2.1 : ℤ) + a₃ * (u.2.2 : ℤ) = (t + i * s) * (t + j * s) := by
  intro c a₁ a₂ a₃ i hi j hj u
  rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
  have hsum_nn : 0 ≤ i + j + 2 * (K : ℤ) := by linarith
  have hsum_hi : i + j + 2 * (K : ℤ) ≤ 4 * (K : ℤ) := by linarith
  have hu1_lt : (i + j + 2 * (K : ℤ)).toNat < L₁ := by omega
  have hprod_nn : 0 ≤ i * j + (K : ℤ) ^ 2 := by
    have h1 : 0 ≤ ((K : ℤ) + i) * ((K : ℤ) + j) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ ((K : ℤ) - i) * ((K : ℤ) - j) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hprod_hi : i * j + (K : ℤ) ^ 2 ≤ 2 * (K : ℤ) ^ 2 := by
    have h1 : 0 ≤ ((K : ℤ) - i) * ((K : ℤ) + j) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ ((K : ℤ) + i) * ((K : ℤ) - j) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  set m : ℕ := (i * j + (K : ℤ) ^ 2).toNat
  have hm_cast : (m : ℤ) = i * j + (K : ℤ) ^ 2 := Int.toNat_of_nonneg hprod_nn
  have hm_lt : m < L₂ * L₃ := by
    have hm_le : m ≤ 2 * K ^ 2 := by
      have : (m : ℤ) ≤ ((2 * K ^ 2 : ℕ) : ℤ) := by rw [hm_cast]; push_cast; exact hprod_hi
      exact_mod_cast this
    omega
  have hu2_lt : m % L₂ < L₂ := Nat.mod_lt m (by omega)
  have hu3_lt : m / L₂ < L₃ := Nat.div_lt_of_lt_mul hm_lt
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu1_lt,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu2_lt, Finset.mem_range.mpr hu3_lt⟩⟩, ?_⟩
  have hu1_cast : ((u.1 : ℕ) : ℤ) = i + j + 2 * (K : ℤ) := Int.toNat_of_nonneg hsum_nn
  have hfold : ((m % L₂ : ℕ) : ℤ) + (L₂ : ℤ) * ((m / L₂ : ℕ) : ℤ) = (m : ℤ) := by
    have hnat : m % L₂ + L₂ * (m / L₂) = m := by
      have := Nat.div_add_mod m L₂; omega
    exact_mod_cast hnat
  dsimp only [c, a₁, a₂, a₃, u]
  rw [show ((i + j + 2 * (K : ℤ)).toNat : ℤ) = i + j + 2 * (K : ℤ) from hu1_cast]
  calc (t ^ 2 - 2 * (K : ℤ) * t * s - (K : ℤ) ^ 2 * s ^ 2) +
        t * s * (i + j + 2 * (K : ℤ)) + s ^ 2 * ((m % L₂ : ℕ) : ℤ) +
        (L₂ : ℤ) * s ^ 2 * ((m / L₂ : ℕ) : ℤ)
      = (t ^ 2 - 2 * (K : ℤ) * t * s - (K : ℤ) ^ 2 * s ^ 2) +
        t * s * (i + j + 2 * (K : ℤ)) +
        s ^ 2 * (((m % L₂ : ℕ) : ℤ) + (L₂ : ℤ) * ((m / L₂ : ℕ) : ℤ)) := by ring
    _ = (t ^ 2 - 2 * (K : ℤ) * t * s - (K : ℤ) ^ 2 * s ^ 2) +
        t * s * (i + j + 2 * (K : ℤ)) + s ^ 2 * (i * j + (K : ℤ) ^ 2) := by rw [hfold, hm_cast]
    _ = t ^ 2 + t * s * (i + j) + s ^ 2 * (i * j) := by ring
    _ = (t + i * s) * (t + j * s) := rank3_semiprime_barrier_identity t s i j

end Papers.rank2_umans_wang_refutation

end
