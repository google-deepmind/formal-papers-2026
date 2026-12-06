module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import PaperLib.Geometry.Incidence.PointLine.SzemerediTrotter
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Parabolic Barrier, `α = 1 / 3` Smooth-Absorption Phase Transition, and 2D Heavy-Line
Rigidity

This module formalizes three foundational results and the cubic Szemeredi-Trotter moment bound
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and
zero megatheorems:

* `Papers.rank2_umans_wang_refutation.smooth_absorption_two_rough_factors` and
  `Papers.rank2_umans_wang_refutation.smooth_absorption_rough_classification`: exact `α = 1 / 3`
  smooth-absorption phase transition showing that every `M`-rough integer `m ∈ [1, n]` with
  `n ≤ M ^ 3` has at most two prime factors (counting multiplicity), so `k ≥ 3`-factor composite
  methods vanish precisely at `α = 1 / 3`.
* `Papers.rank2_umans_wang_refutation.parabolic_barrier_identity` and
  `Papers.rank2_umans_wang_refutation.balanced_parabolic_barrier_cover`: the exact algebraic
  parabolic barrier identity and explicit balanced rank-2 hyperbolic-parabolic barrier cover of
  dimensions `(2 * M - 1) × M` (both sides `O(M)`) covering every product
  `(t + i * s) * (t + j * s)` for `i, j < M` with `i * j < M`.
* `Papers.rank2_umans_wang_refutation.point_line_exclusion_le_one`,
  `Papers.rank2_umans_wang_refutation.heavy_lines_intersect_in_box`, and
  `Papers.rank2_umans_wang_refutation.heavy_lines_inter_nonempty`: 2D determinant rigidity,
  off-line prime exclusion, and pairwise in-box intersection of heavy lines.
* `Papers.rank2_umans_wang_refutation.sum_cube_pointCount_le_szemerediTrotter` and
  `Papers.rank2_umans_wang_refutation.nonHeavyFreePrimes`: cubic `PaperLib` Szemeredi-Trotter
  rich-line moment bound and non-heavy prime filter used in `SupercriticalNonHeavyRefutation`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open PaperLib.Nat
open scoped BigOperators

/-! ### 1. Exact `α = 1 / 3` Smooth-Absorption Phase Transition -/

private theorem pow_length_le_list_prod {a : ℕ} :
    ∀ l : List ℕ, (∀ p ∈ l, a ≤ p) → a ^ l.length ≤ l.prod
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
        (pow_length_le_list_prod xs fun p hp ↦ h p (List.mem_cons_of_mem x hp))

/-- **Exact `α = 1 / 3` smooth-absorption phase transition**: if `1 ≤ m ≤ n ≤ M ^ 3` and every
prime factor of `m` strictly exceeds `M`, then `m` has at most two prime factors (counted with
multiplicity). Consequently `k ≥ 3`-factor composite strategies vanish at `α = 1 / 3`. -/
theorem smooth_absorption_two_rough_factors {n M m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnM : n ≤ M ^ 3)
    (hrough : ∀ p ∈ m.primeFactorsList, M < p) :
    m.primeFactorsList.length ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ m.primeFactorsList.length := by omega
  have hpow : (M + 1) ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
    pow_length_le_list_prod m.primeFactorsList fun p hp ↦ Nat.succ_le_of_lt (hrough p hp)
  have hcube : (M + 1) ^ 3 ≤ (M + 1) ^ m.primeFactorsList.length :=
    Nat.pow_le_pow_right (Nat.succ_pos M) hge3
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  have hlt : M ^ 3 < (M + 1) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_succ_self M) (by decide)
  omega

/-- Crisp structural classification at the `α = 1 / 3` phase transition: every `M`-rough integer
`m ∈ [1, n]` with `n ≤ M ^ 3` is `1`, a prime `p > M`, a prime square `p ^ 2`, or a semiprime
`p * q` of two distinct primes exceeding `M`. -/
theorem smooth_absorption_rough_classification {n M m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnM : n ≤ M ^ 3)
    (hrough : ∀ p ∈ m.primeFactorsList, M < p) :
    m = 1 ∨
      (∃ p, Nat.Prime p ∧ M < p ∧ m = p) ∨
      (∃ p, Nat.Prime p ∧ M < p ∧ m = p ^ 2) ∨
      (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ M < p ∧ M < q ∧ p ≠ q ∧ m = p * q) := by
  have hlen := smooth_absorption_two_rough_factors hm1 hmn hnM hrough
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  cases hlist : m.primeFactorsList with
  | nil =>
      left; rw [← hprod, hlist]; rfl
  | cons p tl =>
      cases tl with
      | nil =>
          right; left
          have hp_mem : p ∈ m.primeFactorsList := by rw [hlist]; simp
          refine ⟨p, Nat.prime_of_mem_primeFactorsList hp_mem, hrough p hp_mem, ?_⟩
          rw [← hprod, hlist]; simp
      | cons q tl' =>
          cases tl' with
          | nil =>
              have hp_mem : p ∈ m.primeFactorsList := by rw [hlist]; simp
              have hq_mem : q ∈ m.primeFactorsList := by rw [hlist]; simp
              have hmq : m = p * q := by rw [← hprod, hlist]; simp
              by_cases hpq : p = q
              · right; right; left
                exact ⟨p, Nat.prime_of_mem_primeFactorsList hp_mem, hrough p hp_mem,
                  by rw [hmq, hpq, sq]⟩
              · right; right; right
                exact ⟨p, q, Nat.prime_of_mem_primeFactorsList hp_mem,
                  Nat.prime_of_mem_primeFactorsList hq_mem,
                  hrough p hp_mem, hrough q hq_mem, hpq, hmq⟩
          | cons r rs =>
              rw [hlist] at hlen; simp at hlen

/-! ### 2. Balanced Hyperbolic-Parabolic Barrier Cover -/

/-- The algebraic **Parabolic Barrier identity**: quadratic expansion of `(t + i * s) * (t + j * s)`
as a rank-2 affine linear form in `x = i + j` and `y = i * j`. -/
theorem parabolic_barrier_identity (t s i j : ℤ) :
    t ^ 2 + t * s * (i + j) + s ^ 2 * (i * j) = (t + i * s) * (t + j * s) := by
  ring

/-- **Balanced hyperbolic-parabolic barrier cover**: for any positive integer `t`, any `s`, and
any `M ≥ 1`, there exist 1-component progressions `S, T : GeneralizedAP` with balanced dimensions
`S.prodSize = 2 * M - 1` and `T.prodSize = M` (both `O(M)`, total box area `O(M ^ 2)`) such that
every difference in `S - T` is strictly positive and every hyperbolic product
`(t + i * s) * (t + j * s)` with `i < M`, `j < M`, and `i * j < M` appears verbatim in `S - T`. -/
theorem balanced_parabolic_barrier_cover {t s M : ℕ} (ht : 0 < t) (hM : 1 ≤ M) :
    ∃ S T : GeneralizedAP,
      S.dim = 1 ∧ T.dim = 1 ∧
      S.prodSize = 2 * M - 1 ∧ T.prodSize = M ∧
      (∀ a ∈ S.toFinset, ∀ b ∈ T.toFinset, (0 : ℤ) < (a : ℤ) - (b : ℤ)) ∧
      (∀ i < M, ∀ j < M, i * j < M → ∃ a ∈ S.toFinset, ∃ b ∈ T.toFinset,
        (a : ℤ) - (b : ℤ) = ((t : ℤ) + (i : ℤ) * (s : ℤ)) * ((t : ℤ) + (j : ℤ) * (s : ℤ))) := by
  let p₁ : ArithProg := ⟨t ^ 2 + s ^ 2 * (M - 1) + 1, t * s, 2 * (M - 1)⟩
  let p₂ : ArithProg := ⟨1, s ^ 2, M - 1⟩
  refine ⟨GeneralizedAP.mk [p₁], GeneralizedAP.mk [p₂], by simp, by simp,
    by simp [p₁]; omega, by simp [p₂]; omega, ?_, ?_⟩
  · intro a ha b hb
    rw [GeneralizedAP.toFinset_singleton] at ha hb
    obtain ⟨x, _, rfl⟩ := ArithProg.mem_toFinset.mp ha
    obtain ⟨y, hy, rfl⟩ := ArithProg.mem_toFinset.mp hb
    have h1 : y * s ^ 2 ≤ (M - 1) * s ^ 2 := Nat.mul_le_mul_right (s ^ 2) hy
    have h2 : 0 < t ^ 2 := Nat.pow_pos ht
    dsimp only [p₁, p₂]; push_cast
    have h1Z : (y : ℤ) * (s : ℤ) ^ 2 ≤ ((M - 1 : ℕ) : ℤ) * (s : ℤ) ^ 2 := by exact_mod_cast h1
    have h2Z : (0 : ℤ) < (t : ℤ) ^ 2 := by exact_mod_cast h2
    have h3Z : (0 : ℤ) ≤ (x : ℤ) * ((t : ℤ) * (s : ℤ)) := by positivity
    have hcomm : (s : ℤ) ^ 2 * ((M - 1 : ℕ) : ℤ) = ((M - 1 : ℕ) : ℤ) * (s : ℤ) ^ 2 := by ring
    linarith
  · intro i hi j hj hij
    set x := i + j
    set y := (M - 1) - i * j
    have hx : x ≤ 2 * (M - 1) := by omega
    have hij_le : i * j ≤ M - 1 := by omega
    have hy : y ≤ M - 1 := Nat.sub_le _ _
    refine ⟨p₁.start + x * p₁.step,
      GeneralizedAP.toFinset_singleton p₁ ▸ ArithProg.mem_toFinset.mpr ⟨x, hx, rfl⟩,
      p₂.start + y * p₂.step,
      GeneralizedAP.toFinset_singleton p₂ ▸ ArithProg.mem_toFinset.mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [← parabolic_barrier_identity (t : ℤ) (s : ℤ) (i : ℤ) (j : ℤ)]
    have hyZ : (y : ℤ) = ((M - 1 : ℕ) : ℤ) - (i : ℤ) * (j : ℤ) := by
      have := Int.ofNat_sub hij_le; simpa [y] using this
    dsimp only [p₁, p₂, x]; push_cast; rw [hyZ]; ring

/-! ### 3. 2D Determinant Rigidity, Point-Line Exclusion, and Heavy-Line Intersection -/

/-- Primes in `P` whose divisibility locus on `B` covers the entire line slice `B ∩ ℓ`. -/
@[expose] def onLinePrimes (B : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ) (P : Finset ℕ)
    (ℓ : (ℤ × ℤ) × ℤ) : Finset ℕ :=
  P.filter fun (p : ℕ) ↦ ∀ u ∈ B.filter (onLine ℓ), (p : ℤ) ∣ f u

/-- If a prime `p` does not divide both linear coefficients `(a₁, a₂)` and divides
`f u = c + a₁ * u.1 + a₂ * u.2` at three lattice points `u₁, u₂, u₃`, then `p ∣ det2 u₁ u₂ u₃`. -/
theorem prime_dvd_det2_of_three_dvd {p : ℕ} {c a₁ a₂ : ℤ} {u₁ u₂ u₃ : ℕ × ℕ}
    (hp : Nat.Prime p) (hnot : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (h1 : (p : ℤ) ∣ c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ))
    (h2 : (p : ℤ) ∣ c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2 : ℤ))
    (h3 : (p : ℤ) ∣ c + a₁ * (u₃.1 : ℤ) + a₂ * (u₃.2 : ℤ)) :
    (p : ℤ) ∣ det2 u₁ u₂ u₃ := by
  have hd12 : (p : ℤ) ∣ a₁ * ((u₂.1 : ℤ) - u₁.1) + a₂ * ((u₂.2 : ℤ) - u₁.2) := by
    rw [show a₁ * ((u₂.1 : ℤ) - u₁.1) + a₂ * ((u₂.2 : ℤ) - u₁.2) =
      (c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2 : ℤ)) - (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) by ring]
    exact dvd_sub h2 h1
  have hd13 : (p : ℤ) ∣ a₁ * ((u₃.1 : ℤ) - u₁.1) + a₂ * ((u₃.2 : ℤ) - u₁.2) := by
    rw [show a₁ * ((u₃.1 : ℤ) - u₁.1) + a₂ * ((u₃.2 : ℤ) - u₁.2) =
      (c + a₁ * (u₃.1 : ℤ) + a₂ * (u₃.2 : ℤ)) - (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) by ring]
    exact dvd_sub h3 h1
  rcases hd12 with ⟨k₁, hk₁⟩; rcases hd13 with ⟨k₂, hk₂⟩
  have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd1 : (p : ℤ) ∣ a₁ * det2 u₁ u₂ u₃ := ⟨k₁ * ((u₃.2 : ℤ) - u₁.2) - k₂ * ((u₂.2 : ℤ) - u₁.2),
    by
      rw [show a₁ * det2 u₁ u₂ u₃ =
        (a₁ * ((u₂.1 : ℤ) - u₁.1) + a₂ * ((u₂.2 : ℤ) - u₁.2)) * ((u₃.2 : ℤ) - u₁.2) -
        (a₁ * ((u₃.1 : ℤ) - u₁.1) + a₂ * ((u₃.2 : ℤ) - u₁.2)) * ((u₂.2 : ℤ) - u₁.2) by
        unfold det2; ring, hk₁, hk₂]; ring⟩
  have hdvd2 : (p : ℤ) ∣ a₂ * det2 u₁ u₂ u₃ := ⟨k₂ * ((u₂.1 : ℤ) - u₁.1) - k₁ * ((u₃.1 : ℤ) - u₁.1),
    by
      rw [show a₂ * det2 u₁ u₂ u₃ =
        (a₁ * ((u₃.1 : ℤ) - u₁.1) + a₂ * ((u₃.2 : ℤ) - u₁.2)) * ((u₂.1 : ℤ) - u₁.1) -
        (a₁ * ((u₂.1 : ℤ) - u₁.1) + a₂ * ((u₂.2 : ℤ) - u₁.2)) * ((u₃.1 : ℤ) - u₁.1) by
        unfold det2; ring, hk₁, hk₂]; ring⟩
  by_cases ha₁ : (p : ℤ) ∣ a₁
  · exact (hprimeZ.dvd_or_dvd hdvd2).resolve_left fun ha₂ ↦ hnot ⟨ha₁, ha₂⟩
  · exact (hprimeZ.dvd_or_dvd hdvd1).resolve_left ha₁

private theorem natAbs_det2_le_two_mul_box {L₁ L₂ : ℕ} {u₁ u₂ u₃ : ℕ × ℕ}
    (hu₁ : u₁ ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hu₂ : u₂ ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hu₃ : u₃ ∈ Finset.range L₁ ×ˢ Finset.range L₂) :
    (det2 u₁ u₂ u₃).natAbs ≤ 2 * (L₁ * L₂) := by
  have h11 := Finset.mem_range.mp (Finset.mem_product.mp hu₁).1
  have h12 := Finset.mem_range.mp (Finset.mem_product.mp hu₁).2
  have h21 := Finset.mem_range.mp (Finset.mem_product.mp hu₂).1
  have h22 := Finset.mem_range.mp (Finset.mem_product.mp hu₂).2
  have h31 := Finset.mem_range.mp (Finset.mem_product.mp hu₃).1
  have h32 := Finset.mem_range.mp (Finset.mem_product.mp hu₃).2
  have hdx1 : |((u₂.1 : ℤ) - u₁.1)| ≤ (L₁ : ℤ) := abs_le.mpr (by omega)
  have hdy1 : |((u₂.2 : ℤ) - u₁.2)| ≤ (L₂ : ℤ) := abs_le.mpr (by omega)
  have hdx2 : |((u₃.1 : ℤ) - u₁.1)| ≤ (L₁ : ℤ) := abs_le.mpr (by omega)
  have hdy2 : |((u₃.2 : ℤ) - u₁.2)| ≤ (L₂ : ℤ) := abs_le.mpr (by omega)
  have habs : |det2 u₁ u₂ u₃| ≤ (2 * (L₁ * L₂) : ℤ) := by
    unfold det2
    have htri := abs_sub (((u₂.1 : ℤ) - u₁.1) * ((u₃.2 : ℤ) - u₁.2))
      (((u₂.2 : ℤ) - u₁.2) * ((u₃.1 : ℤ) - u₁.1))
    rw [abs_mul, abs_mul] at htri
    have hm1 : |((u₂.1 : ℤ) - u₁.1)| * |((u₃.2 : ℤ) - u₁.2)| ≤ (L₁ : ℤ) * (L₂ : ℤ) :=
      mul_le_mul hdx1 hdy2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hm2 : |((u₂.2 : ℤ) - u₁.2)| * |((u₃.1 : ℤ) - u₁.1)| ≤ (L₂ : ℤ) * (L₁ : ℤ) :=
      mul_le_mul hdy1 hdx2 (abs_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hcast : ((det2 u₁ u₂ u₃).natAbs : ℤ) ≤ ((2 * (L₁ * L₂) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact_mod_cast habs
  exact_mod_cast hcast

/-- If `u₁ ≠ u₂` lie on `ℓ` and `u` does not lie on `ℓ`, then `det2 u₁ u₂ u ≠ 0`. -/
theorem det2_ne_zero_of_not_onLine {ℓ : (ℤ × ℤ) × ℤ} {u₁ u₂ u : ℕ × ℕ}
    (hne : u₁ ≠ u₂) (hu₁ : onLine ℓ u₁) (hu₂ : onLine ℓ u₂) (hu : ¬ onLine ℓ u) :
    det2 u₁ u₂ u ≠ 0 := by
  intro hdet
  set dx : ℤ := (u₂.1 : ℤ) - u₁.1; set dy : ℤ := (u₂.2 : ℤ) - u₁.2
  have hline_d : ℓ.1.2 * dx = ℓ.1.1 * dy := by dsimp only [dx, dy]; linarith
  have hdet_eq : dx * ((u.2 : ℤ) - u₁.2) = dy * ((u.1 : ℤ) - u₁.1) := by
    unfold det2 at hdet; dsimp only [dx, dy]; linarith
  have hdnz : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Prod.ext (by dsimp only [dx] at hall; omega) (by dsimp only [dy] at hall; omega))
  have hzero : ℓ.1.2 * ((u.1 : ℤ) - u₁.1) - ℓ.1.1 * ((u.2 : ℤ) - u₁.2) = 0 := by
    rcases hdnz with hdx | hdy
    · have hmul : dx * (ℓ.1.2 * ((u.1 : ℤ) - u₁.1) - ℓ.1.1 * ((u.2 : ℤ) - u₁.2)) = 0 := by
        rw [show dx * (ℓ.1.2 * ((u.1 : ℤ) - u₁.1) - ℓ.1.1 * ((u.2 : ℤ) - u₁.2)) =
          (ℓ.1.2 * dx) * ((u.1 : ℤ) - u₁.1) - ℓ.1.1 * (dx * ((u.2 : ℤ) - u₁.2)) by ring,
          hline_d, hdet_eq]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hdx
    · have hmul : dy * (ℓ.1.2 * ((u.1 : ℤ) - u₁.1) - ℓ.1.1 * ((u.2 : ℤ) - u₁.2)) = 0 := by
        rw [show dy * (ℓ.1.2 * ((u.1 : ℤ) - u₁.1) - ℓ.1.1 * ((u.2 : ℤ) - u₁.2)) =
          ℓ.1.2 * (dy * ((u.1 : ℤ) - u₁.1)) - (ℓ.1.1 * dy) * ((u.2 : ℤ) - u₁.2) by ring,
          ← hline_d, ← hdet_eq]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hdy
  exact hu (by unfold onLine at hu₁ ⊢; linarith)

/-- **2D Determinant Rigidity**: when `2 * L₁ * L₂ < p_min ^ 2`, any non-collinear triple
`(u₁, u₂, u₃)` inside `B = [0, L₁) × [0, L₂)` is simultaneously divisible by at most ONE prime
`p ∈ P` (with `p ≥ p_min` not dividing both linear coefficients `(a₁, a₂)`). -/
theorem common_divisors_noncollinear_triple_le_one {L₁ L₂ p_min : ℕ} {c a₁ a₂ : ℤ} {P : Finset ℕ}
    {u₁ u₂ u₃ : ℕ × ℕ}
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ge : ∀ p ∈ P, p_min ≤ p)
    (hP_not : ∀ p ∈ P, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hu₁ : u₁ ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hu₂ : u₂ ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hu₃ : u₃ ∈ Finset.range L₁ ×ˢ Finset.range L₂)
    (hdet : det2 u₁ u₂ u₃ ≠ 0) :
    (P.filter fun (p : ℕ) ↦
      (p : ℤ) ∣ (c + a₁ * (u₁.1 : ℤ) + a₂ * (u₁.2 : ℤ)) ∧
      (p : ℤ) ∣ (c + a₁ * (u₂.1 : ℤ) + a₂ * (u₂.2 : ℤ)) ∧
      (p : ℤ) ∣ (c + a₁ * (u₃.1 : ℤ) + a₂ * (u₃.2 : ℤ))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hd₁1, hd₁2, hd₁3⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hd₂1, hd₂2, hd₂3⟩
  have hcop : Nat.Coprime p₁ p₂ :=
    (Nat.coprime_primes (hP_prime p₁ hp₁P) (hP_prime p₂ hp₂P)).mpr hne
  have hdvd₁ : p₁ ∣ (det2 u₁ u₂ u₃).natAbs :=
    Int.ofNat_dvd_left.mp (prime_dvd_det2_of_three_dvd
      (hP_prime p₁ hp₁P) (hP_not p₁ hp₁P) hd₁1 hd₁2 hd₁3)
  have hdvd₂ : p₂ ∣ (det2 u₁ u₂ u₃).natAbs :=
    Int.ofNat_dvd_left.mp (prime_dvd_det2_of_three_dvd
      (hP_prime p₂ hp₂P) (hP_not p₂ hp₂P) hd₂1 hd₂2 hd₂3)
  have hprod_dvd : p₁ * p₂ ∣ (det2 u₁ u₂ u₃).natAbs := hcop.mul_dvd_of_dvd_of_dvd hdvd₁ hdvd₂
  have hdet_pos : 0 < (det2 u₁ u₂ u₃).natAbs := Int.natAbs_pos.mpr hdet
  have hle : p₁ * p₂ ≤ (det2 u₁ u₂ u₃).natAbs := Nat.le_of_dvd hdet_pos hprod_dvd
  have hbox : (det2 u₁ u₂ u₃).natAbs ≤ 2 * (L₁ * L₂) := natAbs_det2_le_two_mul_box hu₁ hu₂ hu₃
  have hge : p_min ^ 2 ≤ p₁ * p₂ := by
    rw [sq]; exact Nat.mul_le_mul (hP_ge p₁ hp₁P) (hP_ge p₂ hp₂P)
  omega

/-- **Point-Line Exclusion**: if `2 * L₁ * L₂ < p_min ^ 2` and a line `ℓ` contains at least two
points of `B = [0, L₁) × [0, L₂)`, then at any box point `u ∈ B` off `ℓ`, at most ONE prime from
`onLinePrimes B f P ℓ` can divide `f u`. -/
theorem point_line_exclusion_le_one {L₁ L₂ p_min : ℕ} {c a₁ a₂ : ℤ} {P : Finset ℕ}
    {ℓ : (ℤ × ℤ) × ℤ} {u : ℕ × ℕ}
    (hP_prime : ∀ p ∈ P, Nat.Prime p) (hP_ge : ∀ p ∈ P, p_min ≤ p)
    (hP_not : ∀ p ∈ P, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hℓ_pts : 2 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ)).card)
    (huB : u ∈ Finset.range L₁ ×ˢ Finset.range L₂) (hu_off : ¬ onLine ℓ u) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
    ((onLinePrimes B f P ℓ).filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ 1 := by
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (B.filter (onLine ℓ)).card)
  have hdet : det2 u₁ u₂ u ≠ 0 := det2_ne_zero_of_not_onLine hne
    (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2 hu_off
  refine (Finset.card_le_card (fun p hp ↦ ?_)).trans
    (common_divisors_noncollinear_triple_le_one (c := c) (a₁ := a₁) (a₂ := a₂)
      hP_prime hP_ge hP_not hpmin_sq
      (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 huB hdet)
  rcases Finset.mem_filter.mp hp with ⟨hpℓ, hpu⟩
  rcases Finset.mem_filter.mp hpℓ with ⟨hpP, hall⟩
  exact Finset.mem_filter.mpr ⟨hpP, hall u₁ hu₁, hall u₂ hu₂, hpu⟩

/-- **Sharp Pairwise Heavy-Line Intersection Bound**: if two lines `ℓ₁, ℓ₂` each have at least two
points in `B` and do NOT intersect inside `B`, and `P_nc` is pair-covered by `B` with per-prime
incidence cap `R`, then `min |onLinePrimes B f P_nc ℓ₁| |onLinePrimes B f P_nc ℓ₂| ≤ R + 1`. -/
theorem heavy_lines_intersect_in_box_sharp {L₁ L₂ p_min R : ℕ} {c a₁ a₂ : ℤ} {P_nc : Finset ℕ}
    {ℓ₁ ℓ₂ : (ℤ × ℤ) × ℤ}
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hdeg : ∀ p ∈ P_nc,
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ R)
    (hcov : ∀ p ∈ P_nc, ∀ q ∈ P_nc, p ≠ q →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hℓ₁_pts : 2 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₁)).card)
    (hℓ₂_pts : 2 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₂)).card)
    (hdisj : (Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₁) ∩
      (Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₂) = ∅) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
    min (onLinePrimes B f P_nc ℓ₁).card (onLinePrimes B f P_nc ℓ₂).card ≤ R + 1 := by
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
  set Q₁ := onLinePrimes B f P_nc ℓ₁
  set Q₂ := onLinePrimes B f P_nc ℓ₂
  by_contra hgt
  have hQ₁_ge : R + 2 ≤ Q₁.card := by omega
  have hQ₂_ge : R + 2 ≤ Q₂.card := by omega
  have hdisj' : Disjoint (B.filter (onLine ℓ₁)) (B.filter (onLine ℓ₂)) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hdisj
  have hnot_on1 : ∀ u ∈ B.filter (onLine ℓ₂), ¬ onLine ℓ₁ u := fun u hu h1 ↦
    Finset.disjoint_right.mp hdisj' hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, h1⟩)
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q₂.card)
  have hℓ₂_le_R : (B.filter (onLine ℓ₂)).card ≤ R := by
    refine (Finset.card_le_card fun u hu ↦ ?_).trans (hdeg q₀ (Finset.mem_filter.mp hq₀).1)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hq₀).2 u hu⟩
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (onLine ℓ₂)).card)
  have hinter_le_one : (Q₁ ∩ Q₂).card ≤ 1 := by
    refine (Finset.card_le_card fun p hp ↦ ?_).trans
      (point_line_exclusion_le_one (c := c) (a₁ := a₁) (a₂ := a₂)
        hP_prime hP_ge hP_not hpmin_sq hℓ₁_pts (Finset.mem_filter.mp hu₂).1 (hnot_on1 u₂ hu₂))
    rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_filter.mpr ⟨hp1, (Finset.mem_filter.mp hp2).2 u₂ hu₂⟩
  set A := Q₁ \ Q₂
  have hA_card : R + 1 ≤ A.card := by
    have : A.card + (Q₁ ∩ Q₂).card = Q₁.card := by
      dsimp only [A]
      rw [show Q₁ \ Q₂ = Q₁ \ (Q₁ ∩ Q₂) by ext x; simp]
      exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    omega
  set A_bad := A.filter fun (p : ℕ) ↦ ∃ u ∈ B.filter (onLine ℓ₂), (p : ℤ) ∣ f u
  have hAbad_sub : A_bad ⊆
      (B.filter (onLine ℓ₂)).biUnion fun u ↦ Q₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u :=
    fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpA, u, hu, hpu⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpA).1, hpu⟩⟩
  have hAbad_le_R : A_bad.card ≤ R := by
    have h1 := (Finset.card_le_card hAbad_sub).trans
      (Finset.card_biUnion_le_card_mul _ _ 1 fun u hu ↦
        point_line_exclusion_le_one (c := c) (a₁ := a₁) (a₂ := a₂)
          hP_prime hP_ge hP_not hpmin_sq hℓ₁_pts (Finset.mem_filter.mp hu).1 (hnot_on1 u hu))
    omega
  have hgood_pos : 0 < (A \ A_bad).card := by
    have : (A \ A_bad).card + A_bad.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hgood_pos
  have hpA := (Finset.mem_sdiff.mp hp).1
  have hp_not_bad := (Finset.mem_sdiff.mp hp).2
  have hpQ₁ := (Finset.mem_sdiff.mp hpA).1
  have hp_not_Q₂ := (Finset.mem_sdiff.mp hpA).2
  have hpP := (Finset.mem_filter.mp hpQ₁).1
  have hp_off_ℓ₂ : ∀ u ∈ B.filter (onLine ℓ₂), ¬ (p : ℤ) ∣ f u := fun u hu hpu ↦
    hp_not_bad (Finset.mem_filter.mpr ⟨hpA, u, hu, hpu⟩)
  set Sp_off := (B.filter fun u ↦ (p : ℤ) ∣ f u).filter fun u ↦ ¬ onLine ℓ₂ u
  have hQ₂_sub : Q₂ ⊆ Sp_off.biUnion fun u ↦ Q₂.filter fun (q : ℕ) ↦ (q : ℤ) ∣ f u :=
    fun q hq ↦ by
      have hpq : p ≠ q := fun h ↦ hp_not_Q₂ (h ▸ hq)
      obtain ⟨u, huB, hpu, hqu⟩ := hcov p hpP q (Finset.mem_filter.mp hq).1 hpq
      have hu_off : ¬ onLine ℓ₂ u := fun h2 ↦ hp_off_ℓ₂ u (Finset.mem_filter.mpr ⟨huB, h2⟩) hpu
      exact Finset.mem_biUnion.mpr ⟨u,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huB, hpu⟩, hu_off⟩,
        Finset.mem_filter.mpr ⟨hq, hqu⟩⟩
  have hQ₂_le : Q₂.card ≤ R := by
    have h1 := (Finset.card_le_card hQ₂_sub).trans
      (Finset.card_biUnion_le_card_mul _ _ 1 fun u hu ↦
        point_line_exclusion_le_one (c := c) (a₁ := a₁) (a₂ := a₂)
          hP_prime hP_ge hP_not hpmin_sq hℓ₂_pts
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 (Finset.mem_filter.mp hu).2)
    have h2 : Sp_off.card ≤ R := (Finset.card_filter_le _ _).trans (hdeg p hpP)
    omega
  omega

/-- **Pairwise Heavy-Line Intersection Bound (`3 * R + 1` threshold)**: if two lines `ℓ₁, ℓ₂`
each contain at least two points of `B` and do NOT intersect inside `B`, then
`min |onLinePrimes B f P_nc ℓ₁| |onLinePrimes B f P_nc ℓ₂| ≤ 3 * R + 1`. -/
theorem heavy_lines_intersect_in_box {L₁ L₂ p_min R : ℕ} {c a₁ a₂ : ℤ} {P_nc : Finset ℕ}
    {ℓ₁ ℓ₂ : (ℤ × ℤ) × ℤ}
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hdeg : ∀ p ∈ P_nc,
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ R)
    (hcov : ∀ p ∈ P_nc, ∀ q ∈ P_nc, p ≠ q →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hℓ₁_pts : 2 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₁)).card)
    (hℓ₂_pts : 2 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₂)).card)
    (hdisj : (Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₁) ∩
      (Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₂) = ∅) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)
    min (onLinePrimes B f P_nc ℓ₁).card (onLinePrimes B f P_nc ℓ₂).card ≤ 3 * R + 1 :=
  (heavy_lines_intersect_in_box_sharp hP_prime hP_ge hP_not hpmin_sq hdeg hcov
    hℓ₁_pts hℓ₂_pts hdisj).trans (by omega)

/-- Contrapositive form of `heavy_lines_intersect_in_box`: any two heavy lines
(`|onLinePrimes B f P_nc ℓ| > 3 * R + 1`) with at least two box points MUST intersect inside `B`. -/
theorem heavy_lines_inter_nonempty {L₁ L₂ p_min R : ℕ} {c a₁ a₂ : ℤ} {P_nc : Finset ℕ}
    {ℓ₁ ℓ₂ : (ℤ × ℤ) × ℤ}
    (hP_prime : ∀ p ∈ P_nc, Nat.Prime p) (hP_ge : ∀ p ∈ P_nc, p_min ≤ p)
    (hP_not : ∀ p ∈ P_nc, ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂))
    (hpmin_sq : 2 * (L₁ * L₂) < p_min ^ 2)
    (hdeg : ∀ p ∈ P_nc,
      ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))).card ≤ R)
    (hcov : ∀ p ∈ P_nc, ∀ q ∈ P_nc, p ≠ q →
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (p : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) ∧
        (q : ℤ) ∣ (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)))
    (hℓ₁_pts : 2 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₁)).card)
    (hℓ₂_pts : 2 ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₂)).card)
    (hheavy₁ : 3 * R + 1 <
      (onLinePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc ℓ₁).card)
    (hheavy₂ : 3 * R + 1 <
      (onLinePrimes (Finset.range L₁ ×ˢ Finset.range L₂)
        (fun v ↦ c + a₁ * (v.1 : ℤ) + a₂ * (v.2 : ℤ)) P_nc ℓ₂).card) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₁) ∩
      (Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ₂)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle := heavy_lines_intersect_in_box hP_prime hP_ge hP_not hpmin_sq hdeg hcov
    hℓ₁_pts hℓ₂_pts hemp
  dsimp only at hle
  omega

/-! ### 4. Cubic Szemeredi-Trotter Moment Bound and Non-Heavy Free Primes -/

/-- Embedded lattice point set `U ⊆ ℕ × ℕ` inside `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def latPts (U : Finset (ℕ × ℕ)) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact U.image fun u ↦ AffineSubspace.gridPt u.1 u.2

/-- Determined real affine lines of `E` whose point count lies in `[lo, hi]`. -/
@[expose] noncomputable def richDeterminedLines {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Finset V) (lo hi : ℕ) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (AffineSubspace.determinedLines ℝ E).filter fun L ↦
    lo ≤ L.pointCount E ∧ L.pointCount E ≤ hi

/-- Non-heavy free primes in `P_nc`: primes that do not lie in `onLinePrimes B f P_nc ℓ` for any
primitive integer line `ℓ` with `≥ 2` box points and `|onLinePrimes B f P_nc ℓ| > 3 * R + 1`. -/
@[expose] noncomputable def nonHeavyFreePrimes
    (B : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ) (P_nc : Finset ℕ) (R : ℕ) : Finset ℕ := by
  classical
  exact P_nc.filter fun p ↦
    ¬ ∃ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 ∧ 2 ≤ (B.filter (onLine ℓ)).card ∧
      p ∈ onLinePrimes B f P_nc ℓ ∧ 3 * R + 1 < (onLinePrimes B f P_nc ℓ).card

/-- `nonHeavyFreePrimes B f P_nc R` is always a subset of `P_nc`. -/
theorem nonHeavyFreePrimes_subset (B : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ) (P_nc : Finset ℕ) (R : ℕ) :
    nonHeavyFreePrimes B f P_nc R ⊆ P_nc := by
  classical exact Finset.filter_subset _ P_nc

/-- Non-vacuity helper: if no primitive line with `≥ 2` box points carries more than `3 * R + 1`
on-line primes from `P_nc`, then `nonHeavyFreePrimes B f P_nc R = P_nc`. -/
theorem nonHeavyFreePrimes_eq_self (B : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ) (P_nc : Finset ℕ) (R : ℕ)
    (hno : ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 → 2 ≤ (B.filter (onLine ℓ)).card →
      (onLinePrimes B f P_nc ℓ).card ≤ 3 * R + 1) :
    nonHeavyFreePrimes B f P_nc R = P_nc := by
  classical
  ext p
  simp only [nonHeavyFreePrimes, Finset.mem_filter, and_iff_left_iff_imp]
  rintro _ ⟨ℓ, hprim, h2, _, hgt⟩
  exact absurd hgt (not_lt.mpr (hno ℓ hprim h2))

private theorem sum_inv_Icc_le_log {B : ℕ} (hB : 2 ≤ B) :
    ∑ k ∈ Finset.Icc 3 B, (k : ℝ)⁻¹ ≤ Real.log (B : ℝ) := by
  have hstep : ∀ k : ℕ, 3 ≤ k → (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hexp : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (-(k : ℝ)⁻¹) := by
      have h1 := Real.add_one_le_exp (-(k : ℝ)⁻¹)
      have h2 : -(k : ℝ)⁻¹ + 1 = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [hcast]; field_simp [hk_pos.ne']; ring
      linarith
    have hlog := (Real.log_le_log (div_pos hk1_pos hk_pos) hexp).trans_eq (Real.log_exp _)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    linarith
  have htel : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Finset.Icc 3 n, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
        Real.log (n : ℝ) - Real.log 2 := by
    refine Nat.le_induction ?_ ?_
    · rw [Finset.Icc_eq_empty_of_lt (by decide : 2 < 3), Finset.sum_empty]
      simp [Nat.cast_ofNat]
    · intro b hb ih
      rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ b + 1), ih, Nat.add_sub_cancel]
      ring
  have hsum : ∑ k ∈ Finset.Icc 3 B, (k : ℝ)⁻¹ ≤
      ∑ k ∈ Finset.Icc 3 B, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Icc.mp hk).1
  rw [htel B hB] at hsum
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private theorem sum_cube_card_exactRichLinesFinset_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Finset V) {B : ℕ} (hB : 2 ≤ B) :
    ∑ k ∈ Finset.Icc 2 B, (k : ℝ) ^ 3 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) ≤
      8 * ((AffineSubspace.richLinesFinset ℝ E 2).card : ℝ) +
        ∑ k ∈ Finset.Icc 3 B, 3 * (k : ℝ) ^ 2 *
          ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ) := by
  have hexact : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Finset.Icc 2 n,
          (k : ℝ) ^ 3 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) =
        8 * ((AffineSubspace.richLinesFinset ℝ E 2).card : ℝ) -
          (n : ℝ) ^ 3 * ((AffineSubspace.richLinesFinset ℝ E (n + 1)).card : ℝ) +
          ∑ k ∈ Finset.Icc 3 n,
            ((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3) *
              ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ) := by
    refine Nat.le_induction ?_ ?_
    · rw [Finset.Icc_self, Finset.sum_singleton,
        Finset.Icc_eq_empty_of_lt (by decide : 2 < 3), Finset.sum_empty, add_zero,
        AffineSubspace.card_exactRichLinesFinset_eq_sub,
        Nat.cast_sub (Finset.card_le_card
          (AffineSubspace.richLinesFinset_subset_of_le ℝ E (Nat.le_succ 2)))]
      norm_num; ring
    · intro b hb ih
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ b + 1), ih,
        Finset.sum_Icc_succ_top (by omega : 3 ≤ b + 1),
        AffineSubspace.card_exactRichLinesFinset_eq_sub ℝ E (b + 1),
        Nat.cast_sub (Finset.card_le_card
          (AffineSubspace.richLinesFinset_subset_of_le ℝ E (Nat.le_succ _)))]
      push_cast; ring
  have hsum :
      ∑ k ∈ Finset.Icc 3 B,
          ((k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3) * ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ) ≤
        ∑ k ∈ Finset.Icc 3 B,
          3 * (k : ℝ) ^ 2 * ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hcard : (0 : ℝ) ≤ ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ) := Nat.cast_nonneg _
    have hdiff : (k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3 ≤ 3 * (k : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hdiff hcard
  have hdrop : (0 : ℝ) ≤ (B : ℝ) ^ 3 * ((AffineSubspace.richLinesFinset ℝ E (B + 1)).card : ℝ) :=
    by positivity
  linarith [hexact B hB]

/-- **Cubic Szemeredi-Trotter moment bound**: in any 2-dimensional real vector space `V`, for any
finite point set `E` and richness cap `B ≥ 2`, the sum of cubes of point counts over
`richDeterminedLines E 2 B` is bounded by
`16384 * (|E| ^ 2 * (1 + log B) + |E| * B ^ 2)`. -/
theorem sum_cube_pointCount_le_szemerediTrotter {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hdim : Module.finrank ℝ V = 2) (E : Finset V) {B : ℕ} (hB : 2 ≤ B) :
    ∑ L ∈ richDeterminedLines E 2 B, (L.pointCount E : ℝ) ^ 3 ≤
      16384 * ((E.card : ℝ) ^ 2 * (1 + Real.log (B : ℝ)) + (E.card : ℝ) * (B : ℝ) ^ 2) := by
  classical
  set Lines := richDeterminedLines E 2 B
  set M : ℝ := (E.card : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hB_r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB2_ge4 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  have hfib : ∑ L ∈ Lines, (L.pointCount E : ℝ) ^ 3 =
      ∑ k ∈ Finset.Icc 2 B,
        (k : ℝ) ^ 3 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Lines) (t := Finset.Icc 2 B)
      (g := fun L ↦ L.pointCount E)
      (fun L hL ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hL).2)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfilt : Lines.filter (fun L ↦ L.pointCount E = k) =
        AffineSubspace.exactRichLinesFinset ℝ E k := by
      ext L
      simp only [Lines, richDeterminedLines, Finset.mem_filter,
        AffineSubspace.mem_exactRichLinesFinset_iff, AffineSubspace.mem_determinedLines_iff]
      rcases Finset.mem_Icc.mp hk with ⟨hk2, hkB⟩
      constructor
      · rintro ⟨⟨⟨hL, h2⟩, _⟩, rfl⟩; exact ⟨hL, h2, rfl⟩
      · rintro ⟨hL, h2, rfl⟩; exact ⟨⟨⟨hL, h2⟩, hk2, hkB⟩, rfl⟩
    rw [Finset.sum_congr rfl fun L hL ↦ by rw [(Finset.mem_filter.mp hL).2],
      Finset.sum_const, nsmul_eq_mul, hfilt, mul_comm]
  rw [hfib]
  have hAbel := sum_cube_card_exactRichLinesFinset_le E hB
  have h2_term : 8 * ((AffineSubspace.richLinesFinset ℝ E 2).card : ℝ) ≤
      4096 * M ^ 2 + 16384 * M := by
    have hst2 := AffineSubspace.card_richLinesFinset_le_szemerediTrotter hdim E le_rfl
    have hpow2 : ((2 : ℕ) : ℝ) ^ (-3 : ℝ) = (8 : ℝ)⁻¹ := by
      rw [Nat.cast_ofNat, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      norm_num
    rw [hpow2] at hst2
    have h2 : ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2] at hst2
    linarith
  have hsum_term :
      ∑ k ∈ Finset.Icc 3 B,
          3 * (k : ℝ) ^ 2 * ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ) ≤
        12288 * M ^ 2 * Real.log (B : ℝ) + 12288 * M * (B : ℝ) ^ 2 := by
    have hpt : ∀ k ∈ Finset.Icc 3 B,
        3 * (k : ℝ) ^ 2 * ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ) ≤
          12288 * M ^ 2 * (k : ℝ)⁻¹ + 12288 * M * (k : ℝ) := by
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hst := AffineSubspace.card_richLinesFinset_le_szemerediTrotter hdim E (by omega : 2 ≤ k)
      have hkpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (-3 : ℝ) = (k : ℝ)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hkpos.le,
          Real.rpow_natCast]
        field_simp [hkpos.ne']
      calc 3 * (k : ℝ) ^ 2 * ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ)
          ≤ 3 * (k : ℝ) ^ 2 * (4096 * (M ^ 2 * (k : ℝ) ^ (-3 : ℝ) + M * (k : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hst (by positivity)
        _ = 12288 * M ^ 2 * ((k : ℝ) ^ 2 * (k : ℝ) ^ (-3 : ℝ)) +
            12288 * M * ((k : ℝ) ^ 2 * (k : ℝ)⁻¹) := by ring
        _ = 12288 * M ^ 2 * (k : ℝ)⁻¹ + 12288 * M * (k : ℝ) := by
            rw [hkpow]; field_simp [hkpos.ne']
    have hlin : ∑ k ∈ Finset.Icc 3 B, (k : ℝ) ≤ (B : ℝ) ^ 2 := by
      have h1 : ∑ k ∈ Finset.Icc 3 B, (k : ℝ) ≤ ∑ _k ∈ Finset.Icc 3 B, (B : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ by exact_mod_cast (Finset.mem_Icc.mp hk).2
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
      have hc : ((B + 1 - 3 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show B + 1 - 3 ≤ B by omega)
      nlinarith
    calc ∑ k ∈ Finset.Icc 3 B,
            3 * (k : ℝ) ^ 2 * ((AffineSubspace.richLinesFinset ℝ E k).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 3 B, (12288 * M ^ 2 * (k : ℝ)⁻¹ + 12288 * M * (k : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = 12288 * M ^ 2 * ∑ k ∈ Finset.Icc 3 B, (k : ℝ)⁻¹ +
          12288 * M * ∑ k ∈ Finset.Icc 3 B, (k : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 12288 * M ^ 2 * Real.log (B : ℝ) + 12288 * M * (B : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log hB) (by positivity))
            (mul_le_mul_of_nonneg_left hlin (by positivity))
  have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by linarith)
  have h16 : 16384 * M ≤ 4096 * M * (B : ℝ) ^ 2 := by nlinarith
  have hM2 : 0 ≤ M ^ 2 * Real.log (B : ℝ) := by positivity
  have hM2' : 0 ≤ M ^ 2 := sq_nonneg M
  linarith

end Papers.rank2_umans_wang_refutation

end
