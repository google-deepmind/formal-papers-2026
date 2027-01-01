/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "A Calculator for Twin-Prime Bounds". Copyright (c) 2026 Brian Mingus.
DOI 10.83249/0a6k-8r10, https://zenodo.org/records/25637759
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The source is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: Selected results were formalized in Lean 4 and reorganized into modules
under Papers.twin_prime_sieve_bounds. The companion proofs were adapted from
https://github.com/mingusb/twin-primes-palomar and https://github.com/mingusb/twin-primes.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Tactic.LinearCombination

/-!
# Recovering a twin count from positive weighted sums

For the prime starts p in (X, 2X], weight p by r raised to the number
of prime factors of p + 2, counted with multiplicity, minus one. The
constant coefficient counts twin starts. The statements describe exact
cancellation, stability under absolute error, and the limits of recovery
in the histogram model. None supplies estimates valid for every X.
-/


namespace Papers.twin_prime_sieve_bounds

@[expose] public section

noncomputable section
open Finset Filter Real
open ArithmeticFunction
open scoped Topology

namespace Strip
/-- Prime starts strictly above X and no greater than twice X. -/
def primes (X : ℕ) := (Ioc X (2 * X)).filter Nat.Prime
end Strip
open Strip

namespace GapTwo
namespace Tail
/-- Sum of `f (cardFactors (p + 2))` over prime starts in `(X, 2 * X]`. -/
def total (f : ℕ → ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, f (cardFactors (p + 2))
end Tail
namespace Soft
/-- Power-sum generating function `∑ r ^ (Ω(p + 2) - 1)` over prime starts. -/
def mass (r : ℝ) (X : ℕ) := Tail.total (fun k => r ^ (k - 1)) X
/-- Finset of twin-prime starts in `(X, 2 * X]`. -/
def twins (X : ℕ) := (primes X).filter fun p => Nat.Prime (p + 2)
end Soft
namespace Shared
/-- Twin-prime infinitude predicate for arbitrary thresholds. -/
def Goal : Prop := ∀ k : ℕ, ∃ p > k, Nat.Prime p ∧ Nat.Prime (p + 2)
end Shared
namespace Drift
/-- Iterated logarithm scale `log (log X)`. -/
def scale (X : ℕ) := log (log X)
end Drift
namespace Moments
/-- Logarithmic sampling ratio `1 / (2 * log (log X))`. -/
def ratioRate (X : ℕ) := 1 / (2 * Drift.scale X)
/-- Existence of arbitrarily large `X` satisfying `P X`. -/
def arbitrarily (P : ℕ → Prop) := ∀ N : ℕ, ∃ X ≥ N, P X
/-- Single-step dyadic difference `2 * mass (r / 2) X - mass r X`. -/
def gap (r : ℝ) (X : ℕ) := 2 * Soft.mass (r / 2) X - Soft.mass r X
end Moments
open Moments

theorem Drift.scale_limit : Tendsto Drift.scale atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
namespace Moments
theorem rate_small : ∀ᶠ X : ℕ in atTop, 0 < ratioRate X ∧ ratioRate X ≤ 1 := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X l
  have p : 0 < 2 * Drift.scale X := by linarith
  exact ⟨one_div_pos.mpr p, (div_le_one p).mpr (by linarith)⟩
end Moments

namespace Lift

-- LiftKernel
/-- Iterated Richardson-style elimination sum `raw m r X`. -/
def raw : ℕ → ℝ → ℕ → ℝ
  | 0, r, X => Soft.mass r X
  | m + 1, r, X => raw m r X - 2 ^ (m + 1) * raw m (r / 2) X

/-- Cumulative leading-factor multiplier `(2 ^ k - 1)` product. -/
def gain : ℕ → ℝ
  | 0 => 1
  | m + 1 => (2 ^ (m + 1) - 1) * gain m

/-- Normalized residual multiplier remaining on degree `j` after `m` steps. -/
def residual : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, j => (1 - 2 ^ (m + 1) / 2 ^ j) * residual m j

/-- Negated odd-order Richardson estimator `-raw (2 * d + 1) r X`. -/
def value (d : ℕ) (r : ℝ) (X : ℕ) := -raw (2 * d + 1) r X

theorem expansion (m : ℕ) (r : ℝ) (X : ℕ) :
    raw m r X = ∑ p ∈ primes X,
      residual m (cardFactors (p + 2) - 1) * r ^ (cardFactors (p + 2) - 1) := by
  induction m generalizing r with
  | zero => simp [raw,residual,Soft.mass,Tail.total]
  | succ m ih =>
    rw [raw,ih,ih,Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [residual,div_pow]
    ring

theorem zero_after {m j : ℕ} (a : 0 < j) (b : j ≤ m) :
    residual m j = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [residual]
    rcases (Nat.le_succ_iff.mp b) with h|h
    · rw [ih h,mul_zero]
    rw [h,div_self (by positivity),sub_self,zero_mul]

theorem decreasing (m : ℕ) {j : ℕ} (p : 0 < j) :
    0 ≤ residual (m + 1) j ∧ residual (m + 1) j ≤ residual m j := by
  induction m with
  | zero =>
    simp only [residual,mul_one]
    have v : (2 : ℝ) ^ (0 + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) p
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr v),sub_le_self _ (by positivity)⟩
  | succ m ih =>
    by_cases h : j ≤ m + 1
    · rw [zero_after p h,zero_after p (by omega)]
      exact ⟨le_rfl,le_rfl⟩
    rw [residual]
    have v : (2 : ℝ) ^ (m + 1 + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr v)) ih.1,
      mul_le_of_le_one_left ih.1 (sub_le_self _ (by positivity))⟩

theorem unit (m : ℕ) {j : ℕ} (p : 0 < j) :
    0 ≤ residual m j ∧ residual m j ≤ 1 := by
  induction m with
  | zero => simp [residual]
  | succ m ih => exact ⟨(decreasing m p).1,(decreasing m p).2.trans ih.2⟩

theorem at_zero (m : ℕ) : residual m 0 = (-1 : ℝ) ^ m * gain m := by
  induction m with
  | zero => norm_num [gain,residual]
  | succ m ih => rw [residual,ih,gain,pow_succ (-1 : ℝ),pow_zero,div_one]; ring

theorem at_pair (d : ℕ) : residual (2 * d + 1) 0 = -gain (2 * d + 1) := by
  rw [at_zero,pow_succ,pow_mul]
  norm_num


-- LiftGain
theorem step (m : ℕ) : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) - 1 := by
  rw [pow_succ]
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=m)]

theorem gain_ge (m : ℕ) : 1 ≤ gain m := by
  induction m with
  | zero => simp [gain]
  | succ m ih =>
    rw [gain]
    exact one_le_mul_of_one_le_of_one_le
      ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (step m)) ih

theorem gain_mono : Monotone gain := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [gain]
  exact le_mul_of_one_le_left (zero_le_one.trans (gain_ge m))
    ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (step m))

theorem quadratic (d : ℕ) : (2 : ℝ) ^ (d * (2 * d + 1)) ≤ gain (2 * d + 1) := by
  induction d with
  | zero => norm_num [gain]
  | succ d ih =>
    let i := 2 * d + 1
    have q : (d + 1) * (2 * (d + 1) + 1) = (i + 1) + (i + d * (2 * d + 1)) := by unfold i;ring
    rw [q,pow_add,pow_add 2 i (d * (2 * d + 1)),show 2 * (d + 1) + 1 = i + 1 + 1 by unfold i;omega,
      gain,gain]
    exact mul_le_mul (step (i + 1))
      (mul_le_mul (step i) ih (by positivity) ((by positivity : (0 : ℝ) ≤ 2 ^ i).trans (step i)))
      (by positivity) ((by positivity : (0 : ℝ) ≤ 2 ^ (i + 1)).trans (step (i + 1)))

/-- Truncation depth chosen as a function of `Nat.log 2 X`. -/
def depth (X : ℕ) := (Nat.log 2 X / 2).sqrt + 1

theorem dominates (X : ℕ) : (X : ℝ) < gain (2 * depth X + 1) := by
  have q : Nat.log 2 X / 2 < depth X * depth X := Nat.lt_succ_sqrt _
  have u : Nat.log 2 X + 1 ≤ depth X * (2 * depth X + 1) := by
    rw [show depth X * (2 * depth X + 1) = 2 * (depth X * depth X) + depth X by ring]
    omega
  have w := (Nat.lt_pow_succ_log_self (x:=X) (by decide : 1 < 2)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) u)
  exact (show (X : ℝ) < (2 : ℝ) ^ (depth X * (2 * depth X + 1)) by exact_mod_cast w).trans_le
    (quadratic _)


-- LiftExact
/-- Worst-case error envelope summed over higher-degree terms. -/
def debt (m : ℕ) (r : ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, if (p + 2).Prime then (0 : ℝ)
    else residual m (cardFactors (p + 2) - 1) * r ^ (cardFactors (p + 2) - 1)

theorem breakdown (d : ℕ) (r : ℝ) (X : ℕ) :
    value d r X = gain (2 * d + 1) * ((Soft.twins X).card : ℝ) - debt (2 * d + 1) r X := by
  simp only [value,expansion,←sum_neg_distrib,Soft.twins,←sum_boole,Finset.mul_sum,
    debt,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  split
  next h => rw [cardFactors_apply_prime h,Nat.sub_self,pow_zero,at_pair];ring
  next => ring

theorem index {p : ℕ} (e : ¬ (p + 2).Prime) : 0 < cardFactors (p + 2) - 1 := by
  have u := cardFactors_pos_iff_one_lt.mpr (show 1 < p + 2 by omega)
  have w : cardFactors (p + 2) ≠ 1 := mt cardFactors_eq_one_iff_prime.mp e
  omega

theorem debt_nonnegative {r : ℝ} (u : 0 ≤ r) (m X : ℕ) : 0 ≤ debt m r X := by
  apply sum_nonneg
  intro p _
  split
  · exact le_rfl
  next e => exact mul_nonneg (unit m (index e)).1 (pow_nonneg u _)

theorem debt_mono {r : ℝ} (u : 0 ≤ r) (X : ℕ) :
    Antitone (fun m => debt m r X) := by
  refine antitone_nat_of_succ_le fun m => ?_
  apply sum_le_sum
  intro p _
  split
  · exact le_rfl
  next e => exact mul_le_mul_of_nonneg_right (decreasing m (index e)).2 (pow_nonneg u _)

theorem remainder {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1) (m X : ℕ) :
    debt m r X ≤ X * r ^ (m + 1) := by
  have a : (primes X).card ≤ X := by
    unfold primes
    exact (card_le_card (filter_subset _ _)).trans (by simp [two_mul])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (pow_nonneg u (m + 1)))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p _
  split
  · positivity
  next e =>
    rcases le_or_gt (cardFactors (p + 2) - 1) m with l|l
    · rw [zero_after (index e) l,zero_mul];positivity
    exact (mul_le_of_le_one_left (pow_nonneg u _) (unit m (index e)).2).trans
      (pow_le_pow_of_le_one u b l)

theorem exact_at {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1) {X d : ℕ}
    (h : (X : ℝ) * r ^ (2 * d + 2) < gain (2 * d + 1)) :
    0 < value d r X ↔ 0 < (Soft.twins X).card := by
  rw [breakdown,sub_pos]
  constructor
  · intro v
    by_contra! q
    rw [Nat.le_zero.mp q,Nat.cast_zero,mul_zero] at v
    exact v.not_ge (debt_nonnegative u _ _)
  intro g
  have p := gain_ge (2 * d + 1)
  exact ((remainder u b (2 * d + 1) X).trans_lt h).trans_le
    (le_mul_of_one_le_right (by linarith only [p]) (Nat.one_le_cast.mpr g))

theorem decision {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1) (X : ℕ) :
    0 < value (depth X) r X ↔ 0 < (Soft.twins X).card :=
  exact_at u b ((mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ u b)).trans_lt
    (dominates X))


-- LiftGoal
/-- Positivity predicate for the depth-indexed moment estimator. -/
def succeeds (X : ℕ) := 0 < value (depth X) (ratioRate X) X

theorem window_exact : ∀ᶠ X : ℕ in atTop,
    succeeds X ↔ ∃ p : ℕ, X < p ∧ p ≤ 2 * X ∧ p.Prime ∧ (p + 2).Prime := by
  filter_upwards [rate_small] with X g
  rw [succeeds,decision g.1.le g.2,card_pos]
  simp only [Finset.Nonempty,Soft.twins,primes,mem_filter,mem_Ioc,and_assoc]

theorem goal : arbitrarily succeeds ↔ Shared.Goal := by
  obtain ⟨k,h⟩ := eventually_atTop.mp window_exact
  constructor
  · intro g N
    obtain ⟨X,u,p⟩ := g (N + k)
    obtain ⟨q,v,_,a,b⟩ := (h X (by omega)).mp p
    exact ⟨q,by omega,a,b⟩
  intro g N
  obtain ⟨p,u,v,w⟩ := g (N + k + 1)
  exact ⟨p - 1,by omega,(h _ (by omega : k ≤ p - 1)).mpr ⟨p,by omega,by omega,v,w⟩⟩


-- LiftStable
/-- Iterated Richardson extrapolator applied to an arbitrary oracle `f`. -/
def extrapolate (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => f t
  | m + 1, t => (2 ^ (m + 1) * extrapolate f m (t / 2) - extrapolate f m t) / (2 ^ (m + 1) - 1)

theorem normalize (m X : ℕ) (t : ℝ) :
    extrapolate (fun z => Soft.mass z X) m t = (-1 : ℝ) ^ m * raw m t X / gain m := by
  induction m generalizing t with
  | zero => simp [extrapolate,raw,gain]
  | succ m ih =>
    have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
    have p : 0 < (2 : ℝ) ^ (m + 1) - 1 := (by positivity : 0 < (2 : ℝ) ^ m).trans_le (step m)
    rw [extrapolate,ih,ih,raw,gain,pow_succ (-1 : ℝ)]
    field_simp
    ring

theorem odd (d X : ℕ) (t : ℝ) :
    extrapolate (fun z => Soft.mass z X) (2 * d + 1) t = value d t X / gain (2 * d + 1) := by
  rw [normalize,pow_succ (-1 : ℝ),pow_mul]
  norm_num [value]

/-- Total `ℓ¹` noise sensitivity multiplier of `extrapolate` after `m` steps. -/
def sensitivity : ℕ → ℝ
  | 0 => 1
  | m + 1 => (2 ^ (m + 1) + 1) / (2 ^ (m + 1) - 1) * sensitivity m

theorem sens_pos (m : ℕ) : 0 < sensitivity m := by
  induction m with
  | zero => norm_num [sensitivity]
  | succ m ih =>
    have p : 0 < (2 : ℝ) ^ (m + 1) - 1 := (by positivity : 0 < (2 : ℝ) ^ m).trans_le (step m)
    rw [sensitivity]
    positivity

/-- Normalized error amplification envelope for `sensitivity m`. -/
def envelope (m : ℕ) := (2 ^ m + 1) / (2 ^ m - 1) * sensitivity m

theorem tighter {m : ℕ} (p : 0 < m) : envelope (m + 1) ≤ envelope m := by
  have w := sens_pos m
  have u : 0 < (2 : ℝ) ^ m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) p.ne')
  have q : 0 < (2 : ℝ) ^ m * 2 - 1 := by linarith
  rw [envelope,envelope,sensitivity,pow_succ]
  field_simp
  linarith only

theorem stable (m : ℕ) : sensitivity m ≤ 8.26 := by
  by_cases l : m ≤ 3
  · interval_cases m <;> norm_num [sensitivity]
  have v : 0 < (2 : ℝ) ^ m - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have z : sensitivity m ≤ envelope m := by
    exact le_mul_of_one_le_left (sens_pos _).le ((one_le_div v).mpr (by linarith))
  apply z.trans
  have b : 4 ≤ m := by omega
  clear z v l
  induction m, b using Nat.le_induction with
  | base => norm_num [envelope,sensitivity]
  | succ n h ih => exact (tighter (m:=n) (by omega)).trans ih

theorem propagated (f g : ℝ → ℝ) (m : ℕ) (r δ : ℝ)
    (h : ∀ j : ℕ, j ≤ m → |f (r / 2 ^ j) - g (r / 2 ^ j)| ≤ δ) :
    |extrapolate f m r - extrapolate g m r| ≤ sensitivity m * δ := by
  induction m generalizing r with
  | zero => simpa [extrapolate,sensitivity] using h 0 le_rfl
  | succ m ih =>
    have l := ih (r / 2) (fun j v => by
      rw [div_div,←pow_succ']
      exact h (j + 1) (by omega))
    have u := ih r (fun j v => h j (by omega))
    have p : 0 < (2 : ℝ) ^ (m + 1) - 1 := (by positivity : 0 < (2 : ℝ) ^ m).trans_le (step m)
    rw [extrapolate,extrapolate,←sub_div,abs_div,abs_of_pos p,sensitivity,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right p]
    rw [show ∀ a b c d : ℝ, 2 ^ (m + 1) * a - b - (2 ^ (m + 1) * c - d) =
      2 ^ (m + 1) * (a - c) - (b - d) by intros;ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (m + 1))]
    linarith only [u,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1))]


-- LiftInterval
/-- Exact noiseless value of `extrapolate` evaluated on `Soft.mass`. -/
def estimate (m : ℕ) (r : ℝ) (X : ℕ) := extrapolate (fun t => Soft.mass t X) m r

/-- Simple truncation bias proxy `(X : ℝ) * r ^ (m + 1) / gain m`. -/
def bias (m : ℕ) (r : ℝ) (X : ℕ) := (X : ℝ) * r ^ (m + 1) / gain m

/-- Bounded measurement error `|f t - Soft.mass t X| ≤ δ` at dyadic nodes. -/
def accurate (X m : ℕ) (r δ : ℝ) (f : ℝ → ℝ) :=
  ∀ j : ℕ, j ≤ m → |f (r / 2 ^ j) - Soft.mass (r / 2 ^ j) X| ≤ δ

theorem difference (d X : ℕ) (r : ℝ) :
    ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) r X =
      debt (2 * d + 1) r X / gain (2 * d + 1) := by
  have h := zero_lt_one.trans_le (gain_ge (2 * d + 1))
  rw [estimate,odd,breakdown]
  field_simp
  ring

theorem monotone {r : ℝ} (u : 0 ≤ r) (X : ℕ) :
    Monotone (fun d => estimate (2 * d + 1) r X) := by
  intro a b h
  have p : 2 * a + 1 ≤ 2 * b + 1 := by omega
  have g1 : (0 : ℝ) ≤ gain (2 * b + 1) := zero_le_one.trans (gain_ge (2 * b + 1))
  have q := (div_le_div_of_nonneg_right (debt_mono u X p) g1).trans
    (div_le_div_of_nonneg_left (debt_nonnegative u (2 * a + 1) X)
      (zero_lt_one.trans_le (gain_ge _)) (gain_mono p))
  rw [←difference,←difference] at q
  dsimp only
  linarith only [q]

theorem faithful {d X : ℕ} {r : ℝ} (u : 0 ≤ r) (v : r ≤ 1) :
    0 ≤ ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) r X ∧
      ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) r X ≤ bias (2 * d + 1) r X := by
  rw [difference,bias]
  have p := zero_le_one.trans (gain_ge (2 * d + 1))
  exact ⟨div_nonneg (debt_nonnegative u _ _) p,
    div_le_div_of_nonneg_right (remainder u v _ _) p⟩


-- LiftTargets
theorem half_rate {X : ℕ} (h : 16 ≤ X) : 0 < ratioRate X ∧ ratioRate X ≤ 1 / 2 := by
  have a : exp 1 < log (16 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9,Real.exp_one_lt_d9]
  have l : exp 1 < log (X : ℝ) := a.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h))
  have t : 1 < Drift.scale X :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans l)).mpr l
  have p : 0 < Drift.scale X := by linarith
  exact ⟨one_div_pos.mpr (by positivity), by unfold ratioRate; field_simp;linarith⟩


-- LiftSharp
/-- Triangular number `m * (m + 1) / 2`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + (m + 1)

theorem triangle (m : ℕ) : 2 * tri m = m * (m + 1) := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [tri]
    linarith only [ih]

theorem shift (m j : ℕ) : residual (m + 1) (j + 1) =
    (1 - 1 / 2 ^ j) * residual m j := by
  induction m with
  | zero =>
    simp only [residual,pow_succ,pow_zero]
    ring
  | succ m ih =>
    rw [residual,ih,residual,pow_succ (2 : ℝ) (m + 1),pow_succ (2 : ℝ) j]
    ring

theorem lead (m : ℕ) : residual m (m + 1) * 2 ^ tri m = gain m := by
  induction m with
  | zero => simp [residual,gain,tri]
  | succ m ih =>
    rw [shift,tri,pow_add,gain,←ih]
    field_simp
    ring

theorem step_ratio {m j : ℕ} (l : m < j) : residual m (j + 1) ≤ 2 * residual m j := by
  have g : 0 < j := by omega
  have p : (2 : ℝ) ^ m * 2 ≤ 2 ^ j := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) l
  have a : 1 / 2 ≤ (1 : ℝ) - 2 ^ (m + 1) / 2 ^ (j + 1) := by
    have v : (2 : ℝ) ^ (m + 1) / 2 ^ (j + 1) ≤ 1 / 2 := by
      rw [pow_succ,pow_succ,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [p]
    linarith only [v]
  have t := shift m j
  rw [residual] at t
  have b := mul_le_mul_of_nonneg_right a (unit m (by omega : 0 < j + 1)).1
  have c := mul_le_of_le_one_left (unit m g).1
    (sub_le_self (1 : ℝ) (by positivity : 0 ≤ 1 / (2 : ℝ) ^ j))
  linarith only [t,b,c]

theorem largest {m j : ℕ} (p : 0 < j) {t : ℝ} (u : 0 ≤ t) (b : t ≤ 1 / 2) :
    residual m j * t ^ j ≤ residual m (m + 1) * t ^ (m + 1) := by
  rcases le_or_gt j m with l|l
  · rw [zero_after p l,zero_mul]
    exact mul_nonneg (unit m (Nat.succ_pos _)).1 (pow_nonneg u _)
  clear p
  induction j, l using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    refine le_trans ?_ ih
    rw [pow_succ]
    have z := (unit m (by omega : 0 < n)).1
    have v := mul_le_mul (step_ratio h) b u (by positivity)
    rw [←mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [v]) (pow_nonneg u _)


-- LiftSharpBound
theorem one_price {m j : ℕ} (p : 0 < j) {t : ℝ} (u : 0 ≤ t) (b : t ≤ 1 / 2) :
    2 ^ tri m * (residual m j * t ^ j) ≤ gain m * t ^ (m + 1) := by
  refine (mul_le_mul_of_nonneg_left (largest p u b)
    (by positivity : 0 ≤ (2 : ℝ) ^ tri m)).trans_eq ?_
  rw [←mul_assoc,mul_comm _ (residual _ _),lead]

theorem total_price {t z : ℝ} (a : 0 ≤ t) (b : t ≤ 1 / 2) (u : 0 ≤ z) (m X : ℕ) :
    2 ^ tri m * debt m (t * z) X ≤
      gain m * t ^ (m + 1) * (Soft.mass z X - ((Soft.twins X).card : ℝ)) := by
  simp only [debt,Soft.mass,Tail.total,Soft.twins,←sum_boole,←sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro p _
  split
  next h => simp only [cardFactors_apply_prime h,Nat.sub_self,pow_zero,sub_self,mul_zero,le_refl]
  next h =>
    rw [sub_zero,mul_pow]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (one_price (m := m) (index h) a b)
        (pow_nonneg u (cardFactors (p + 2) - 1))

/-- Exact worst-case high-degree alias factor `r ^ (m + 1) / 2 ^ tri m`. -/
def miss (m : ℕ) (r : ℝ) := r ^ (m + 1) / (2 : ℝ) ^ tri m

theorem charge {t z : ℝ} (a : 0 ≤ t) (b : t ≤ 1 / 2) (u : 0 ≤ z) (d X : ℕ) :
    ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) (t * z) X ≤
      miss (2 * d + 1) t * (Soft.mass z X - ((Soft.twins X).card : ℝ)) := by
  have p := zero_lt_one.trans_le (gain_ge (2 * d + 1))
  rw [difference,miss]
  field_simp
  linarith only [total_price a b u (2 * d + 1) X]

theorem charge_starts {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1 / 2) (d X : ℕ) :
    ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) r X ≤
      miss (2 * d + 1) r * ((primes X).card - ((Soft.twins X).card : ℝ)) := by
  simpa [Soft.mass,Tail.total] using charge u b zero_le_one d X

theorem half (m : ℕ) : miss m (1 / 2) = 1 / (2 : ℝ) ^ tri (m + 1) := by
  rw [miss,div_pow,one_pow,tri,pow_add 2 (tri m) (m + 1),mul_comm ((2 : ℝ) ^ tri m),div_div]

theorem x_limit {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1 / 2) (d X : ℕ) :
    ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) r X ≤
      ((X : ℝ) - (Soft.twins X).card) / 2 ^ tri (2 * d + 2) := by
  have h : (primes X).card ≤ X :=
    (card_le_card (filter_subset _ _)).trans (show (Ioc X (2 * X)).card ≤ X by simp [two_mul])
  have v : (Soft.twins X).card ≤ (primes X).card := card_le_card (filter_subset _ _)
  have w : miss (2 * d + 1) r ≤ miss (2 * d + 1) (1 / 2) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ u b _) (by positivity)
  refine (charge_starts u b d X).trans ((mul_le_mul w
    (sub_le_sub (Nat.cast_le.mpr h) (le_refl ((Soft.twins X).card : ℝ)))
    (sub_nonneg.mpr (Nat.cast_le.mpr v))
    (by unfold miss;positivity)).trans_eq ?_)
  rw [half,one_div,inv_mul_eq_div]


-- LiftCalibrate
/-- Scale threshold `2 ^ tri (m + 1)` governing moment recovery. -/
def capacity (m : ℕ) := (2 : ℕ) ^ tri (m + 1)

theorem safe {X d : ℕ} {r : ℝ} (a : 0 ≤ r) (h : r ≤ 1 / 2)
    (p : X ≤ capacity (2 * d + 1)) :
    0 < estimate (2 * d + 1) r X ↔ 0 < (Soft.twins X).card := by
  have v := x_limit a h d X
  have q : (X : ℝ) ≤ 2 ^ tri (2 * d + 2) := by unfold capacity at p;exact_mod_cast p
  rw [le_div_iff₀ (by positivity)] at v
  have g := (faithful (d:=d) (X:=X) a (by linarith : r ≤ 1)).1
  constructor
  · intro t
    exact (Nat.cast_pos (α:=ℝ)).mp (t.trans_le (sub_nonneg.mp g))
  intro t
  have w : 1 ≤ ((Soft.twins X).card : ℝ) := Nat.one_le_cast.mpr t
  apply pos_of_mul_pos_left _ (by positivity : (0 : ℝ) ≤ 2 ^ tri (2 * d + 2))
  linarith only [w,mul_le_mul_of_nonneg_right w
    (by positivity : (0 : ℝ) ≤ 2 ^ tri (2 * d + 2)),v,q]

theorem enough (X : ℕ) : ∃ d, X ≤ capacity (2 * d + 1) := by
  refine ⟨X,?_⟩
  have t : X ≤ tri (2 * X + 1 + 1) := by rw [tri];omega
  exact (Nat.lt_two_pow_self (n:=X)).le.trans (Nat.pow_le_pow_right (by decide) t)

/-- Minimal order achieving `bias < 1 / 2` at `ratioRate X`. -/
def choose (X : ℕ) := Nat.find (enough X)

theorem least (X : ℕ) : X ≤ capacity (2 * choose X + 1) ∧
    ∀ d < choose X, capacity (2 * d + 1) < X :=
  ⟨Nat.find_spec (enough X),fun _ l => lt_of_not_ge (Nat.find_min (enough X) l)⟩

/-- Positivity of the exact extrapolated estimator at order `2 * choose X + 1`. -/
def testAt (X : ℕ) := 0 < estimate (2 * choose X + 1) (ratioRate X) X

theorem single {X : ℕ} (x : 16 ≤ X) :
    testAt X ↔ 0 < (Soft.twins X).card :=
  safe (half_rate x).1.le (half_rate x).2 (least X).1

theorem unbounded : arbitrarily testAt ↔ Shared.Goal := by
  rw [←goal]
  have e (X : ℕ) (l : 16 ≤ X) : testAt X ↔ succeeds X := by
    rw [single l,succeeds,decision (half_rate l).1.le (by linarith only [(half_rate l).2])]
  constructor
  · intro w N
    obtain ⟨X,t,p⟩ := w (16 + N)
    exact ⟨X,by omega,(e X (by omega)).mp p⟩
  intro w N
  obtain ⟨X,t,p⟩ := w (16 + N)
  exact ⟨X,by omega,(e X (by omega)).mpr p⟩


-- LiftRobust
theorem prime_cap {X : ℕ} (x : 2 ≤ X) : (primes X).card ≤ X / 2 := by
  have h {p : ℕ} (u : p ∈ primes X) : X < p ∧ p ≤ 2 * X ∧ ∃ k, p = 2 * k + 1 := by
    obtain ⟨a,b⟩ := mem_filter.mp u
    obtain ⟨l,r⟩ := mem_Ioc.mp a
    exact ⟨l,r,b.odd_of_ne_two (by omega)⟩
  refine (card_le_card_of_injOn (t := range (X / 2))
    (fun p : ℕ => X - (p + 1) / 2) ?_ ?_).trans (le_of_eq (card_range _))
  · intro p hp
    obtain ⟨l,r,k,v⟩ := h hp
    apply mem_range.mpr
    dsimp
    omega
  intro p hp q hq eq
  obtain ⟨l,r,k,v⟩ := h hp
  obtain ⟨i,j,w,z⟩ := h hq
  dsimp at eq
  omega

theorem rate_256 {X : ℕ} (x : 256 ≤ X) : ratioRate X ≤ 3 / 10 := by
  have u : exp (5 / 3) < log (256 : ℝ) := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    push_cast
    have s : exp (5 / 3) ^ 3 = exp 1 ^ 5 := by
      rw [←Real.exp_natCast_mul,←Real.exp_natCast_mul]; norm_num
    have v : exp (5 / 3) ^ 3 < (8 * log 2) ^ 3 := by
      rw [s]
      exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 5).trans_lt
        ((by norm_num : (2.7182818286 : ℝ) ^ 5 < (8 * 0.6931471803) ^ 3).trans_le
          (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.log_two_gt_d9]) 3))
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) v
  have l := u.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast x : (256 : ℝ) ≤ X))
  have y : 5 / 3 < Drift.scale X := (Real.lt_log_iff_exp_lt ((exp_pos _).trans l)).mpr l
  have p : 0 < Drift.scale X := by linarith
  unfold ratioRate
  field_simp
  linarith

theorem absolute_bias {X d : ℕ} {r : ℝ} (x : 2 ≤ X) (a : 0 ≤ r) (h : r ≤ 1 / 2) :
    ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) r X ≤ miss (2 * d + 1) r * (X / 2 : ℝ) := by
  have v : ((primes X).card : ℝ) ≤ X / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mp (prime_cap x)
  exact (charge_starts a h d X).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (Nat.cast_nonneg _)).trans v) (by unfold miss;positivity))


-- LiftCount
theorem quarter {X d : ℕ} {r : ℝ} (l : 2 ≤ X) (x : X ≤ capacity (2 * d + 1))
    (a : 0 ≤ r) (b : r ≤ 1 / 2) :
    ((Soft.twins X).card : ℝ) - estimate (2 * d + 1) r X ≤ (2 * r) ^ (2 * d + 2) / 2 := by
  have w := absolute_bias (d:=d) l a b
  have p : (X : ℝ) ≤ (2 : ℝ) ^ (tri (2 * d + 1) + (2 * d + 2)) := by
    unfold capacity at x
    rw [tri] at x
    exact_mod_cast x
  rw [pow_add] at p
  refine w.trans ?_
  rw [miss,mul_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p (pow_nonneg a (2 * d + 2))]

theorem full_precision {X : ℕ} (x : 16 ≤ X) :
    let m := 2 * choose X + 1
    ((Soft.twins X).card : ℝ) - estimate m (ratioRate X) X + sensitivity m * (1 / 20) < 1 / 2 := by
  dsimp only
  obtain ⟨a,b⟩ := half_rate x
  have c := least X
  have p : 1 ≤ choose X := by
    by_contra! e
    have j := c.1
    rw [show choose X = 0 by omega] at j
    norm_num [capacity,tri] at j
    omega
  by_cases y : 256 ≤ X
  · have t := quarter (by omega : 2 ≤ X) c.1 a.le b
    have e : (2 * ratioRate X) ^ (2 * choose X + 2) ≤ ((3 : ℝ) / 5) ^ 4 :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith only [rate_256 y] : 2 * ratioRate X ≤ 3 / 5) _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    linarith only [t,e,stable (2 * choose X + 1)]
  have v : choose X = 1 := by
    by_contra e
    have g := c.2 1 (by omega)
    norm_num [capacity,tri] at g
    omega
  rw [v]
  have s := absolute_bias (d:=1) (by omega : 2 ≤ X) a.le b
  have t : (X : ℝ) ≤ 256 := by exact_mod_cast (by omega : X ≤ 256)
  have z := mul_le_mul (pow_le_pow_left₀ a.le b 4) t (Nat.cast_nonneg _) (by positivity)
  norm_num [miss,tri,sensitivity] at s z ⊢
  linarith only [s,z]

theorem recover {X : ℕ} {f : ℝ → ℝ} (x : 16 ≤ X)
    (e : accurate X (2 * choose X + 1) (ratioRate X) (1 / 20) f) :
    |extrapolate f (2 * choose X + 1) (ratioRate X) - ((Soft.twins X).card : ℝ)| < 1 / 2 := by
  have g := full_precision x
  obtain ⟨a,b⟩ := half_rate x
  have h := (faithful (X:=X) (d:=choose X) a.le (by linarith : ratioRate X ≤ 1)).1
  obtain ⟨v,w⟩ := abs_le.mp (propagated f (fun t => Soft.mass t X) _ _ _ e)
  dsimp only at g
  unfold estimate at g h
  rw [abs_lt]
  constructor <;> linarith only [g,v,w,h]

/-- Readings with a positive error equal to the permitted tolerance at every node. -/
def noisyMass (X : ℕ) (t : ℝ) := Soft.mass t X + 1 / 20

theorem noisyMass_accurate (X m : ℕ) (r : ℝ) :
    accurate X m r (1 / 20) (noisyMass X) := by
  intro j _
  rw [noisyMass, add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]

/-- Recovery still works when every reading overshoots by the full error allowance. -/
theorem recover_witness : ∀ X ≥ 16,
    |extrapolate (noisyMass X) (2 * choose X + 1) (ratioRate X) -
      ((Soft.twins X).card : ℝ)| < 1 / 2 :=
  fun X h => recover h (noisyMass_accurate X _ _)

-- LiftEnvelope
theorem signs (m : ℕ) : residual m 0 = (-1 : ℝ) ^ m * gain m := by
  induction m with
  | zero => simp [residual,gain]
  | succ m ih => rw [residual,gain,ih,pow_zero,pow_succ (-1 : ℝ)];ring

theorem even (d X : ℕ) (r : ℝ) :
    estimate (2 * d) r X - ((Soft.twins X).card : ℝ) = debt (2 * d) r X / gain (2 * d) := by
  have p : 0 < gain (2 * d) := zero_lt_one.trans_le (gain_ge _)
  rw [estimate,normalize,pow_mul]
  norm_num
  rw [div_sub' p.ne',div_left_inj₀ p.ne']
  simp only [expansion,Soft.twins,←sum_boole,Finset.mul_sum,←sum_sub_distrib,debt]
  apply sum_congr rfl
  intro y _
  split
  next h => rw [cardFactors_apply_prime h,Nat.sub_self,pow_zero,signs,pow_mul];norm_num
  next => ring

theorem caps {r R : ℝ} {X : ℕ} (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1 / 2)
    {P : ℝ} (p : ((primes X).card : ℝ) ≤ P) (m : ℕ) :
    0 ≤ debt m r X / gain m ∧ debt m r X / gain m ≤
       miss m R * (P - ((Soft.twins X).card : ℝ)) := by
  have g := zero_lt_one.trans_le (gain_ge m)
  have l : (Soft.twins X).card ≤ (primes X).card := card_le_card (filter_subset _ _)
  have v : miss m r ≤ miss m R :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ a b _) (by positivity)
  have t := a.trans b
  refine ⟨div_nonneg (debt_nonnegative a _ _) g.le,le_trans ?_ (mul_le_mul v
    (sub_le_sub p (le_refl ((Soft.twins X).card : ℝ))) (sub_nonneg.mpr (Nat.cast_le.mpr l))
    (by unfold miss;positivity))⟩
  have h := total_price a (b.trans c) zero_le_one m X
  simp only [mul_one,Soft.mass,Tail.total,one_pow,sum_const,nsmul_eq_mul] at h
  unfold miss
  field_simp
  linarith only [h]

theorem section_error {r δ : ℝ} {X m : ℕ} {f : ℝ → ℝ} (e : accurate X m r δ f)
    {i j : ℕ} (v : i + j ≤ m) :
    |extrapolate f j (r / 2 ^ i) - estimate j (r / 2 ^ i) X| ≤ sensitivity j * δ := by
  apply propagated
  intro k l
  rw [div_div,←pow_add]
  exact e (i + k) (by omega)


-- LiftTables
theorem odd_cell {y r u R P : ℝ} {d X : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1 / 2)
    (p : ((primes X).card : ℝ) ≤ P) (e : |y - estimate (2 * d + 1) r X| ≤ u) :
    y - u ≤ ((Soft.twins X).card : ℝ) ∧
    ((Soft.twins X).card : ℝ) ≤ (y + u + miss (2 * d + 1) R * P) / (1 + miss (2 * d + 1) R) := by
  have t := caps a b c p (2 * d + 1)
  rw [←difference] at t
  have g : 0 ≤ R := a.trans b
  have m : 0 ≤ miss (2 * d + 1) R := by unfold miss;positivity
  rw [le_div_iff₀ (by positivity)]
  obtain ⟨l,h⟩ := abs_le.mp e
  constructor <;> linarith only [t.1,t.2,l,h]

theorem even_cell {y r u R P : ℝ} {d X : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1 / 2)
    (p : ((primes X).card : ℝ) ≤ P) (e : |y - estimate (2 * d) r X| ≤ u) :
    (y - u - miss (2 * d) R * P) / (1 - miss (2 * d) R) ≤ ((Soft.twins X).card : ℝ) ∧
    ((Soft.twins X).card : ℝ) ≤ y + u := by
  have t := caps a b c p (2 * d)
  rw [←even] at t
  have g : 0 ≤ R := a.trans b
  have m : miss (2 * d) R < 1 := by
    rw [miss,div_lt_one (by positivity)]
    exact lt_of_lt_of_le (pow_lt_one₀ g (by linarith only [c]) (by omega))
      (one_le_pow₀ (by norm_num))
  rw [div_le_iff₀ (sub_pos.mpr m)]
  obtain ⟨l,h⟩ := abs_le.mp e
  constructor <;> linarith only [t.1,t.2,l,h]


-- LiftVariance
/-- Non-twin prime starts in `(X, 2 * X]`. -/
def misses (X : ℕ) := (primes X).filter (fun p => ¬ (p + 2).Prime)

theorem split_misses (X : ℕ) (r : ℝ) :
    Soft.mass r X - (Soft.twins X).card =
    ∑ p ∈ misses X, r ^ (cardFactors (p + 2) - 1) := by
  simp only [Soft.mass,Tail.total,Soft.twins,misses,←sum_boole,
    ←sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases g : (p + 2).Prime
  · simp [g,cardFactors_apply_prime]
  simp [g]

theorem count_misses (X : ℕ) :
    ((misses X).card : ℝ) = (primes X).card - ((Soft.twins X).card : ℝ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (show (misses X).card + (Soft.twins X).card = (primes X).card by
    rw [add_comm]
    exact card_filter_add_card_filter_not (fun n => (n + 2).Prime))

theorem variance {X : ℕ} {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1 / 2) :
    (Soft.mass r X - (Soft.twins X).card) ^ 2 ≤
      2 * r * ((primes X).card - ((Soft.twins X).card : ℝ)) *
      (Soft.mass (r / 2) X - (Soft.twins X).card) := by
  rw [split_misses,split_misses,←count_misses,mul_comm (2 * r),mul_assoc,Finset.mul_sum]
  refine sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _))
  intro p v
  have l := index (mem_filter.mp v).2
  have u := pow_le_pow_of_le_one (by positivity : 0 ≤ 2 * r) (by linarith : 2 * r ≤ 1) l
  rw [pow_one] at u
  rw [←pow_mul,mul_comm _ 2,pow_mul,show r ^ 2=2 * r * (r / 2) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right u (by positivity)

theorem variance_cell {X : ℕ} {r R a b P : ℝ}
    (w : 0 ≤ r) (h : r ≤ R) (u : R ≤ 1 / 2)
    (l : a ≤ Soft.mass r X) (t : Soft.mass (r / 2) X ≤ b)
    (v : ((primes X).card : ℝ) ≤ P) :
    (max (a - ((Soft.twins X).card : ℝ)) 0) ^ 2 ≤
      2 * R * (P - ((Soft.twins X).card : ℝ)) * (b - ((Soft.twins X).card : ℝ)) := by
  have z {y : ℝ} (p : 0 ≤ y) : 0 ≤ Soft.mass y X - (Soft.twins X).card := by
    rw [split_misses]
    exact sum_nonneg (fun _ _ => by positivity)
  have s := w.trans h
  have c : 0 ≤ ((primes X).card : ℝ) - (Soft.twins X).card := by
    rw [←count_misses]
    positivity
  refine (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_sub l le_rfl) (z w)) 2).trans ?_
  exact (variance w (h.trans u)).trans (mul_le_mul
    (mul_le_mul (by linarith) (sub_le_sub v le_rfl) c (by positivity))
    (sub_le_sub t le_rfl) (z (by positivity)) (mul_nonneg (by positivity)
    (c.trans (sub_le_sub v le_rfl))))


-- LiftChoice
/-- Dyadic sampling node `1 / 2 ^ j`. -/
def node (j : ℕ) := (1 : ℝ) / 2 ^ j

theorem node_pos (j : ℕ) : 0 < node j := by unfold node; positivity

theorem node_lt {j : ℕ} (p : 0 < j) : node j < 1 := by
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) p.ne')

theorem node_mono : Antitone node :=
  fun _ _ l => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) l)

theorem node_next (j : ℕ) : node (j + 1) = node j / 2 := by
  unfold node;rw [pow_succ,div_div]

theorem no_between (j k : ℕ) : 0 ≤ (node j - node k) * (node j - node (k + 1)) := by
  rcases le_or_gt j k with a|a
  · exact mul_nonneg (sub_nonneg.mpr (node_mono a)) (sub_nonneg.mpr (node_mono (by omega)))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (node_mono a.le))
    (sub_nonpos.mpr (node_mono a))

/-- Three-point divided difference cancelling degrees `1` and `2`. -/
def blend (a b x y z : ℝ) := (z - (a + b) * y + a * b * x) / ((1 - a) * (1 - b))

/-- Adaptive three-point estimator formed from odd-order estimates. -/
def adaptive (d k X : ℕ) (r : ℝ) :=
    blend (node k) (node (k + 1)) (estimate (2 * d + 1) r X)
      (estimate (2 * d + 1) (r / 2) X) (estimate (2 * d + 1) (r / 2 / 2) X)

theorem blend_linear (a b w x y z : ℝ) :
    (1 - a) * (1 - b) * w - (z - (a + b) * y + a * b * x) =
      (w - z) - (a + b) * (w - y) + a * b * (w - x) := by ring

theorem ordinary {d X : ℕ} {r : ℝ} :
    adaptive d (2 * d + 2) X r = estimate (2 * (d + 1) + 1) r X := by
  let j := 2 * d + 2
  have p : 0 < (2 : ℝ) ^ j - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (show j ≠ 0 by unfold j; omega))
  have q : 0 < (2 : ℝ) ^ (j + 1) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  rw [adaptive,blend,node,node,show 2 * (d + 1) + 1 = (2 * d + 2) + 1 by omega]
  have e (m : ℕ) (t : ℝ) : estimate (m + 1) t X =
      (2 ^ (m + 1) * estimate m (t / 2) X - estimate m t X) / (2 ^ (m + 1) - 1) := by
    unfold estimate;rw [extrapolate]
  rw [e (2 * d + 2),e (2 * d + 1),e (2 * d + 1)]
  have u := node_lt (show 0 < 2 * d + 2 by omega)
  have v := node_lt (show 0 < 2 * d + 2 + 1 by omega)
  unfold node at u v
  unfold j at p q
  field_simp
  ring

theorem one_node {r : ℝ} (p : 0 ≤ r) (m j k : ℕ) (v : 0 < j) :
    0 ≤ residual m j * (r / 2 / 2) ^ j - (node k + node (k + 1)) * (residual m j * (r / 2) ^ j)
      + node k * node (k + 1) * (residual m j * r ^ j) := by
  have h := mul_nonneg (mul_nonneg (unit m v).1 (pow_nonneg p j)) (no_between j k)
  refine h.trans_eq ?_
  simp only [div_pow]
  unfold node
  ring

theorem valid {r : ℝ} {k : ℕ} (p : 0 ≤ r) (l : 0 < k) (d X : ℕ) :
    adaptive d k X r ≤ ((Soft.twins X).card : ℝ) := by
  have a := sub_pos.mpr (node_lt l)
  have b := sub_pos.mpr (node_lt (show 0 < k + 1 by omega))
  rw [adaptive,blend,div_le_iff₀ (mul_pos a b),mul_comm ((Soft.twins X).card : ℝ),←sub_nonneg,
    blend_linear,difference,difference,difference,←mul_div_assoc,←mul_div_assoc,←sub_div,←add_div]
  refine div_nonneg ?_ (zero_le_one.trans (gain_ge _))
  simp only [debt,Finset.mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_nonneg
  intro y _
  by_cases w : (y + 2).Prime
  · simp [w]
  simp only [ite_eq_right (fun hw => absurd hw w)]
  exact one_node p _ _ _ (index w)

end Lift

end GapTwo

end

end

end Papers.twin_prime_sieve_bounds
