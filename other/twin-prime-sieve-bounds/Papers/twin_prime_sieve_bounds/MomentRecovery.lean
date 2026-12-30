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
public import Papers.twin_prime_sieve_bounds.MomentBounds

/-!
# Moment Recovery and Noisy-Reading Sampling Bounds

Optimal multi-reading recovery from noisy weighted prime-factor sums (`GapTwo.Lift`).
-/

namespace Papers.twin_prime_sieve_bounds

@[expose] public section

noncomputable section
open Finset Filter Real
open ArithmeticFunction
open scoped Topology
open Strip

namespace GapTwo
open Moments
namespace Lift

-- LiftOptimal
/-- Admissible linear weights `(u, v, w)` for three-point moment combinations. -/
def feasible (h : ℕ) (u v w : ℝ) :=
  u + v + w = 1 ∧ ∀ j ≥ h, 0 ≤ u + v * node j + w * (node j) ^ 2

/-- Secant slope bracket condition for three sampled readings. -/
def bracket (k : ℕ) (x y z : ℝ) :=
  node (k + 1) * (y - x) ≤ z - y ∧ z - y ≤ node k * (y - x)

theorem admissible {k : ℕ} (p : 0 < k) (h : ℕ) :
    let a := node k
    let b := node (k + 1)
    let D := (1 - a) * (1 - b)
    feasible h (a * b / D) (-(a + b) / D) (1 / D) := by
  have v := mul_pos (sub_pos.mpr (node_lt p)) (sub_pos.mpr (node_lt (show 0 < k + 1 by omega)))
  dsimp
  constructor
  · rw [←add_div,←add_div,div_eq_iff v.ne']
    ring
  intro j _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div]
  exact div_nonneg ((no_between j k).trans_eq (by ring)) v.le

theorem best {k h : ℕ} (s : 0 < h) (l : h ≤ k) {x y z : ℝ} (p : bracket k x y z)
    {u v w : ℝ} (good : feasible h u v w) :
    u * x + v * y + w * z ≤ blend (node k) (node (k + 1)) x y z := by
  let a := node k
  let b := node (k + 1)
  have ha : 0 < 1 - a := sub_pos.mpr (node_lt (s.trans_le l))
  have hb : 0 < 1 - b := sub_pos.mpr (node_lt (by omega))
  have ab : 0 < a - b := by
    unfold a b
    rw [node_next];linarith only [node_pos k]
  have ga : 0 ≤ u + v * a + w * a ^ 2 := good.2 k l
  have gb : 0 ≤ u + v * b + w * b ^ 2 := good.2 (k + 1) (by omega)
  have e : 0 ≤ z - y - b * (y - x) := sub_nonneg.mpr p.1
  have f : 0 ≤ a * (y - x) - (z - y) := sub_nonneg.mpr p.2
  have r := add_nonneg (mul_nonneg (mul_nonneg ga e) hb.le)
    (mul_nonneg (mul_nonneg gb f) ha.le)
  change _ ≤ blend a b x y z
  rw [blend,le_div_iff₀ (mul_pos ha hb)]
  apply le_of_mul_le_mul_left _ ab
  have g : v = 1 - u - w := by linarith only [good.1]
  rw [g] at r ⊢
  linarith only [r]

theorem maximize {h k : ℕ} (s : 0 < h) (l : h ≤ k)
    {x y z : ℝ} (p : bracket k x y z) {i : ℕ} (v : 0 < i) :
    blend (node i) (node (i + 1)) x y z ≤ blend (node k) (node (k + 1)) x y z := by
  refine le_trans (le_of_eq ?_) (best s l p (admissible v h))
  unfold blend
  ring

theorem locate {h : ℕ} {x y z : ℝ} (w : 0 < z - y) (l : z - y ≤ node h * (y - x)) :
    ∃ k : ℕ, h ≤ k ∧ bracket k x y z := by
  have u : 0 < y - x := pos_of_mul_pos_right (w.trans_le l) (node_pos _).le
  have t : Tendsto (fun k : ℕ => node k * (y - x)) atTop (nhds 0) := by
    have c := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (y - x)
    simpa only [zero_mul,div_pow,one_pow,node] using c
  obtain ⟨j,m⟩ := (t.eventually (gt_mem_nhds w)).exists
  have e : ∃ i, node i * (y - x) < z - y := ⟨j,m⟩
  let i := Nat.find e
  have p : node i * (y - x) < z - y := Nat.find_spec e
  have a : h < i := by
    by_contra! b
    exact p.not_ge (l.trans (mul_le_mul_of_nonneg_right (node_mono b) u.le))
  refine ⟨i - 1,by omega,?_⟩
  rw [bracket,show i - 1 + 1=i by omega]
  exact ⟨p.le,le_of_not_gt (Nat.find_min e (by unfold i at *;omega : i - 1 < i))⟩


-- LiftSpread
/-- Shifted prime-factor count `cardFactors (p + 2) - 1`. -/
def degree (p : ℕ) := cardFactors (p + 2) - 1

/-- Degree-`p` contribution to the `m`-step extrapolated difference. -/
def change (m : ℕ) (r : ℝ) (p : ℕ) :=
  if (p + 2).Prime then (0 : ℝ)
  else residual m (degree p) * r ^ (degree p) * (1 - node (degree p))

theorem change_pos {m p : ℕ} {r : ℝ} (w : 0 ≤ r) :
    0 ≤ change m r p := by
  rw [change]
  split
  · exact le_rfl
  next h =>
    exact mul_nonneg (mul_nonneg (unit m (index h)).1 (pow_nonneg w _))
      (sub_nonneg.mpr (node_lt (index h)).le)

theorem change_shrinks (m : ℕ) (r : ℝ) (p : ℕ) :
    change m (r / 2) p = change m r p * node (degree p) := by
  rw [change,change]
  split
  · ring
  rw [div_pow]
  unfold node
  ring

theorem first_bound {m p : ℕ} {r : ℝ} (w : 0 ≤ r) :
    change m (r / 2) p ≤ node (m + 1) * change m r p := by
  rw [change_shrinks,mul_comm (node _)]
  by_cases v : m + 1 ≤ degree p
  · exact mul_le_mul_of_nonneg_left (node_mono v) (change_pos w)
  have z : change m r p = 0 := by
    rw [change]
    split
    · rfl
    next h =>
      rw [zero_after (show 0 < degree p from index h) (by omega)]
      ring
  rw [z,zero_mul,zero_mul]

theorem step_sum (d X : ℕ) (r : ℝ) :
    estimate (2 * d + 1) (r / 2) X - estimate (2 * d + 1) r X =
      (∑ p ∈ primes X, change (2 * d + 1) r p) / gain (2 * d + 1) := by
  have h : debt (2 * d + 1) r X - debt (2 * d + 1) (r / 2) X =
      ∑ p ∈ primes X, change (2 * d + 1) r p := by
    rw [debt,debt,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [change,degree]
    split
    · ring
    rw [div_pow,node]
    ring
  rw [←h,sub_div,←difference,←difference]
  ring

theorem consecutive {r : ℝ} (w : 0 ≤ r) (d X : ℕ) :
    estimate (2 * d + 1) r X ≤ estimate (2 * d + 1) (r / 2) X ∧
    estimate (2 * d + 1) (r / 2 / 2) X - estimate (2 * d + 1) (r / 2) X ≤
      node (2 * d + 2) * (estimate (2 * d + 1) (r / 2) X - estimate (2 * d + 1) r X) := by
  have u := zero_lt_one.trans_le (gain_ge (2 * d + 1))
  rw [←sub_nonneg,step_sum,step_sum,←mul_div_assoc,Finset.mul_sum]
  exact ⟨div_nonneg (sum_nonneg (fun _ _ => change_pos w)) u.le,
    div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => first_bound w)) u.le⟩

theorem exists_choice {r : ℝ} (w : 0 ≤ r) (d X : ℕ) :
    ∃ k, 2 * d + 2 ≤ k ∧ bracket k (estimate (2 * d + 1) r X)
      (estimate (2 * d + 1) (r / 2) X) (estimate (2 * d + 1) (r / 2 / 2) X) := by
  have q := consecutive w d X
  rcases lt_or_ge 0 (estimate (2 * d + 1) (r / 2 / 2) X - estimate (2 * d + 1) (r / 2) X) with v|v
  · exact locate v q.2
  have a := zero_lt_one.trans_le (gain_ge (2 * d + 1))
  have e := (consecutive (by positivity : 0 ≤ r / 2) d X).1
  have t := le_antisymm v (sub_nonneg.mpr e)
  have y := t
  rw [step_sum,div_eq_zero_iff] at y
  have z := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => change_pos (by positivity : 0 ≤ r / 2))).mp (y.resolve_right a.ne')
  have zero : ∑ p ∈ primes X, change (2 * d + 1) r p = 0 := by
    apply sum_eq_zero
    intro p hp
    have m := z p hp
    rw [change_shrinks] at m
    exact (mul_eq_zero.mp m).resolve_right (node_pos _).ne'
  refine ⟨2 * d + 2,le_rfl,?_⟩
  rw [bracket,t,step_sum,zero]
  simp

theorem dominates_fixed {r : ℝ} (p : 0 ≤ r) (d X : ℕ) :
    ∃ k, 2 * d + 2 ≤ k ∧ estimate (2 * (d + 1) + 1) r X ≤ adaptive d k X r ∧
       adaptive d k X r ≤ ((Soft.twins X).card : ℝ) := by
  obtain ⟨k,l,g⟩ := exists_choice p d X
  rw [←ordinary]
  exact ⟨k,l,maximize (by omega) l g (by omega),valid p (by omega) d X⟩


-- LiftNoisy
theorem corner {x y z x₀ y₀ z₀ : ℝ} {k : ℕ} (p : 0 < k)
    (l : x ≤ x₀) (m : y₀ ≤ y) (h : z ≤ z₀) :
    blend (node k) (node (k + 1)) x y z ≤ blend (node k) (node (k + 1)) x₀ y₀ z₀ := by
  have w := node_pos k
  have v := node_pos (k + 1)
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (sub_nonneg.mpr (node_lt p).le)
    (sub_nonneg.mpr (node_lt (show 0 < k + 1 by omega)).le))
  exact add_le_add (sub_le_sub h (mul_le_mul_of_nonneg_left m (by positivity)))
    (mul_le_mul_of_nonneg_left l (by positivity))

theorem lower_observed {x y z u r : ℝ} {k d X : ℕ} (p : 0 < k) (a : 0 ≤ r)
    (l : |x - estimate (2 * d + 1) r X| ≤ u)
    (m : |y - estimate (2 * d + 1) (r / 2) X| ≤ u)
    (h : |z - estimate (2 * d + 1) (r / 2 / 2) X| ≤ u) :
    blend (node k) (node (k + 1)) (x - u) (y + u) (z - u) ≤ ((Soft.twins X).card : ℝ) := by
  exact (corner p (by linarith only [(abs_le.mp l).2] : x - u ≤ estimate (2 * d + 1) r X)
    (by linarith only [(abs_le.mp m).1] : estimate (2 * d + 1) (r / 2) X ≤ y + u)
    (by linarith only [(abs_le.mp h).2] : z - u ≤ estimate (2 * d + 1) (r / 2 / 2) X)).trans
      (valid a p d X)

theorem direct {x y z : ℝ} {k : ℕ} (l : 0 < k) (p : x ≤ y) (q : z ≤ y) :
    blend (node k) (node (k + 1)) x y z ≤ z := by
  have a := sub_pos.mpr (node_lt l)
  have b := sub_pos.mpr (node_lt (show 0 < k + 1 by omega))
  have v := node_pos k
  have u := node_pos (k + 1)
  have d := mul_nonneg (sub_nonneg.mpr q) (add_nonneg v.le (mul_nonneg u.le a.le))
  have g := mul_nonneg (sub_nonneg.mpr p) (mul_nonneg u.le v.le)
  rw [blend,div_le_iff₀ (mul_pos a b)]
  linarith only [d,g]

theorem example_gain :
    let f := fun t : ℝ => 1 + 32768 * t ^ 4
    let x := 2 * f (1 / 4) - f (1 / 2)
    let y := 2 * f (1 / 8) - f (1 / 4)
    let z := 2 * f (1 / 16) - f (1 / 8)
    x = -1791 ∧ y = -111 ∧ z = -6 ∧ bracket 4 x y z ∧
    blend (node 2) (node 3) x y z = -31 ∧ blend (node 4) (node 5) x y z = 1 := by
  norm_num [blend,bracket,node]


-- LiftHistogram
/-- Finite support of active degrees plus degree `0`. -/
def bins (X : ℕ) := insert 0 ((primes X).image degree)

/-- Histogram count of prime starts with shifted degree `j`. -/
def countAt (X j : ℕ) := ((primes X).filter (fun p => degree p = j)).card

/-- Generating polynomial `∑ (N j : ℝ) * t ^ j` of histogram `N`. -/
def reading (s : Finset ℕ) (N : ℕ → ℕ) (t : ℝ) :=
    ∑ j ∈ s, (N j : ℝ) * t ^ j

theorem bin_zero (X : ℕ) : countAt X 0 = (Soft.twins X).card := by
  unfold countAt Soft.twins
  congr 1
  ext p
  have v := cardFactors_pos_iff_one_lt.mpr (show 1 < p + 2 by omega)
  rw [mem_filter,mem_filter,degree,←cardFactors_eq_one_iff_prime]
  exact and_congr_right (fun _ => by omega)

theorem bin_reading (X : ℕ) (r : ℝ) :
    reading (bins X) (countAt X) r = Soft.mass r X := by
  have e : ∀ p ∈ primes X, degree p ∈ bins X :=
    fun _ hp => mem_insert_of_mem (mem_image_of_mem degree hp)
  have h := sum_fiberwise_of_maps_to' (g:=degree) e (fun j => r ^ j)
  simp only [sum_const,nsmul_eq_mul] at h
  exact h

theorem bin_count (X : ℕ) : ∑ j ∈ bins X, countAt X j = (primes X).card := by
  have p := bin_reading X 1
  simp only [reading, Soft.mass, Tail.total, one_pow, mul_one,
    sum_const, nsmul_eq_mul] at p
  exact_mod_cast p


-- LiftPatch
theorem reading_one (s : Finset ℕ) (N : ℕ → ℕ) : reading s N 1 = ((∑ j ∈ s, N j : ℕ) : ℝ) := by
  simp [reading]


-- LiftPopulation
theorem population {k X : ℕ} (a : 2 ^ k ≤ X) :
    k * (primes X).card ≤ 2 * X := by
  have v : (∏ p ∈ primes X, p) ∣ Nat.centralBinom X := by
    apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨b,c⟩ := mem_filter.mp hp
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    exact c.dvd_choose_add (mem_Ioc.mp b).1 (mem_Ioc.mp b).1 (by
      have := (mem_Ioc.mp b).2; omega)
  have l : (2 ^ k) ^ (primes X).card ≤ ∏ p ∈ primes X, p := by
    rw [←prod_const]
    exact Finset.prod_le_prod (fun _ hp => a.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  have u := (l.trans (Nat.le_of_dvd (Nat.centralBinom_pos _) v)).trans
    (Nat.centralBinom_le_four_pow _)
  rw [←pow_mul,show (4 : ℕ)=2 ^ 2 by decide,←pow_mul] at u
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp u

theorem rates {X k l : ℕ} {a b : ℝ} (lo : 2 ^ k ≤ X) (hi : X ≤ 2 ^ l)
    (p : 0 < a) (_q : 0 < b)
    (s : exp a ≤ k * 0.6931471803) (t : l * 0.6931471808 ≤ exp b) :
    1 / (2 * b) ≤ ratioRate X ∧ ratioRate X ≤ 1 / (2 * a) := by
  have g : exp a ≤ log (X : ℝ) := by
    apply le_trans _ (Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k) (by exact_mod_cast lo))
    rw [Real.log_pow]
    exact s.trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity))
  have j : 0 < (X : ℝ) := by
    have : 0 < X := lt_of_lt_of_le (by positivity) lo
    positivity
  have h : log (X : ℝ) ≤ exp b := by
    apply le_trans (Real.log_le_log j (y:=(2 : ℝ) ^ l) (by exact_mod_cast hi))
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity)).trans t
  have i := (exp_pos _).trans_le g
  have c : a ≤ Drift.scale X := (Real.le_log_iff_exp_le i).mpr g
  have d : Drift.scale X ≤ b := (Real.log_le_iff_le_exp i).mpr h
  have z := p.trans_le c
  exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
    one_div_le_one_div_of_le (by positivity) (by linarith)⟩

theorem trillion_rate : 1 / 8 ≤ ratioRate (10 ^ 12) ∧ ratioRate (10 ^ 12) ≤ 1 / 6 := by
  have s : exp 3 ≤ (39 : ℕ) * (0.6931471803 : ℝ) := by
    have u := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 3
    rw [←Real.exp_natCast_mul] at u
    norm_num at u ⊢
    linarith only [u]
  have t : (40 : ℕ) * (0.6931471808 : ℝ) ≤ exp 4 := by
    have u := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [←Real.exp_natCast_mul] at u
    norm_num at u ⊢
    linarith only [u]
  have u := rates (by norm_num : (2 : ℕ) ^ 39 ≤ 10 ^ 12) (by norm_num : (10 : ℕ) ^ 12 ≤ 2 ^ 40)
    (by norm_num) (by norm_num) s t
  norm_num at u ⊢
  exact u


-- LiftCentre
theorem histogram_formula (s : Finset ℕ) (N : ℕ → ℕ) (m : ℕ) (r : ℝ) :
    (-1 : ℝ) ^ m * extrapolate (reading s N) m r * gain m =
    ∑ j ∈ s, (N j : ℝ) * (residual m j * r ^ j) := by
  induction m generalizing r with
  | zero => simp [extrapolate,reading,gain,residual]
  | succ m ih =>
    have p : 0 < (2 : ℝ) ^ (m + 1) - 1 := (by positivity : 0 < (2 : ℝ) ^ m).trans_le (step m)
    have h : (-1 : ℝ) ^ (m + 1) * extrapolate (reading s N) (m + 1) r * gain (m + 1) =
        (-1 : ℝ) ^ m * extrapolate (reading s N) m r * gain m -
        2 ^ (m + 1) * ((-1 : ℝ) ^ m * extrapolate (reading s N) m (r / 2) * gain m) := by
      rw [extrapolate,gain,pow_succ (-1 : ℝ)]
      field_simp
      ring
    rw [h,ih,ih,Finset.mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [residual,div_pow]
    ring

theorem histogram_bias {s : Finset ℕ} {N : ℕ → ℕ} {P r R : ℝ}
    (m : ℕ) (f : 0 ∈ s) (p : ((∑ j ∈ s, N j : ℕ) : ℝ) ≤ P)
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1 / 2) :
    let e := (-1 : ℝ) ^ m * (extrapolate (reading s N) m r - (N 0 : ℝ))
    0 ≤ e ∧ e ≤ miss m R * P := by
  have v := zero_lt_one.trans_le (gain_ge m)
  have h : (-1 : ℝ) ^ m * (extrapolate (reading s N) m r - (N 0 : ℝ)) * gain m =
      ∑ j ∈ s.erase 0, (N j : ℝ) * (residual m j * r ^ j) := by
    rw [mul_sub,sub_mul,histogram_formula,←add_sum_erase _ _ f,signs,pow_zero]
    ring
  have d := a.trans b
  have k : residual m (m + 1) * R ^ (m + 1) = miss m R * gain m := by
    rw [miss,←lead];field_simp
  dsimp only
  constructor
  · apply nonneg_of_mul_nonneg_left _ v
    rw [h]
    exact sum_nonneg (fun j w => mul_nonneg (by positivity)
      (mul_nonneg (unit m (Nat.pos_of_ne_zero (mem_erase.mp w).1)).1 (pow_nonneg a _)))
  apply le_of_mul_le_mul_right _ v
  rw [h]
  have l : ∑ j ∈ s.erase 0, (N j : ℝ) ≤ P := by
    rw [Nat.cast_sum] at p
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans p
  have u := mul_le_mul_of_nonneg_right l
    (mul_nonneg (unit m (Nat.succ_pos m)).1 (pow_nonneg d (m + 1)))
  rw [Finset.sum_mul] at u
  apply le_trans _ (le_trans u (by rw [k];exact le_of_eq (by ring)))
  apply sum_le_sum
  intro j w
  have o := Nat.pos_of_ne_zero (mem_erase.mp w).1
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b _)
    (unit m o).1).trans (largest o d c)) (Nat.cast_nonneg _)

/-- Midpoint bias-corrected estimator from a noisy extrapolated reading. -/
def centre (m : ℕ) (R P y : ℝ) := y - (-1 : ℝ) ^ m * miss m R * P / 2

theorem offset {s : Finset ℕ} {N : ℕ → ℕ} {P r R δ : ℝ} {m : ℕ} {g : ℝ → ℝ}
    (f : 0 ∈ s) (p : ((∑ j ∈ s, N j : ℕ) : ℝ) ≤ P)
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1 / 2)
    (obs : ∀ i : ℕ, i ≤ m → |g (r / 2 ^ i) - reading s N (r / 2 ^ i)| ≤ δ) :
    |centre m R P (extrapolate g m r) - (N 0 : ℝ)| ≤
      sensitivity m * δ + miss m R * P / 2 := by
  obtain ⟨l,u⟩ := histogram_bias m f p a b c
  obtain ⟨v,w⟩ := abs_le.mp (propagated _ _ _ _ _ obs)
  have y : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
    rcases Nat.even_or_odd m with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  rw [centre,abs_le]
  rcases y with h|h <;> rw [h] at l u ⊢ <;> constructor <;> linarith only [l,u,v,w]


-- LiftSeven
theorem population_limit {X k : ℕ} (a : 2 ^ k ≤ X) (b : 0 < k) :
    (primes X).card ≤ 2 * X / k := by
  rw [Nat.le_div_iff_mul_le b,mul_comm]
  exact population a

theorem trillion_population : (primes (10 ^ 12)).card ≤ 51282051282 :=
  (population_limit (by norm_num : (2 : ℕ) ^ 39 ≤ 10 ^ 12) (by norm_num)).trans (by norm_num)

theorem seven_budget :
    sensitivity 6 * (1 / 20) + miss 6 (1 / 6) * 51282051282 / 2 < 0.444 := by
  norm_num [sensitivity,miss,tri]

theorem seven {s : Finset ℕ} {N : ℕ → ℕ} {r : ℝ} {g : ℝ → ℝ}
    (f : 0 ∈ s) (p : (∑ j ∈ s, N j) ≤ 51282051282)
    (a : 0 ≤ r) (b : r ≤ 1 / 6)
    (obs : ∀ i : ℕ, i < 7 → |g (r / 2 ^ i) - reading s N (r / 2 ^ i)| ≤ 1 / 20) :
    |centre 6 (1 / 6) 51282051282 (extrapolate g 6 r) - (N 0 : ℝ)| < 0.444 := by
  exact lt_of_le_of_lt (offset (N:=N) f (by exact_mod_cast p) a b (by norm_num)
    (fun i h => obs i (by omega))) seven_budget

theorem seven_actual {g : ℝ → ℝ} (e : accurate (10 ^ 12) 6 (ratioRate (10 ^ 12)) (1 / 20) g) :
    |centre 6 (1 / 6) 51282051282 (extrapolate g 6 (ratioRate (10 ^ 12))) -
      ((Soft.twins (10 ^ 12)).card : ℝ)| < 0.444 := by
  rw [←bin_zero]
  apply seven (s := bins (10 ^ 12)) (mem_insert_self _ _)
    (by rw [bin_count]; exact trillion_population)
    (le_trans (by norm_num) trillion_rate.1) trillion_rate.2
  intro i h
  rw [bin_reading]
  exact e i (by omega)


-- LiftCollision
/-- Degree-`n` polynomial evaluation `∑ f j * z ^ j`. -/
def poly (n : ℕ) (f : ℕ → ℝ) (z : ℝ) := ∑ j ∈ range (n + 1), f j * z ^ j

/-- One linear factor `(1 + u * z)` update step on polynomial coefficients. -/
def widen (n : ℕ) (u : ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  (if j ≤ n then f j else 0) + if j = 0 then 0 else u * f (j - 1)

/-- Expanding coefficients of `∏ (1 + 2 ^ i * u * z)`. -/
def coefs (u : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | n + 1 => widen n (2 ^ n * u) (coefs u n)

theorem multiply (n : ℕ) (u : ℝ) (f : ℕ → ℝ) (z : ℝ) :
    poly (n + 1) (widen n u f) z = (1 + u * z) * poly n f z := by
  simp only [poly,widen,add_mul,sum_add_distrib]
  rw [sum_range_succ,sum_range_succ' (fun j => (if j=0 then (0 : ℝ) else u * f (j - 1)) * z ^ j)]
  have h : (∑ j ∈ range (n + 1), (if j ≤ n then f j else 0) * z ^ j) = poly n f z := by
    exact sum_congr rfl fun j m => by
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_of_lt_succ (mem_range.mp m)))]
  have l : (∑ j ∈ range (n + 1), (if j + 1=0 then (0 : ℝ) else u * f (j + 1 - 1)) * z ^ (j + 1)) =
      u * z * poly n f z := by
    rw [poly,Finset.mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero _)), Nat.add_sub_cancel, pow_succ]
    ring
  rw [h, l, ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_succ_le_self n)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  unfold poly
  ring

theorem coef_zero (n : ℕ) (u : ℝ) : coefs u n 0 = 1 := by
  induction n <;> simp_all [coefs,widen]

theorem coef_pos {u : ℝ} (a : 0 ≤ u) (n j : ℕ) : 0 ≤ coefs u n j := by
  induction n generalizing j with
  | zero => simp [coefs]
  | succ n ih =>
    rw [coefs,widen]
    exact add_nonneg (ite_nonneg (ih _) le_rfl) (ite_nonneg le_rfl
      (mul_nonneg (by positivity) (ih _)))

theorem coef_expansion (u z : ℝ) (n : ℕ) :
    poly n (coefs u n) z = ∏ i ∈ range n, (1 + 2 ^ i * u * z) := by
  induction n with
  | zero => simp [poly,coefs]
  | succ n ih => rw [coefs,multiply,ih,prod_range_succ,mul_comm]

theorem vanishes {r : ℝ} (a : 0 < r) {n i : ℕ} (v : i < n) :
    poly n (coefs (1 / r) n) (-(r / 2 ^ i)) = 0 := by
  rw [coef_expansion]
  apply prod_eq_zero (mem_range.mpr v)
  field_simp
  ring

theorem total_coef {u U : ℝ} (p : 0 ≤ u) (q : u ≤ U) (n : ℕ) :
    ∑ j ∈ range (n + 1), coefs u n j ≤ ∏ i ∈ range n, (1 + 2 ^ i * U) := by
  have y := coef_expansion u 1 n
  simp only [poly,one_pow,mul_one] at y
  rw [y]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ _ => by gcongr)


-- LiftQuantize
/-- Nearest integer rounding `⌊a j + 1 / 2⌋₊`. -/
def nearest (a : ℕ → ℝ) (j : ℕ) := ⌊a j + 1 / 2⌋₊

theorem nearest_error {a : ℕ → ℝ} (p : ∀ j, 0 ≤ a j) (j : ℕ) :
    |(nearest a j : ℝ) - a j| ≤ 1 / 2 := by
  unfold nearest
  rw [abs_le]
  constructor
  · linarith only [Nat.lt_floor_add_one (a j + 1 / 2)]
  · linarith only [Nat.floor_le (show 0 ≤ a j + 1 / 2 by linarith only [p j])]

theorem nearest_one {a : ℕ → ℝ} (p : a 0 = 1) : nearest a 0 = 1 := by
  rw [nearest,p]
  exact (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)

theorem nearest_population {n : ℕ} {a : ℕ → ℝ} (p : ∀ j, 0 ≤ a j) (y : a 0 = 1) :
    (∑ j ∈ range (n + 1), (nearest a j : ℝ)) ≤ (∑ j ∈ range (n + 1), a j) + (n : ℝ) / 2 := by
  rw [sum_range_succ',sum_range_succ',nearest_one y,y]
  have b := sum_le_sum (s:=range n) (fun j _ =>
    show (nearest a (j + 1) : ℝ) ≤ a (j + 1) + 1 / 2 by
      linarith only [(abs_le.mp (nearest_error p (j + 1))).2])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at b
  push_cast
  linarith

theorem nearest_reading {n : ℕ} {a : ℕ → ℝ} {t : ℝ} (p : ∀ j, 0 ≤ a j) (y : a 0 = 1)
    (u : 0 ≤ t) (v : t ≤ 1) (root : poly n a (-t) = 0) :
    |(1 - t) * poly n (fun j => (nearest a j : ℝ)) (-t)| ≤ t / 2 := by
  have e : poly n (fun j => (nearest a j : ℝ)) (-t) =
      ∑ j ∈ range n, ((nearest a (j + 1) : ℝ) - a (j + 1)) * (-t) ^ (j + 1) := by
    conv_lhs => rw [←sub_zero (poly _ _ _),←root]
    rw [poly,poly,←sum_sub_distrib,sum_range_succ',y,nearest_one y]
    simp only [sub_mul,Nat.cast_one,sub_self,add_zero]
  have d : |poly n (fun j => (nearest a j : ℝ)) (-t)| ≤
      ∑ j ∈ range n, 1 / 2 * t ^ (j + 1) := by
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg u]
    exact mul_le_mul_of_nonneg_right (nearest_error p _) (pow_nonneg u _)
  have f : (1 - t) * (∑ j ∈ range n, 1 / 2 * t ^ (j + 1)) = (t - t ^ (n + 1)) / 2 := by
    clear d e root
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ t (n + 1)]
      ring
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr v)]
  refine (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr v)).trans ?_
  rw [f]
  linarith only [pow_nonneg u (n + 1)]


-- LiftSplit
/-- Alternating-sign integer perturbation profile built from `a`. -/
def adjacent (n : ℕ) (a : ℕ → ℕ) (j : ℕ) :=
  (if j ≤ n then a j else 0) + if j = 0 then 0 else a (j - 1)

/-- Even-index histogram counts from `adjacent`. -/
def plusBins (n : ℕ) (a : ℕ → ℕ) (j : ℕ) := if Even j then adjacent n a j else 0

/-- Odd-index histogram counts from `adjacent`. -/
def minusBins (n : ℕ) (a : ℕ → ℕ) (j : ℕ) := if Even j then 0 else adjacent n a j

theorem adjacent_real (n : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    (adjacent n a j : ℝ) = widen n 1 (fun i => (a i : ℝ)) j := by
  simp [adjacent,widen]

theorem split_constant (n : ℕ) {a : ℕ → ℕ} (h : a 0 = 1) :
    plusBins n a 0 = 1 ∧ minusBins n a 0 = 0 := by
  simp [plusBins,minusBins,adjacent,h]

theorem split_readings (n : ℕ) (a : ℕ → ℕ) (t : ℝ) :
    reading (range (n + 2)) (plusBins n a) t - reading (range (n + 2)) (minusBins n a) t =
    (1 - t) * poly n (fun j => (a j : ℝ)) (-t) := by
  have d := multiply n 1 (fun i => (a i : ℝ)) (-t)
  rw [one_mul,←sub_eq_add_neg] at d
  rw [←d,reading,reading,←sum_sub_distrib,poly]
  apply sum_congr rfl
  intro j _
  rw [←adjacent_real,plusBins,minusBins]
  rcases Nat.even_or_odd j with h|h
  · simp [h,h.neg_pow]
  · simp [Nat.not_even_iff_odd.mpr h,h.neg_pow]

theorem split_counts (n : ℕ) (a : ℕ → ℕ) :
    (∑ j ∈ range (n + 2), plusBins n a j) = ∑ j ∈ range (n + 1), a j ∧
    (∑ j ∈ range (n + 2), minusBins n a j) = ∑ j ∈ range (n + 1), a j := by
  have d := split_readings n a 1
  have h : reading (range (n + 2)) (plusBins n a) 1 + reading (range (n + 2)) (minusBins n a) 1 =
      2 * reading (range (n + 1)) a 1 := by
    have b := multiply n 1 (fun i => (a i : ℝ)) 1
    rw [one_mul,one_add_one_eq_two] at b
    change _ = 2 * poly n (fun i => (a i : ℝ)) 1
    rw [←b,reading,reading,←sum_add_distrib,poly]
    refine sum_congr rfl fun j _ => ?_
    rw [←adjacent_real,plusBins,minusBins]
    split <;> simp
  rw [sub_self,zero_mul] at d
  have u := sub_eq_zero.mp d
  have c : reading (range (n + 2)) (minusBins n a) 1 = reading (range (n + 1)) a 1 :=
    by linarith only [u,h]
  rw [reading_one,reading_one] at c u
  exact ⟨by exact_mod_cast u.trans c,by exact_mod_cast c⟩


-- LiftHide
/-- Measurement compatibility of histogram `N` with `f = reading s N`. -/
def agrees (s : Finset ℕ) (N : ℕ → ℕ) (n : ℕ) (r δ : ℝ) (g : ℝ → ℝ) :=
  ∀ i : ℕ, i < n → |g (r / 2 ^ i) - reading s N (r / 2 ^ i)| ≤ δ

/-- Existence of distinct histograms `N, M` with twin vs twinless constant bin. -/
def hides (n : ℕ) (P r δ : ℝ) : Prop :=
  ∃ (s : Finset ℕ) (A B : ℕ → ℕ) (g : ℝ → ℝ),
    0 ∈ s ∧ A 0 = 1 ∧ B 0 = 0 ∧
    (∑ j ∈ s, A j) = (∑ j ∈ s, B j) ∧ ((∑ j ∈ s, A j : ℕ) : ℝ) ≤ P ∧
    agrees s A n r δ g ∧ agrees s B n r δ g

/-- Exact population threshold bounding explicit Vandermonde collision construction. -/
def hideCost (n : ℕ) (U : ℝ) := (∏ i ∈ range n, (1 + 2 ^ i * U)) + (n : ℝ) / 2

theorem hides_pair {n : ℕ} {r U δ P : ℝ} (a : 0 < r) (b : r ≤ 1)
    (l : 1 / r ≤ U) (d : r / 4 ≤ δ) (p : hideCost n U ≤ P) :
    hides n P r δ := by
  let f := coefs (1 / r) n
  let c := nearest f
  let s := range (n + 2)
  let A := plusBins n c
  let B := minusBins n c
  let g t := (reading s A t + reading s B t) / 2
  have e : f 0 = 1 := coef_zero _ _
  have z : ∀ j, 0 ≤ f j := coef_pos (by positivity) _
  have y : c 0 = 1 := nearest_one e
  obtain ⟨C,D⟩ := split_counts n c
  obtain ⟨F,G⟩ := split_constant n y
  have Q : ∀ i < n, |reading s A (r / 2 ^ i) - reading s B (r / 2 ^ i)| ≤ 2*δ := by
    intro i h
    have v : r / 2 ^ i ≤ r := div_le_self a.le (one_le_pow₀ (by norm_num))
    have o := nearest_reading z e (by positivity) (v.trans b) (vanishes a h)
    rw [show reading s A _ - reading s B _ = _ from split_readings n c (r / 2 ^ i)]
    exact o.trans (by linarith only [d,v])
  refine ⟨s,A,B,g,mem_range.mpr (by omega),F,G,C.trans D.symm,?_,?_,?_⟩
  · rw [C,Nat.cast_sum]
    exact (nearest_population z e).trans
      ((add_le_add (total_coef (by positivity) l n) le_rfl).trans p)
  · intro i h
    unfold g
    rw [abs_le]
    obtain ⟨u,v⟩ := abs_le.mp (Q i h)
    constructor <;> linarith only [u,v]
  intro i h
  unfold g
  rw [abs_le]
  obtain ⟨u,v⟩ := abs_le.mp (Q i h)
  constructor <;> linarith only [u,v]

theorem six_budget : hideCost 6 8 = 10880317308 := by
  norm_num [hideCost,prod_range_succ]

theorem six :
    hides 6 51282051282 (ratioRate (10 ^ 12)) (1 / 20) := by
  obtain ⟨u,v⟩ := trillion_rate
  have p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) u
  apply hides_pair p (v.trans (by norm_num)) (U:=8)
  · rw [div_le_iff₀ p]
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp u
  · exact (div_le_div_of_nonneg_right v (by norm_num : (0 : ℝ) ≤ 4)).trans (by norm_num)
  rw [six_budget]
  norm_num


-- LiftPrice
/-- Geometric node product `∏ (2 ^ i / r)`. -/
def volume (n : ℕ) (r : ℝ) := ∏ i ∈ range n, ((2 : ℝ) ^ i / r)

theorem vol_pos {r : ℝ} (p : 0 < r) (n : ℕ) : 0 < volume n r :=
  prod_pos (fun _ _ => by positivity)

theorem vol_price {r : ℝ} (p : 0 < r) (n : ℕ) :
    miss n r * volume n r = r / 2 ^ n := by
    induction n with
    | zero => simp [volume,miss,tri]
    | succ n ih =>
      have j : miss (n + 1) r = miss n r * (r / 2 ^ (n + 1)) := by
        rw [miss,miss,tri,pow_add (2 : ℝ),pow_succ r (n + 1),div_mul_div_comm]
      have o : volume (n + 1) r = volume n r * (2 ^ n / r) := prod_range_succ _ _
      rw [j,o,mul_mul_mul_comm,ih]
      field_simp

theorem vol_big {r : ℝ} (p : 0 < r) (h : r ≤ 1 / 5) (n : ℕ) :
    (n : ℝ) + 1 ≤ volume n r := by
  induction n with
  | zero => simp [volume]
  | succ n ih =>
    have u : (2 : ℝ) ≤ (2 : ℝ) ^ n / r := by
      rw [le_div_iff₀ p]
      linarith only [h,one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n:=n)]
    rw [volume,prod_range_succ]
    refine le_trans ?_ (mul_le_mul ih u (by norm_num) (vol_pos p _).le)
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) n]

theorem overhead {r : ℝ} (a : 0 < r) (b : r ≤ 1 / 5) (n : ℕ) :
    (∏ i ∈ range n, (1 + r / 2 ^ i)) * (1 + 1 / 2 ^ n) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg (fun _ _ => by positivity))) ih
    rw [pow_succ]
    have t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n:=n)
    have l := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (2 : ℝ) ^ n)
    field_simp
    linarith only [t,l,b]

theorem hide_price {r : ℝ} (a : 0 < r) (b : r ≤ 1 / 5) (n : ℕ) :
    hideCost n (1 / r) ≤ 3 * volume n r := by
  have h : (∏ i ∈ range n, (1 + 2 ^ i * (1 / r))) =
      (∏ i ∈ range n, (1 + r / 2 ^ i)) * volume n r := by
    rw [volume,←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    field_simp
    ring
  have d : (∏ i ∈ range n, (1 + r / 2 ^ i)) ≤ 2 :=
    le_trans (le_mul_of_one_le_right (prod_nonneg (fun _ _ => by positivity))
      (le_add_of_nonneg_right (by positivity))) (overhead a b n)
  rw [hideCost,h]
  linarith only [mul_le_mul_of_nonneg_right d (vol_pos a n).le,vol_big a b n,vol_pos a n]


-- LiftMinimax
/-- Twin positivity recovery guarantee from any `δ`-accurate oracle `g`. -/
def identifies (n : ℕ) (P r δ : ℝ) : Prop :=
  ∀ (s u : Finset ℕ) (A B : ℕ → ℕ) (g : ℝ → ℝ),
    0 ∈ s → 0 ∈ u →
    ((∑ j ∈ s, A j : ℕ) : ℝ) ≤ P → ((∑ j ∈ u, B j : ℕ) : ℝ) ≤ P →
    agrees s A n r δ g → agrees u B n r δ g → A 0 = B 0

/-- Total linear error budget `sensitivity m * δ + miss m R * P / 2`. -/
def budget (m : ℕ) (P R δ : ℝ) := sensitivity m * δ + miss m R * P / 2

theorem identifies_of_budget {P r R δ : ℝ} {m : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1 / 2) (e : budget m P R δ < 1 / 2) :
    identifies (m + 1) P r δ := by
  intro s u A B g h j p q v w
  obtain ⟨l,t⟩ := abs_lt.mp ((offset h p a b c (fun i k => v i (by omega))).trans_lt e)
  obtain ⟨f,y⟩ := abs_lt.mp ((offset j q a b c (fun i k => w i (by omega))).trans_lt e)
  have I : (A 0 : ℝ) < (B 0 : ℝ) + 1 := by linarith only [l,y]
  have J : (B 0 : ℝ) < (A 0 : ℝ) + 1 := by linarith only [f,t]
  exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast I))
    (Nat.le_of_lt_succ (by exact_mod_cast J))

theorem not_identifies {P r δ : ℝ} {n k : ℕ} (w : hides n P r δ) (p : k ≤ n) :
    ¬ identifies k P r δ := by
  obtain ⟨s,A,B,g,j,h,y,e,v,l,u⟩ := w
  intro m
  have t := m s s A B g j j v (by rwa [←e]) (fun i d => l i (by omega)) (fun i d => u i (by omega))
  omega

theorem one_step {r : ℝ} (a : 0 < r) (b : r ≤ 1 / 5) (n : ℕ) :
    budget n (hideCost n (1 / r)) r (1 / 20) < 1 / 2 := by
  rw [budget]
  have l : miss n r * hideCost n (1 / r) ≤ 3 * (r / 2 ^ n) := by
    rw [←vol_price a,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hide_price a b n) (by unfold miss;positivity)
  by_cases q : n ≤ 1
  · interval_cases n <;> norm_num [sensitivity] at l ⊢ <;> linarith only [l,b]
  have t : (4 : ℝ) ≤ 2 ^ n := (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have d : r / 2 ^ n ≤ 1 / 20 := (div_le_iff₀ (by positivity)).mpr (by linarith only [t,b])
  linarith only [stable n,l,d]

theorem failed_budget {r P : ℝ} {n : ℕ} (a : 0 < r) (b : r ≤ 1 / 5)
    (v : 1 / 2 ≤ budget n P r (1 / 20)) : hides n P r (1 / 20) := by
  refine hides_pair a (by linarith only [b]) le_rfl (by linarith only [b]) ?_
  by_contra! h
  have m := mul_le_mul_of_nonneg_left h.le (show 0 ≤ miss n r by unfold miss;positivity)
  have w := one_step a b n
  unfold budget at v w
  linarith only [v,w,m]

theorem within_one {r P : ℝ} {n : ℕ} (a : 0 < r) (b : r ≤ 1 / 5)
    (v : 1 / 2 ≤ budget n P r (1 / 20)) (w : budget (n + 1) P r (1 / 20) < 1 / 2) :
    hides n P r (1 / 20) ∧ identifies (n + 2) P r (1 / 20) :=
  ⟨failed_budget a b v,identifies_of_budget a.le le_rfl (by linarith only [b]) w⟩

theorem seven_minimal :
    identifies 7 51282051282 (ratioRate (10 ^ 12)) (1 / 20) ∧
      ∀ k < 7, ¬identifies k 51282051282 (ratioRate (10 ^ 12)) (1 / 20) := by
  refine ⟨identifies_of_budget (le_trans (by norm_num) trillion_rate.1)
    trillion_rate.2 (by norm_num) (seven_budget.trans (by norm_num)),?_⟩
  exact fun _ h => not_identifies six (by omega)


-- LiftExactSamples
/-- Integral version of `coefs u n` for natural multipliers `u`. -/
def exactCoefficients (u : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun j => (if j ≤ n then exactCoefficients u n j else 0) +
      if j = 0 then 0 else 2 ^ n * u * exactCoefficients u n (j - 1)

theorem integral_coefs (u n j : ℕ) :
    (exactCoefficients u n j : ℝ) = coefs u n j := by
  induction n generalizing j with
  | zero => simp [exactCoefficients,coefs]
  | succ n ih => simp [exactCoefficients,coefs,widen,ih]

theorem exact_hides {u n : ℕ} {P δ : ℝ} (p : 0 < u) (d : 0 ≤ δ)
    (q : (∏ i ∈ range n, (1 + 2 ^ i * (u : ℝ))) ≤ P) :
    hides n P (1 / u) δ := by
  let h := exactCoefficients u n
  have a : h 0 = 1 := Nat.cast_injective (R:=ℝ)
    (by rw [Nat.cast_one];exact (integral_coefs u n 0).trans (coef_zero _ _))
  have c : (fun i => (h i : ℝ)) = coefs u n := funext (integral_coefs u n)
  obtain ⟨C,D⟩ := split_counts n h
  obtain ⟨F,G⟩ := split_constant n a
  refine ⟨range (n + 2),plusBins n h,minusBins n h,reading (range (n + 2)) (plusBins n h),
    mem_range.mpr (by omega),F,G,C.trans D.symm,?_,?_,?_⟩
  · rw [C,Nat.cast_sum]
    simp_rw [h,integral_coefs]
    exact (total_coef (by positivity) le_rfl n).trans q
  · intro i _
    simpa using d
  intro i e
  rw [split_readings,c]
  have y := vanishes (by positivity : 0 < (1 : ℝ) / u) e
  rw [one_div_one_div] at y
  rw [y,mul_zero,abs_zero]
  exact d


-- LiftPlan
theorem budget_possible {P R δ : ℝ} (p : 0 ≤ P) (u : 0 ≤ R) (v : R ≤ 1 / 2)
    (d : δ ≤ 1 / 20) : ∃ m : ℕ, budget m P R δ < 1 / 2 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one u (by linarith only [v])).mul_const P
  rw [zero_mul] at t
  obtain ⟨m,y⟩ := (t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.174))).exists
  have l : miss m R ≤ R ^ m := (div_le_self (pow_nonneg u _) (one_le_pow₀ (by norm_num))).trans
    (pow_le_pow_of_le_one u (by linarith only [v]) (Nat.le_succ _))
  refine ⟨m,?_⟩
  rw [budget]
  change R ^ m * P < 0.174 at y
  linarith only [mul_le_mul_of_nonneg_right l p,stable m,
    mul_le_mul_of_nonneg_left d (sens_pos m).le,y]

theorem plan {P r : ℝ} (p : 0 ≤ P) (a : 0 < r) (b : r ≤ 1 / 5) :
    ∃ m : ℕ, budget m P r (1 / 20) < 1 / 2 ∧
      identifies (m + 1) P r (1 / 20) ∧
      (∀ k < m, hides k P r (1 / 20) ∧ ¬identifies k P r (1 / 20)) := by
  have t : r ≤ 1 / 2 := by linarith only [b]
  have e := budget_possible p a.le t (le_refl (1 / 20))
  refine ⟨Nat.find e,Nat.find_spec e,identifies_of_budget a.le le_rfl t (Nat.find_spec e),?_⟩
  intro k h
  have f := failed_budget a b (le_of_not_gt (Nat.find_min e h))
  exact ⟨f,not_identifies f le_rfl⟩

theorem count_correct {X m : ℕ} {r R P δ : ℝ} {g : ℝ → ℝ}
    (p : ((primes X).card : ℝ) ≤ P) (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1 / 2)
    (u : budget m P R δ < 1 / 2) (h : accurate X m r δ g) :
    |centre m R P (extrapolate g m r) - ((Soft.twins X).card : ℝ)| < 1 / 2 := by
  rw [←bin_zero]
  exact lt_of_le_of_lt (offset (s:=bins X) (N:=countAt X) (mem_insert_self _ _)
    (by rwa [bin_count]) a b c (fun i v => by rw [bin_reading];exact h i v)) u

theorem threshold {T : ℕ} {z : ℝ} (h : |z - (T : ℝ)| < 1 / 2) : 1 / 2 < z ↔ 0 < T := by
  obtain ⟨u,v⟩ := abs_lt.mp h
  constructor
  · intro b
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,Nat.cast_zero] at v
    linarith only [b,v]
  intro b
  have t : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast b
  linarith only [u,t]

theorem auto_goal (m : ℕ → ℕ) (R P δ : ℕ → ℝ) (g : ℕ → ℝ → ℝ)
    (settings : ∀ X ≥ 16, ((primes X).card : ℝ) ≤ P X ∧ ratioRate X ≤ R X ∧
      R X ≤ 1 / 2 ∧ budget (m X) (P X) (R X) (δ X) < 1 / 2 ∧
      accurate X (m X) (ratioRate X) (δ X) (g X)) :
    arbitrarily (fun X => 1 / 2 < centre (m X) (R X) (P X)
      (extrapolate (g X) (m X) (ratioRate X))) ↔ Shared.Goal := by
  rw [←unbounded]
  have e (X : ℕ) (l : 16 ≤ X) :
      1 / 2 < centre (m X) (R X) (P X) (extrapolate (g X) (m X) (ratioRate X)) ↔ testAt X := by
    obtain ⟨p,b,c,h,y⟩ := settings X l
    rw [single l]
    exact threshold (count_correct p (half_rate l).1.le b c h y)
  constructor
  · intro a N
    obtain ⟨X,l,w⟩ := a (16 + N)
    exact ⟨X,by omega,(e X (by omega)).mp w⟩
  intro a N
  obtain ⟨X,l,w⟩ := a (16 + N)
  exact ⟨X,by omega,(e X (by omega)).mpr w⟩

theorem noisy_budget_possible (X : ℕ) : ∃ m, budget m X (1 / 2) (1 / 20) < 1 / 2 :=
  budget_possible (Nat.cast_nonneg X) (by norm_num) le_rfl le_rfl

/-- Least order meeting the error budget with at most X starts and ratio at most 1/2. -/
def noisyOrder (X : ℕ) : ℕ := Nat.find (noisy_budget_possible X)

/-- One set of choices meets all the hypotheses of `auto_goal` on every eligible window. -/
theorem noisy_settings : ∀ X ≥ 16, ((primes X).card : ℝ) ≤ X ∧ ratioRate X ≤ 1 / 2 ∧
    (1 : ℝ) / 2 ≤ 1 / 2 ∧ budget (noisyOrder X) X (1 / 2) (1 / 20) < 1 / 2 ∧
    accurate X (noisyOrder X) (ratioRate X) (1 / 20) (noisyMass X) := by
  intro X h
  refine ⟨?_, (half_rate h).2, le_rfl, Nat.find_spec (noisy_budget_possible X),
    noisyMass_accurate X _ _⟩
  exact_mod_cast (prime_cap (by omega : 2 ≤ X)).trans (Nat.div_le_self X 2)

/-- The noisy readings give a concrete instance of the equivalence, with no assumptions. -/
theorem auto_goal_witness :
    arbitrarily (fun X => 1 / 2 < centre (noisyOrder X) (1 / 2) X
      (extrapolate (noisyMass X) (noisyOrder X) (ratioRate X))) ↔ Shared.Goal :=
  auto_goal noisyOrder (fun _ => 1 / 2) (fun X => X) (fun _ => 1 / 20) noisyMass noisy_settings

end Lift
end GapTwo

end

end

end Papers.twin_prime_sieve_bounds
