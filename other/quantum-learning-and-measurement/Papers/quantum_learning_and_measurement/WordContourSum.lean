/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.WordContourAlign
public import Papers.quantum_learning_and_measurement.WordContourAnalytic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the slot estimates to the factor ten

The costs k, one-slot scales s and dual norms d are shared across all
words. The phase and loss witnesses may vary with the word and with the
alignment parameter. The normalized weights may vary with z.
-/

noncomputable section
namespace QuantumLearning.WordContour
open Finset

variable {ι : Type*} {I : Finset ι} {M l : ℝ} {k s d : ι → ℝ}

/-- Dilution in the lower design can only cost the stated cubic factor. -/
theorem product_bound {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (ht : ∑ i ∈ I, y i ≤ 1 / 2) :
    (1 - (∑ i ∈ I, y i)/3)^3 ≤ ∏ i ∈ I, (1 + y i)⁻¹ := by
  rw [prod_inv_distrib]
  let Y := ∑ i ∈ I, y i
  have hp : 0 < ∏ i ∈ I, (1+y i) := prod_pos fun i _ => by have := hy i; positivity
  have h : 1-Y/3 ≤ Real.exp (-Y/3) := by linarith only [Real.add_one_le_exp (-Y/3)]
  have hh := pow_le_pow_left₀ (by dsimp [Y]; linarith only [ht]) h 3
  have he : Real.exp (-Y/3)^3 = (Real.exp Y)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    norm_num
    ring
  rw [he] at hh
  exact hh.trans (inv_anti₀ hp (Real.prod_one_add_le_exp_sum I hy))

/-- Use the same fraction on every slot. At zero loss the fraction is one. -/
theorem phase_budget {y v b : ℝ} (hy : 0 ≤ y) (hv : y ≤ v) (hb : 0 ≤ b)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → a*y ≤ 1/2 → (1-a*y/3)^3*(a*b) ≤ M) :
    b ≤ M * phi v := by
  let t := max 1 (2*v)
  let m := min (1/2) v
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have ha : 1/t ≤ 1 := (div_le_one ht').mpr ht
  have hv' : 1/t*y ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht']
    linarith only [show 2*v ≤ t from le_max_right _ _, hv]
  have hmy : 1/t*y ≤ m := le_min hv' ((mul_le_of_le_one_left hy ha).trans hv)
  have hm : m ≤ 1/2 := min_le_left _ _
  have h0 : 0 < 1-m/3 := by linarith
  have h' := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h0.le (show 1-m/3 ≤ 1-1/t*y/3 by linarith only [hmy]) 3)
    (show 0 ≤ 1/t*b by positivity)).trans (h _ (by positivity) ha hv')
  change b ≤ M * (t/(1-m/3)^3)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos h0 _)]
  field_simp at h'
  linarith only [h']

/-- Complete the square using the aligned phase. The overlap normalization
n is positive and at most one, so it can only increase the unsigned slope. -/
theorem slot_cost {r s t D K B P n : ℝ} (hl : 0 < l) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hs : t ≤ s) (hd : 0 ≤ D) (hn : 0 < n) (hn' : n ≤ 1)
    (hc : K = r ^ 2 * t ^ 2 + 2 * r * B - D ^ 2)
    (he : |l * B - P| ≤ l * (ratio l) ^ 2 * t * D) :
    K ≤ r^2*s^2 + r/l * |2*P/n| + 2*r*s*(ratio l)^2*D - D^2 := by
  have hp : 2*P ≤ |2*P/n| := by
    rw [abs_div, abs_of_pos hn]
    exact (le_abs_self _).trans (le_div_iff₀ hn |>.mpr
      (mul_le_of_le_one_right (abs_nonneg _) hn'))
  have hb : 2*B ≤ |2*P/n| / l + 2*s*(ratio l)^2*D := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hl]
    have hh := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ l*(ratio l)^2*D by positivity)
    linarith only [hh, (abs_le.mp he).2, hp]
  rw [hc]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hs 2) (sq_nonneg r)
  have h := mul_le_mul_of_nonneg_left hb hr
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [h, hh]

/-- Scalar content of the aligned slot estimates and of the definition
of the maximum design score on one fixed word. -/
def Aligned (I : Finset ι) (M l : ℝ) (k s d : ι → ℝ) : Prop :=
  ∃ y b : ι → ℝ,
    (∀ i ∈ I, 0 ≤ y i ∧ y i ≤ loss l * (d i)^2) ∧
    (∀ i ∈ I, 0 ≤ b i) ∧
    (∀ i ∈ I, k i ≤ (1/M)^2 * (s i)^2 + (1/M)/l * b i +
      2*(1/M)*s i*(ratio l)^2*d i - (d i)^2) ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 → a * (∑ i ∈ I, y i) ≤ 1/2 →
      (1 - a * (∑ i ∈ I, y i)/3)^3 * (a * ∑ i ∈ I, b i) ≤ M)

theorem sum_cost (hM : 0 < M) (hl : 0 < l)
    (hs : 4 * (499 / 500) * (∑ i ∈ I, (s i) ^ 2) ≤ M ^ 2) (ha : Aligned I M l k s d) :
    ∑ i ∈ I, k i ≤ cost l (loss l) (ratio l) (Real.sqrt (∑ i ∈ I, (d i)^2)) := by
  obtain ⟨y,b,hy,hb,hk,hm⟩ := ha
  let D := Real.sqrt (∑ i ∈ I, (d i)^2)
  have he : D^2 = ∑ i ∈ I, (d i)^2 := Real.sq_sqrt (by positivity)
  have hy' : ∑ i ∈ I, y i ≤ loss l * D^2 := by
    rw [he, mul_sum]
    exact sum_le_sum fun i hi => (hy i hi).2
  have hp := phase_budget (sum_nonneg fun i h => (hy i h).1) hy' (sum_nonneg hb) hm
  have hs' : ∑ i ∈ I, (s i)^2 ≤ M^2/(4*(499/500)) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hs]
  have hc : ∑ i ∈ I, s i * d i ≤ M/(2*Real.sqrt (499/500)) * D := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt I s d).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [Real.sqrt_le_iff, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact ⟨by positivity, by norm_num at hs' ⊢; exact hs'⟩
  calc
    _ ≤ ∑ i ∈ I, ((1/M)^2 * (s i)^2 + (1/M)/l * b i +
        2*(1/M)*(ratio l)^2*(s i*d i) - (d i)^2) := by
      apply sum_le_sum
      intro i hi
      exact (hk i hi).trans_eq (by ring)
    _ = (1/M)^2 * (∑ i ∈ I, (s i)^2) + (1/M)/l * (∑ i ∈ I, b i) +
        2*(1/M)*(ratio l)^2 * (∑ i ∈ I, s i * d i) - D^2 := by
      rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, he]
    _ ≤ (1/M)^2 * (M^2/(4*(499/500))) + (1/M)/l * (M * phi (loss l * D^2)) +
        2*(1/M)*(ratio l)^2 * (M/(2*Real.sqrt (499/500)) * D) - D^2 := by
      exact sub_le_sub_right (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hs' (by positivity))
          (mul_le_mul_of_nonneg_left hp (by positivity)))
        (mul_le_mul_of_nonneg_left hc (by positivity))) _
    _ = _ := by
      change _ = cost l (loss l) (ratio l) D
      unfold cost
      field_simp

theorem sum_bound (hM : 0 < M) (hs : 4 * (499 / 500) * (∑ i ∈ I, (s i) ^ 2) ≤ M ^ 2)
    (ha : ∀ l, 0 < l → l < 1 → Aligned I M l k s d) :
    ∑ i ∈ I, k i ≤ 31/20 := by
  have hl : loss (4/5) = 2/5 := by
    have h : Real.sqrt (1-(4/5)^2) = 3/5 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [loss, h]; norm_num
  have hr : loss (8/17) = 2/17 := by
    have h : Real.sqrt (1-(8/17)^2) = 15/17 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [loss, h]; norm_num
  apply word_cost (Real.sqrt_nonneg (∑ i ∈ I, (d i)^2))
  · have h := sum_cost hM (by norm_num) hs (ha (4/5) (by norm_num) (by norm_num))
    rwa [ratio, hl, show (2/5 : ℝ)/(4/5) = 1/2 by norm_num] at h
  · have h := sum_cost hM (by norm_num) hs (ha (8/17) (by norm_num) (by norm_num))
    rwa [ratio, hr, show (2/17 : ℝ)/(8/17) = 1/4 by norm_num] at h

variable {Ω : Type*} [Fintype Ω] {slots : Ω → Finset ι}

/-- Independent simultaneous normalization yields a convex combination
of products, with a single bound for every word. -/
theorem weighted_products {w : Ω → ℝ} {u K : ℝ}
    (hu : 0 ≤ u) (hk : ∀ i, 0 ≤ k i) (hc : ∀ a, ∑ i ∈ slots a, k i ≤ K)
    (hw : ∀ a, 0 ≤ w a) (hn : ∑ a, w a = 1) :
    ∑ a, w a * (∏ i ∈ slots a, (1+u*k i)) ≤ Real.exp (u*K) := by
  calc
    _ ≤ ∑ a, w a * Real.exp (u*K) := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hw a)
      refine (Real.prod_one_add_le_exp_sum (slots a)
        (fun i => mul_nonneg hu (hk i))).trans ?_
      rw [← mul_sum]
      exact Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left (hc a) hu)
    _ = _ := by rw [← sum_mul, hn, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Data remaining after the one-slot duality, tensor order and score
estimates. A slot's gauge and dual defect are fixed across all words. -/
def Certificate (slots : Ω → Finset ι) (M J : ℝ) (A : ℂ → E) : Prop :=
  (∀ z, AnalyticAt ℂ A z) ∧ ‖A 0‖^2 = 1 ∧ J ≤ 4*‖deriv A 0‖^2 ∧
  ∃ k s d : ι → ℝ, (∀ i, 0 ≤ k i) ∧
    (∀ a, 4*(499/500) * (∑ i ∈ slots a, (s i)^2) ≤ M^2) ∧
    (∀ a l, 0 < l → l < 1 → Aligned (slots a) M l k s d) ∧
    (∀ z : ℂ, ∃ w : Ω → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ‖A z‖^2 ≤ ∑ a, w a * ∏ i ∈ slots a,
        (1 + max (‖z/(1/(M : ℂ))‖^2) |(z/(1/(M : ℂ))).im| * k i))

/-- This conclusion needs no lower bound on the probability of a word. -/
theorem test_bound {J : ℝ} {A : ℂ → E} (hM : 0 < M)
    (h : Certificate slots M J A) : J < 10*M^2 := by
  obtain ⟨ha,h₀,hj,k,s,d,hk,hs,hw,hb⟩ := h
  apply information_bound hM ha h₀ hj (le_refl (31/20))
  intro z
  obtain ⟨w,hw',hn,h⟩ := hb z
  exact h.trans (weighted_products ((sq_nonneg _).trans (le_max_left _ _)) hk
    (fun a => sum_bound hM (hs a) (hw a)) hw' hn)

open Filter Topology

/-- Allow an arbitrarily small increase of the design bound. This also
covers M = 0. The amplitude and the chosen gauges may depend on the radius. -/
theorem test_bound_limit {J : ℝ} (hM : 0 ≤ M)
    (h : ∀ m : ℝ, M < m → ∃ A : ℂ → E, Certificate slots m J A) : J ≤ 10*M^2 := by
  have ht : Tendsto (fun x : ℝ => 10*x^2) (𝓝[>] M) (𝓝 (10*M^2)) :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with m hm
  obtain ⟨A,ha⟩ := h m hm
  exact (test_bound (hM.trans_lt hm) ha).le

/-- The amplitude space can depend on the test. -/
theorem supremum_bound {T : Type*} {J : T → ℝ}
    {H : T → Type*} [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℂ (H t)]
    (hM : 0 ≤ M)
    (h : ∀ t m, M < m → ∃ A : ℂ → H t, Certificate slots m (J t) A) :
    (⨆ t, J t) ≤ 10*M^2 :=
  Real.iSup_le (fun t => test_bound_limit hM (h t)) (by positivity)

end QuantumLearning.WordContour

end

end Papers.quantum_learning_and_measurement
