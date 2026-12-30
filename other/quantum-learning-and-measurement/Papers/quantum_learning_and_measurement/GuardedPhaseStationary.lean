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

public import Papers.quantum_learning_and_measurement.GuardedPhaseBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coordinate optimality for the coherence response

A single coordinate can be optimized by completing a square. The clipped
branch includes a panel whose other panels have zero total response.
Normalizing the individual contributions at any stationary point gives
a strictly positive probability vector attaining the global certificate.
-/

open Finset
noncomputable section
namespace QuantumLearning.GuardedPhase

variable {A c w z : ℝ}

/-- Equality in the one-coordinate quadratic estimate. -/
theorem coordinate_gap (A c w z : ℝ) :
    (A^2*c + w^2)*(1+c*z^2) - c*(A+w*z)^2 = (w-A*c*z)^2 := by ring

theorem coordinate_optimum (hA : 0 ≤ A) (hc : 0 < c) (hw : 0 < w)
    (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (A + w * y) ^ 2 * (1 + c * z ^ 2) ≤ (A + w * z) ^ 2 * (1 + c * y ^ 2)) :
    0 < z ∧ A*c*z ≤ w ∧ (z < 1 → A*c*z = w) := by
  rcases le_or_gt (A*c) w with hu|hu
  · have he : z = 1 := by
      by_contra! hne
      have hlt := lt_of_le_of_ne hz.2 hne
      have hh : 0 < w-A*c*z := sub_pos.mpr
        ((mul_le_mul_of_nonneg_right hu hz.1).trans_lt (mul_lt_of_lt_one_right hw hlt))
      have hpos : 0 < (1-z)*((A+w)*(w-A*c*z) + (A+w*z)*(w-A*c)) := by
        have := sub_pos.mpr hlt
        have := sub_nonneg.mpr hu
        have := hz.1
        positivity
      linarith only [h 1 ⟨zero_le_one,le_rfl⟩,hpos]
    rw [he,mul_one]
    exact ⟨zero_lt_one,hu,fun hlt => (lt_irrefl _ hlt).elim⟩
  · let y := w/(A*c)
    have hpos := hw.trans hu
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨(div_pos hw hpos).le,(div_le_one hpos).mpr hu.le⟩
    have he : A*c*y = w := mul_div_cancel₀ _ hpos.ne'
    have hg := coordinate_gap A c w y
    rw [he,sub_self,zero_pow (by decide),sub_eq_zero] at hg
    have hs : (w-A*c*z)^2*(1+c*y^2) ≤ 0 := by
      rw [← coordinate_gap]
      linarith only [mul_le_mul_of_nonneg_left (h y hy) hc.le,
        congrArg (fun v => v*(1+c*z^2)) hg]
    have he' : A*c*z = w := by
      have ht : 0 < 1+c*y^2 := by positivity
      have hs' := nonpos_of_mul_nonpos_left hs ht
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs' (sq_nonneg _)))).symm
    exact ⟨pos_of_mul_pos_right (he'.trans_gt hw) hpos.le, he'.le, fun _ => he'⟩

variable {ι : Type*} [Fintype ι] {d C b p : ι → ℝ}

/-- `Stationary` is given by `∀ i, 0 < b i ∧ (signal d b - d i*b i)*C i*b i ≤ d i ∧ (b i < 1 →
(signal d b - d i*b i)*C i*b i = d i)`. -/
def Stationary (d C b : ι → ℝ) : Prop :=
  ∀ i, 0 < b i ∧ (signal d b - d i*b i)*C i*b i ≤ d i ∧
    (b i < 1 → (signal d b - d i*b i)*C i*b i = d i)

theorem signal_nonneg (hd : ∀ i, 0 < d i) (hb : b ∈ cube ι) :
    0 ≤ signal d b := sum_nonneg fun i _ => mul_nonneg (hd i).le (hb i).1

theorem response_nonneg (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) :
    0 ≤ response d C b := div_nonneg (signal_nonneg hd hb) (normalizer_pos hC _).le

theorem response_update_sq [DecidableEq ι] (hC : ∀ i, 0 < C i)
    (d b : ι → ℝ) (i : ι) (z : ℝ) :
    response d C (Function.update b i z)^2 =
      (signal d b - d i*b i + d i*z)^2 /
        ((1+C i*z^2) * ∏ j ∈ univ.erase i, (1+C j*(b j)^2)) := by
  have hs : signal d (Function.update b i z) = signal d b - d i * b i + d i * z := by
    unfold signal
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => d j * b j)
      (mem_univ i), Function.update_self, add_sub_cancel_right]
    exact congrArg (· + d i*z) (sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hj)])
  rw [response, div_pow, hs, normalizer_sq hC, ← mul_prod_erase _ _ (mem_univ i),
    Function.update_self]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- A global maximizer satisfies the one-sided coordinate conditions,
including strict positivity of each chosen strength. -/
theorem stationary_of_max (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι)
    (hmax : ∀ x ∈ cube ι, response d C x ≤ response d C b) : Stationary d C b := by
  classical
  intro i
  have hA : 0 ≤ signal d b - d i*b i :=
    sub_nonneg.mpr (single_le_sum (fun j _ => mul_nonneg (hd j).le (hb j).1) (mem_univ i))
  refine coordinate_optimum hA (hC i) (hd i) (hb i) fun z hz => ?_
  have hu : Function.update b i z ∈ cube ι := by
    intro j
    by_cases hji : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne hji]
      exact hb j
  have hle := pow_le_pow_left₀ (response_nonneg hd hC hu) (hmax _ hu) 2
  have he := response_update_sq hC d b i (b i)
  rw [Function.update_eq_self] at he
  have hprod : 0 < ∏ j ∈ univ.erase i, (1+C j*(b j)^2) := by
    refine prod_pos fun j _ => ?_
    have := hC j
    positivity
  have := hC i
  rw [response_update_sq hC, he, div_le_div_iff₀ (by positivity)
    (by positivity), ← mul_assoc, ← mul_assoc] at hle
  exact le_of_mul_le_mul_right hle hprod

/-- Probability weights proportional to the individual contributions. -/
def shares (d b : ι → ℝ) (i : ι) := d i*b i / signal d b

variable [Nonempty ι]

theorem signal_pos_of_stationary (hd : ∀ i, 0 < d i) (h : Stationary d C b) :
    0 < signal d b := sum_pos (fun i _ => mul_pos (hd i) (h i).1) univ_nonempty

theorem shares_mem (hd : ∀ i, 0 < d i) (h : Stationary d C b) :
    shares d b ∈ simplex ι := by
  have hs := signal_pos_of_stationary hd h
  refine ⟨fun i => div_pos (mul_pos (hd i) (h i).1) hs, ?_⟩
  unfold shares
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hs.ne'

theorem strengths_shares (hd : ∀ i, 0 < d i) (hb : b ∈ cube ι) (h : Stationary d C b) :
    strengths C (shares d b) = b := by
  have hs := signal_pos_of_stationary hd h
  funext i
  obtain ⟨hz,hu,hi⟩ := h i
  have he : C i * (1-shares d b i) * (b i)^2 =
      ((signal d b - d i*b i)*C i*b i)*b i / signal d b := by
    unfold shares
    field_simp
  symm
  apply eq_cap ((shares_mem hd h).1 i) hz (hb i).2
  · rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hz.le) hs.le
  · intro hl
    rw [he,hi hl]
    rfl

theorem balanced_shares (hd : ∀ i, 0 < d i) (hb : b ∈ cube ι) (h : Stationary d C b) :
    Balanced d C (shares d b) := by
  refine ⟨signal d b,fun i => ?_⟩
  rw [strengths_shares hd hb h, shares, mul_div_cancel₀ _ (signal_pos_of_stationary hd h).ne']

theorem stationary_attains (hd : ∀ i, 0 < d i) (hb : b ∈ cube ι) (h : Stationary d C b) :
    response d C b = certificate d C (shares d b) := by
  have he := balanced_attains (shares_mem hd h) (balanced_shares hd hb h)
  rwa [strengths_shares hd hb h] at he

/-- Every one-sided stationary point is globally optimal. -/
theorem stationary_iff_max (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) :
    Stationary d C b ↔ ∀ x ∈ cube ι, response d C x ≤ response d C b := by
  refine ⟨fun h x hx => ?_, stationary_of_max hd hC hb⟩
  exact (response_bound (shares_mem hd h) hd hC hx).trans_eq (stationary_attains hd hb h).symm

theorem balanced_of_equality (hp : p ∈ simplex ι) (hd : ∀ i, 0 < d i)
    (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι)
    (he : response d C b = certificate d C p) : Balanced d C p := by
  have hstat := stationary_of_max hd hC hb (fun _ hx => (response_bound hp hd hC hx).trans_eq
      he.symm)
  rw [response,certificate, div_eq_div_iff (normalizer_pos hC _).ne'
    (normalizer_pos hC _).ne'] at he
  have hsig : signal d b = peak d C p * relative C p b := by
    refine le_antisymm (signal_bound hp hb (le_peak hp d C)) ?_
    apply le_of_mul_le_mul_right _ (normalizer_pos hC (strengths C p))
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (relative_bound hp hC hb) (peak_pos hp hd _).le
  have heq : (∑ i, (d i * strengths C p i) * (b i / strengths C p i)) =
      ∑ i, (peak d C p * p i) * (b i / strengths C p i) := by
    calc
      _ = signal d b := sum_congr rfl fun i _ => by
        rw [mul_assoc, mul_div_cancel₀ _ (strengths_pos hp C i).ne']
      _ = _ := by simpa only [relative,mul_sum,mul_assoc] using hsig
  have hpos (i : ι) := div_pos (hstat i).1 (strengths_pos hp C i)
  refine ⟨peak d C p, fun i => mul_right_cancel₀ (hpos i).ne' ?_⟩
  exact (sum_eq_sum_iff_of_le (fun j _ => mul_le_mul_of_nonneg_right
    (le_peak hp d C j) (hpos j).le)).mp heq i (mem_univ i)

/-- Equality is equivalent to optimality on both sides. This also
covers the possible nonuniqueness with just two panels. -/
theorem equality_iff (hp : p ∈ simplex ι) (hd : ∀ i, 0 < d i)
    (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) :
    response d C b = certificate d C p ↔ Stationary d C b ∧ Balanced d C p := by
  constructor
  · intro he
    exact ⟨stationary_of_max hd hC hb (fun _ hx => (response_bound hp hd hC hx).trans_eq he.symm),
      balanced_of_equality hp hd hC hb he⟩
  · rintro ⟨h,hbal⟩
    exact le_antisymm (response_bound hp hd hC hb) ((balanced_attains hp hbal).symm.trans_le
      ((stationary_iff_max hd hC hb).mp h _ (strengths_mem hp C)))

theorem equality_iff_unique (hp : p ∈ simplex ι) (hd : ∀ i, 0 < d i)
    (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) (hn : 3 ≤ Fintype.card ι) :
    response d C b = certificate d C p ↔ b = strengths C p ∧ Balanced d C p := by
  refine ⟨fun he => ⟨equality_strengths hp hd hC hb hn he, balanced_of_equality hp hd hC hb he⟩, ?_⟩
  rintro ⟨rfl,h⟩
  exact balanced_attains hp h

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
