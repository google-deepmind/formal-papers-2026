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

public import Papers.quantum_learning_and_measurement.StreamSignalScale
public import Papers.quantum_learning_and_measurement.StreamSignalGap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two tests on opposite signs

Within a group with one real sign, taking conjugates as needed puts all
contrasts in the same quadrant. Projection onto its bisector bounds the
coherent sum from below by the sum of norms divided by √2.
-/

open scoped ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {ι : Type} {I : Finset ι} {x : ι → ℂ} {y : ι → ℝ} {k : ℝ}

/-- `upperPhase` is given by `if 0 ≤ z.im then z else conj z`. -/
def upperPhase (z : ℂ) := if 0 ≤ z.im then z else conj z

lemma upperPhase_re (z : ℂ) : (upperPhase z).re = z.re := by
  unfold upperPhase
  split <;> simp

lemma upperPhase_im (z : ℂ) : (upperPhase z).im = |z.im| := by
  unfold upperPhase
  split
  next h => exact (abs_of_nonneg h).symm
  next h => rw [Complex.conj_im, abs_of_neg (lt_of_not_ge h)]

lemma upperPhase_norm (z : ℂ) : ‖upperPhase z‖ = ‖z‖ := by
  unfold upperPhase
  split <;> simp

/-- `sameSide` is given by `(∀ i ∈ I, 0 ≤ (x i).re) ∨ (∀ i ∈ I, (x i).re ≤ 0)`. -/
def sameSide (I : Finset ι) (x : ι → ℂ) : Prop :=
  (∀ i ∈ I, 0 ≤ (x i).re) ∨ (∀ i ∈ I, (x i).re ≤ 0)

private lemma side_re (h : sameSide I x) :
    (∑ i ∈ I, |(x i).re|) = |∑ i ∈ I, (x i).re| := by
  rcases h with h|h
  · rw [abs_of_nonneg (Finset.sum_nonneg h)]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (h i hi)
  · rw [abs_of_nonpos (Finset.sum_nonpos h), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (h i hi)

private lemma bisector (z : ℂ) : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  linarith only [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]

theorem side_projection (h : sameSide I x) :
    (∑ i ∈ I, ‖x i‖) / Real.sqrt 2 ≤ ‖∑ i ∈ I, upperPhase (x i)‖ := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (bisector _)
  have him : 0 ≤ ∑ i ∈ I, |(x i).im| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [Complex.re_sum, Complex.im_sum, upperPhase_re, upperPhase_im,
    ← side_re h, abs_of_nonneg him, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (x i)

lemma side_margin (h : sameSide I x) :
    33/50 * (∑ i ∈ I, ‖x i‖) ≤ ‖∑ i ∈ I, upperPhase (x i)‖ -
      (∑ i ∈ I, ‖x i‖) * signalLoss (21/20) := by
  have hs : 0 ≤ ∑ i ∈ I, ‖x i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn : (707:ℝ)/1000 ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc : 33/50 + signalLoss (21/20) ≤ (707:ℝ)/1000 := by norm_num [signalLoss]
  have hh := mul_le_mul_of_nonneg_right (hc.trans hn) hs
  rw [one_div, inv_mul_eq_div] at hh
  linarith only [hh, side_projection h]

/-- `groupScale` is given by `signalScale (∑ i ∈ I, ‖x i‖) (∑ i ∈ I, y i)`. -/
def groupScale (I : Finset ι) (x : ι → ℂ) (y : ι → ℝ) :=
  signalScale (∑ i ∈ I, ‖x i‖) (∑ i ∈ I, y i)

/-- `groupGap` is given by `signalGap I (fun i => upperPhase (x i)) y (groupScale I x y)`. -/
def groupGap (I : Finset ι) (x : ι → ℂ) (y : ι → ℝ) :=
  signalGap I (fun i => upperPhase (x i)) y (groupScale I x y)

theorem group_lower (h : sameSide I x) (hy : ∀ i, 0 ≤ y i) :
    33/100 * (groupScale I x y * ∑ i ∈ I, ‖x i‖) *
      Real.exp (-(groupScale I x y * ∑ i ∈ I, y i)) ≤ groupGap I x y := by
  obtain ⟨hu,_,_,hr⟩ := signalScale_bounds (∑ i ∈ I, ‖x i‖) (∑ i ∈ I, y i)
  have he := signal_odd I (fun i => upperPhase (x i)) hy hu (r := 21/20)
    (by simp only [upperPhase_norm]; exact hr) le_rfl
  simp only [upperPhase_norm] at he
  refine le_trans ?_ he
  unfold groupScale
  have hm := mul_le_mul_of_nonneg_left (side_margin h)
    (mul_nonneg hu (Real.exp_pos (-(groupScale I x y * ∑ i ∈ I, y i))).le)
  unfold groupScale at hm
  linarith only [hm]

theorem group_shortfall (h : sameSide I x) (hy : ∀ i, 0 ≤ y i) (hk : k ≤ 50 / 33)
    (hgap : groupGap I x y < 33 / 400 * k) :
    (∑ i ∈ I, ‖x i‖) < k/4 * signalCost (∑ i ∈ I, y i) :=
  signal_shortfall hk (group_lower h hy) hgap

variable [Fintype ι] [DecidableEq ι]

/-- `positiveSide` is given by `Finset.univ.filter fun i => 0 ≤ (x i).re`. -/
def positiveSide (x : ι → ℂ) : Finset ι := Finset.univ.filter fun i => 0 ≤ (x i).re

omit [DecidableEq ι] in
lemma positiveSide_sign (x : ι → ℂ) : sameSide (positiveSide x) x :=
  Or.inl fun _ hi => (Finset.mem_filter.mp hi).2

lemma negativeSide_sign (x : ι → ℂ) : sameSide (positiveSide x)ᶜ x := by
  right
  intro i hi
  apply le_of_not_gt
  intro h
  exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩)

/-- Two unsuccessful tests imply the small-contrast inequality for the whole list. -/
theorem two_shortfalls (hy : ∀ i, 0 ≤ y i) (hk : 0 ≤ k) (hk' : k ≤ 50 / 33)
    (hpos : groupGap (positiveSide x) x y < 33 / 400 * k)
    (hneg : groupGap (positiveSide x)ᶜ x y < 33 / 400 * k) :
    (∑ i, ‖x i‖) < k/4 * (1 + signalCost (∑ i, y i)) := by
  have h := add_lt_add (group_shortfall (positiveSide_sign x) hy hk' hpos)
    (group_shortfall (negativeSide_sign x) hy hk' hneg)
  rw [Finset.sum_add_sum_compl, ← mul_add] at h
  apply h.trans_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hy' (I : Finset ι) : 0 ≤ ∑ i ∈ I, y i := Finset.sum_nonneg fun i _ => hy i
  have hh := signalCost_pair (hy' (positiveSide x)) (hy' (positiveSide x)ᶜ)
  rwa [Finset.sum_add_sum_compl] at hh


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
