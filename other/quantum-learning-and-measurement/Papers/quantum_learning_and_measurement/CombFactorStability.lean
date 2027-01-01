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

public import Papers.quantum_learning_and_measurement.CombFactorDensity
public import Papers.quantum_learning_and_measurement.CombFactorMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stability of the dual optimum

Write the perturbed response as (1-a)J + H. For sufficiently small
perturbations H still dominates (ac/2)I. Its displacement has squared
integral of order a². The coercive estimate bounds its score by a
constant times a, uniformly over trials and testers.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology

variable {I : Type} [Fintype I] {κ a c : ℝ}

/-- Used for targets with bounded dual values. -/
def dualCost (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) : ℝ :=
  sSup (dualValues κ F J)

theorem zero_mem_dual (hk : 0 < κ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) :
    0 ∈ dualValues κ F J := by
  have h : DiskRational (fun _ => (0 : ℂ)) :=
    ⟨0, 1, by simp, by simp⟩
  have hz : FrequencyTrial (fun _ => (0 : ℂ)) := by
    convert! FrequencyTrial.of_disk hk h using 1
    funext x
    simp [weighted]
  exact ⟨fun _ => 0, fun _ _ => hz, by simp [score, dualPoint]⟩

theorem dualCost_lub (hk : 0 < κ) {F : Matrix I I ℂ} {J : ℂ → Matrix I I ℂ}
    (hb : BddAbove (dualValues κ F J)) : IsLUB (dualValues κ F J) (dualCost κ F J) :=
  isLUB_csSup ⟨0, zero_mem_dual hk _ _⟩ hb

theorem optimum_limit (hk : 0 < κ) (F : Matrix I I ℂ)
    {J : ℂ → Matrix I I ℂ} (hj : ContinuousOn J boundary)
    (hb : BddAbove (dualValues κ F J))
    {K : ℕ → ℂ → Matrix I I ℂ} (hc : ∀ n, ContinuousOn (K n) boundary)
    (hu : TendstoUniformlyOn K J atTop boundary)
    {E : ℕ → ℝ} (he : ∀ n, IsLUB (dualValues κ F (K n)) (E n))
    (hup : ∀ ε > 0, ∀ᶠ n in atTop, E n < dualCost κ F J + ε) :
    Tendsto E atTop (𝓝 (dualCost κ F J)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨Z, hz, rfl⟩, hlo, _⟩ :=
    (dualCost_lub hk hb).exists_between (sub_lt_self _ hε)
  have ht := (score_tendsto_of_uniform hk hz F hj hc hu).eventually_const_lt hlo
  filter_upwards [ht, hup ε hε] with n hn hn'
  have hle : score κ F (K n) Z ≤ E n := (he n).1 ⟨Z, hz, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hle, hn, hn']

variable [DecidableEq I]

omit [Fintype I] in
theorem Dominates.scale {J : Matrix I I ℂ} (h : Dominates J c) (ha : 0 ≤ a) :
    Dominates (a • J) (a * c) := by
  unfold Dominates
  rw [← smul_smul, ← smul_sub]
  exact h.smul ha

theorem difference_positive {J K : Matrix I I ℂ} (h : Dominates J c)
    (hh : K.IsHermitian) (ha : 0 ≤ a) (hd : ‖K - J‖ ≤ a * c / 2) :
    Dominates (K - (1 - a) • J) (a * c / 2) := by
  have hp := (h.scale ha).perturb (hh.sub h.hermitian) hd
  rw [show a * c - a * c / 2 = a * c / 2 by ring] at hp
  rw [sub_smul, one_smul]
  convert hp using 1
  abel

theorem difference_sq (J K L : Matrix I I ℂ) (a : ℝ) :
    ‖(K - (1 - a) • J) - (L - (1 - a) • L)‖^2 ≤
      2 * ‖K - J‖^2 + (2 * a^2) * ‖J - L‖^2 := by
  have h : (K - (1 - a) • J) - (L - (1 - a) • L) = (K - J) + a • (J - L) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rw [h]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul, Real.norm_eq_abs]
  have hsq := sq_nonneg (‖K - J‖ - |a| * ‖J - L‖)
  have h' : (|a| * ‖J - L‖)^2 = a^2 * ‖J - L‖^2 := by rw [mul_pow, sq_abs]
  linarith only [hsq, h']

variable {P : List Port} {J : Response P} {K : ℕ → Response P}

/-- The displacement of the small correction H. -/
theorem Approximation.difference (h : Approximation κ J K) (hk : 0 < κ)
    (hj : ContinuousOn J.top boundary)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2)) (n : ℕ) (a : ℝ) :
    let H := (K n).top - (1 - a) • J.top
    Integrable (fun x => ‖H (cayley κ x) - H 1‖^2) ∧
    (∫ x, ‖H (cayley κ x) - H 1‖^2) ≤
      2 * (∫ x, errSq κ (K n) J x) + (2 * a^2) *
        (∫ x, ‖J.top (cayley κ x) - J.top 1‖^2) := by
  intro H
  have hc : ContinuousOn H boundary := (h.continuous n).continuousOn.sub
    (hj.const_smul (1 - a))
  have hg : Continuous (fun x => ‖H (cayley κ x) - H 1‖^2) :=
    ((hc.comp_continuous (cayley_continuous hk)
      (fun x => mem_boundary.mpr (cayley_norm hk x))).sub continuous_const).norm.pow 2
  have hd : ∀ x, ‖H (cayley κ x) - H 1‖^2 ≤
      2 * errSq κ (K n) J x + (2 * a^2) * ‖J.top (cayley κ x) - J.top 1‖^2 := by
    intro x
    simp only [H, Pi.sub_apply, Pi.smul_apply, h.reference]
    exact difference_sq _ _ _ _
  have hm := ((h.integrable n).const_mul 2).add (hi.const_mul (2 * a^2))
  have hi' : Integrable (fun x => ‖H (cayley κ x) - H 1‖^2) := by
    apply hm.mono' hg.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hd x
  have hle := integral_mono hi' hm hd
  simp only [Pi.add_apply] at hle
  rw [integral_add ((h.integrable n).const_mul 2) (hi.const_mul (2 * a^2)),
    integral_const_mul, integral_const_mul] at hle
  exact ⟨hi', hle⟩

theorem Approximation.upper (h : Approximation κ J K) (hk : 0 < κ) (hc : 0 < c)
    (hj : ContinuousOn J.top boundary) (hb : ∀ z ∈ boundary, Dominates (J.top z) c)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2))
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ n in atTop, ∀ F ∈ testers P, ∀ Z, Admissible Z →
      score κ F (K n).top Z ≤ (1 - a) * dualCost κ F J.top +
        a * (4 * (outputDim P : ℝ) * (1 + ∫ x, ‖J.top (cayley κ x) - J.top 1‖^2) / c /
          (2 * π)) := by
  have hp : 0 < a * c / 2 := by positivity
  obtain ⟨B, hB⟩ := strict_finite hk hc hj hb hi
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform _ hp,
      h.l2.eventually_lt_const (by positivity : 0 < a^2)] with n hn hsmall
  rintro _ ⟨G, t, rfl⟩ Z hz
  let H := (K n).top - (1 - a) • J.top
  have ht : ContinuousOn H boundary := (h.continuous n).continuousOn.sub
    (hj.const_smul (1 - a))
  have hpos : ∀ z ∈ boundary, Dominates (H z) (a * c / 2) := by
    intro z hZ
    have hd := hn z hZ
    rw [dist_eq_norm'] at hd
    exact difference_positive (hb _ hZ) (h.positive n _ hZ).isHermitian ha.le hd.le
  obtain ⟨hI, hle⟩ := h.difference hk hj hi n a
  have hcost := score_positive_bound hk hp t.wires ht hpos hI hz
  rw [t.wires_sq, ← Tester.F] at hcost
  have hs : score κ t.F (K n).top Z =
      (1 - a) * score κ t.F J.top Z + score κ t.F H Z := by
    have he := score_mix hk hz t.F hj ht (1 - a) 1
    rw [one_smul, one_mul, show (1 - a) • J.top + H = (K n).top from
      add_sub_cancel _ _] at he
    exact he
  rw [hs]
  apply add_le_add (mul_le_mul_of_nonneg_left
    ((dualCost_lub hk (show BddAbove (dualValues κ t.F J.top) from ⟨B, hB _ t.mem⟩)).1
      ⟨Z, hz, rfl⟩) (sub_nonneg.mpr ha'))
  apply hcost.trans
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hle.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsmall.le (by norm_num : (0 : ℝ) ≤ 2)) le_rfl))
      (div_nonneg (Nat.cast_nonneg _) hp.le)) (by positivity : (0 : ℝ) ≤ 2 * π)).trans
  apply le_of_eq
  field_simp
  ring

theorem Approximation.optima (h : Approximation κ J K) (hk : 0 < κ) (hc : 0 < c)
    (hj : ContinuousOn J.top boundary) (hb : ∀ z ∈ boundary, Dominates (J.top z) c)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2))
    {F : Sq P ℂ} (hf : F ∈ testers P) {E : ℕ → ℝ}
    (he : ∀ n, IsLUB (dualValues κ F (K n).top) (E n)) :
    Tendsto E atTop (𝓝 (dualCost κ F J.top)) := by
  obtain ⟨B, hB⟩ := strict_finite hk hc hj hb hi
  apply optimum_limit hk F hj ⟨B, hB F hf⟩ (fun n => (h.continuous n).continuousOn) h.uniform he
  intro ε hε
  let A := 4 * (outputDim P : ℝ) * (1 + ∫ x, ‖J.top (cayley κ x) - J.top 1‖^2) / c /
    (2 * π)
  have ht : Tendsto (fun n => (1 - 1 / radius n) * dualCost κ F J.top + (1 / radius n) * A)
      atTop (𝓝 (dualCost κ F J.top)) := by
    simpa using ((inv_radius_lim.const_sub 1).mul_const (dualCost κ F J.top)).add
      (inv_radius_lim.mul_const A)
  obtain ⟨m, hm⟩ := (ht.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  have hm' : 1 / radius m ≤ 1 := (div_le_one (radius_pos m)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  filter_upwards [h.upper hk hc hj hb hi (one_div_pos.mpr (radius_pos m)) hm'] with n hn
  apply lt_of_le_of_lt ((he n).2 ?_) hm
  rintro _ ⟨Z, hz, rfl⟩
  exact hn F hf Z hz

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
