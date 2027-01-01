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

public import Papers.quantum_learning_and_measurement.PulseRegular

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Probability-preserving rational approximation with integrable cost error

Approximate the weighted residuals from above and subtract the total excess
in proportion to the reference law. This preserves both normalization and
nonnegativity for outcomes with zero reference probability.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Real

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {q : ℝ → ι → ℝ}

lemma rational_majorants (f : ι → ℝ → ℝ) (hc : ∀ j, Continuous (f j))
    (ht : ∀ j, Tendsto (f j) (cocompact ℝ) (𝓝 0)) (hz : ∀ x, ∑ j, f j x = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ι → ℝ → ℝ, (∀ j, Continuous (g j)) ∧ (∀ j, RationalLine (g j)) ∧
      (∀ x j, 0 ≤ g j x - f j x) ∧ (∀ x, ∑ j, g j x ≤ δ) ∧
      (∀ x j, g j x - f j x ≤ ∑ i, g i x) := by
  let d := δ / (2 * ((Fintype.card ι : ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  choose u hu hv hw using fun j => rational_approximation (f j) (hc j) (ht j) hd
  let g := fun j x => u j x + d
  have he (x j) : 0 ≤ g j x - f j x := by
    unfold g
    linarith only [(abs_lt.mp (hw j x)).1]
  have hz' (x) : ∑ j, g j x = ∑ j, (g j x - f j x) := by
    rw [Finset.sum_sub_distrib, hz, sub_zero]
  refine ⟨g, fun j => (hu j).add continuous_const,
    fun j => (hv j).add (RationalLine.const _), he, ?_, ?_⟩
  · intro x
    rw [hz']
    have hb (j) : g j x - f j x ≤ 2 * d := by
      unfold g
      linarith only [(abs_lt.mp (hw j x)).2]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hb j)).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    have hd' : 2 * ((Fintype.card ι : ℝ) + 1) * d = δ := by unfold d; field_simp
    linarith
  · intro x j
    rw [hz']
    exact Finset.single_le_sum (fun i _ => he x i) (Finset.mem_univ j)

/-- Deviation at x has magnitude bounded by δ/(1+x²), with a stronger
one-sided estimate proportional to p on the side that can increase cost. -/
lemma weighted_approximation (hp : IsLaw p) (hq : ∀ x, IsLaw (q x))
    (hc : ∀ j, Continuous (fun x => q x j)) (ht : ∀ᶠ x in cocompact ℝ, q x = p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℝ → ι → ℝ, (∀ j, Continuous (fun x => v x j)) ∧
      (∀ j, RationalLine (fun x => v x j)) ∧ (∀ x, ∑ j, v x j = 1) ∧
      (∀ x j, q x j - v x j ≤ δ * weight x * p j) ∧
      (∀ x j, |v x j - q x j| ≤ δ * weight x) := by
  let f := fun j x => (q x j - p j) * (1 + x ^ 2)
  have hf (j) : Continuous (f j) := ((hc j).sub continuous_const).mul
    (continuous_const.add (continuous_id'.pow 2))
  have ht' (j) : Tendsto (f j) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with x hx
    simp [f, hx]
  have hz (x) : ∑ j, f j x = 0 := by
    simp only [f, ← Finset.sum_mul, Finset.sum_sub_distrib, (hq x).2, hp.2, sub_self, zero_mul]
  obtain ⟨g, hg, hg', hl, hu, hs⟩ := rational_majorants f hf ht' hz hδ
  let s := fun x => ∑ j, g j x
  have hsc : Continuous s := continuous_finsetSum _ fun j _ => hg j
  have hsr : RationalLine s := RationalLine.sum _ g hg'
  let v := fun x j => p j + weight x * (g j x - p j * s x)
  have he (x j) : v x j - q x j =
      weight x * (g j x - f j x) - weight x * s x * p j := by
    have hw : weight x * f j x = q x j - p j := by unfold weight f; field_simp
    unfold v
    linarith only [hw]
  have hlo (x j) : q x j - v x j ≤ δ * weight x * p j := by
    have h1 := mul_nonneg (weight_pos x).le (hl x j)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hu x) (weight_pos x).le) (hp.1 j)
    change weight x * s x * p j ≤ _ at h2
    linarith only [he x j, h1, h2]
  refine ⟨v, ?_, ?_, ?_, hlo, ?_⟩
  · intro j
    exact continuous_const.add (weight_continuous.mul ((hg j).sub (continuous_const.mul hsc)))
  · intro j
    exact (RationalLine.const _).add
      (RationalLine.weight_mem.mul ((hg' j).sub ((RationalLine.const _).mul hsr)))
  · intro x
    simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp.2, s, one_mul, sub_self, mul_zero, add_zero]
  · intro x j
    rw [abs_sub_le_iff]
    constructor
    · have hs0 : 0 ≤ s x := (hl x j).trans (hs x j)
      rw [he]
      refine (sub_le_self _ (mul_nonneg (mul_nonneg (weight_pos x).le hs0) (hp.1 j))).trans ?_
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left ((hs x j).trans (hu x)) (weight_pos x).le
    · exact (hlo x j).trans (mul_le_of_le_one_right
        (mul_nonneg hδ.le (weight_pos x).le) (hp.le_one j))

theorem approximate_regular (hp : IsLaw p) (hq : ∀ x, IsLaw (q x))
    (hc : ∀ j, Continuous (fun x => q x j)) (ht : ∀ᶠ x in cocompact ℝ, q x = p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hfloor : ∀ x j, t * p j ≤ q x j) :
    ∃ v : ℝ → ι → ℝ, (∀ x, IsLaw (v x)) ∧ (∀ j, Continuous (fun x => v x j)) ∧
      Synthesized p v ∧ (∀ x j, |v x j - q x j| ≤ t) ∧
      (∀ x j, 0 < p j → 0 < v x j) ∧
      (∀ x, relativeEntropy p (v x) ≤ relativeEntropy p (q x) + t * weight x) := by
  let δ := t * t / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ t / 2 := by unfold δ; nlinarith
  obtain ⟨v, hv, hr, hs, hl, he⟩ := weighted_approximation hp hq hc ht hδ
  have hδw (x) : δ * weight x ≤ t / 2 :=
    (mul_le_of_le_one_right hδ.le (weight_le_one x)).trans hd1
  have hfloor' (x j) : t / 2 * p j ≤ v x j := by
    linarith only [hl x j, hfloor x j, mul_le_mul_of_nonneg_right (hδw x) (hp.1 j)]
  have hv' (x) : IsLaw (v x) :=
    ⟨fun j => (mul_nonneg (by positivity) (hp.1 j)).trans (hfloor' x j), hs x⟩
  have hvpos (x j) (hj : 0 < p j) : 0 < v x j :=
    (mul_pos (by positivity) hj).trans_le (hfloor' x j)
  refine ⟨v, hv', hv, rational_line_synthesis hv' ?_ hr,
    fun x j => (he x j).trans ((hδw x).trans (by linarith)), hvpos, ?_⟩
  · intro j
    have ht' : Tendsto (fun x => q x j) atTop (𝓝 (p j)) :=
      tendsto_const_nhds.congr' ((ht.filter_mono atTop_le_cocompact).mono fun x hx => by
        simp [hx])
    have hw : Tendsto (fun x => δ * weight x) atTop (𝓝 0) := by
      simpa only [mul_zero] using (weight_limit.mono_left atTop_le_cocompact).const_mul δ
    have h1 := ht'.sub hw
    have h2 := ht'.add hw
    rw [sub_zero] at h1
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 ?_ ?_
    · intro x
      exact sub_le_comm.mp (abs_sub_le_iff.mp (he x j)).2
    · intro x
      linarith only [(abs_sub_le_iff.mp (he x j)).1]
  · intro x
    refine entropy_perturb hp (fun j hj => (mul_pos ht0 hj).trans_le (hfloor x j))
      (hvpos x) ?_
    intro j
    refine (hl x j).trans ?_
    calc
      _ = t * weight x * (t / 2 * p j) := by unfold δ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor' x j) (mul_nonneg ht0.le (weight_pos x).le)

/-- Uniform control and an integrable pointwise upper bound on the entropy
error. The target can have infinite cost. -/
theorem approximate_law (hp : IsLaw p) (hq : ∀ x, IsLaw (q x))
    (hc : ∀ j, Continuous (fun x => q x j))
    (ht : ∀ j, Tendsto (fun x => q x j) (cocompact ℝ) (𝓝 (p j)))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ v : ℝ → ι → ℝ, (∀ x, IsLaw (v x)) ∧ (∀ j, Continuous (fun x => v x j)) ∧
      Synthesized p v ∧ (∀ x j, |v x j - q x j| ≤ 2 * t) ∧
      (∀ x j, 0 < p j → 0 < v x j) ∧
      (∀ x, (∀ j, 0 < p j → 0 < q x j) →
        relativeEntropy p (v x) ≤ relativeEntropy p (q x) + t * weight x) := by
  obtain ⟨u, hu, hc', ht', hfloor, he, hcost⟩ := regularize hp hq hc ht ht0 ht1
  obtain ⟨v, hv, hc'', hs, he', hpos, hcost'⟩ :=
    approximate_regular hp hu hc' ht' ht0 ht1 hfloor
  refine ⟨v, hv, hc'', hs, ?_, hpos, fun x hx =>
    (hcost' x).trans (add_le_add_left (hcost x hx) _)⟩
  intro x j
  refine (abs_sub_le (v x j) (u x j) (q x j)).trans ?_
  rw [two_mul]
  exact add_le_add (he' x j) (he x j)

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
