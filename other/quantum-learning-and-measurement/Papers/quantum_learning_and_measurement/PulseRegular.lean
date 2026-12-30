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

public import Papers.quantum_learning_and_measurement.PulseApprox

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Regularizing a continuous finite law

A cutoff on a compact part of the frequency axis keeps the reference law
exact outside a larger compact set. Mixing with the reference gives a
positive floor only on reference-supported outcomes. Concavity of log
controls the divergence pointwise.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Filter Topology Real

variable {ι : Type*} [Fintype ι] {p r v : ι → ℝ}

lemma IsLaw.le_one (hp : IsLaw p) (j : ι) : p j ≤ 1 :=
  (Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)).trans hp.2.le

/-- `blend` is given by `s * r j + (1 - s) * p j`. -/
def blend (s : ℝ) (p r : ι → ℝ) (j : ι) : ℝ := s * r j + (1 - s) * p j

lemma blend_law {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : IsLaw p) (hr : IsLaw r) :
    IsLaw (blend s p r) := by
  constructor
  · exact fun j => add_nonneg (mul_nonneg hs (hr.1 j))
      (mul_nonneg (sub_nonneg.mpr hs') (hp.1 j))
  · simp only [blend, Finset.sum_add_distrib, ← Finset.mul_sum, hr.2, hp.2]
    ring

lemma blend_entropy {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hp : IsLaw p) (hr : IsLaw r) (h : ∀ j, 0 < p j → 0 < r j) :
    relativeEntropy p (blend s p r) ≤ relativeEntropy p r := by
  refine le_trans (b := s * relativeEntropy p r) ?_
    (mul_le_of_le_one_left (relativeEntropy_nonneg hp hr h) hs'.le)
  rw [relativeEntropy, relativeEntropy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases (hp.1 j).eq_or_lt with hj | hj
  · simp [← hj]
  have hk := h j hj
  have hv : 0 < blend s p r j := add_pos_of_nonneg_of_pos
    (mul_nonneg hs hk.le) (mul_pos (sub_pos.mpr hs') hj)
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 hk hj hs (sub_nonneg.mpr hs'.le)
    (by ring : s + (1 - s) = 1)
  simp only [smul_eq_mul] at hl
  rw [Real.log_div hj.ne' hv.ne', Real.log_div hj.ne' hk.ne', blend]
  linarith only [mul_le_mul_of_nonneg_left hl hj.le]

lemma entropy_perturb {d : ℝ} (hp : IsLaw p) (hr : ∀ j, 0 < p j → 0 < r j)
    (hv : ∀ j, 0 < p j → 0 < v j) (he : ∀ j, r j - v j ≤ d * v j) :
    relativeEntropy p v ≤ relativeEntropy p r + d := by
  have h (j : ι) : p j * log (p j / v j) ≤ p j * log (p j / r j) + p j * d := by
    rcases (hp.1 j).eq_or_lt with hj | hj
    · simp [← hj]
    have hk := hr j hj
    have hu := hv j hj
    have hq : r j / v j ≤ d + 1 := by
      rw [div_le_iff₀ hu]
      linarith only [he j]
    have he' := (Real.log_le_sub_one_of_pos (div_pos hk hu)).trans
      (sub_le_iff_le_add.mpr hq)
    rw [Real.log_div hk.ne' hu.ne'] at he'
    rw [Real.log_div hj.ne' hu.ne', Real.log_div hj.ne' hk.ne']
    linarith only [mul_le_mul_of_nonneg_left he' hj.le]
  have he' := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rwa [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul] at he'

variable {q : ℝ → ι → ℝ}

/-- Regularization leaves the original cost as an upper bound at every
frequency with finite divergence. -/
theorem regularize (hp : IsLaw p) (hq : ∀ x, IsLaw (q x))
    (hc : ∀ j, Continuous (fun x => q x j))
    (ht : ∀ j, Tendsto (fun x => q x j) (cocompact ℝ) (𝓝 (p j)))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ u : ℝ → ι → ℝ, (∀ x, IsLaw (u x)) ∧ (∀ j, Continuous (fun x => u x j)) ∧
      (∀ᶠ x in cocompact ℝ, u x = p) ∧ (∀ x j, t * p j ≤ u x j) ∧
      (∀ x j, |u x j - q x j| ≤ t) ∧
      (∀ x, (∀ j, 0 < p j → 0 < q x j) → relativeEntropy p (u x) ≤ relativeEntropy p (q x)) := by
  have htail : ∀ᶠ x in cocompact ℝ, ∀ j, |q x j - p j| < t := by
    apply eventually_all.mpr
    intro j
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (ht j) t ht0
  obtain ⟨K, hK, hk⟩ := mem_cocompact.mp htail
  obtain ⟨f, hKf, hf, _, h01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
  let s := fun x => (1 - t) * f x
  have hs (x) : 0 ≤ s x := mul_nonneg (sub_nonneg.mpr ht1) (h01 x).1
  have hs' (x) : s x ≤ 1 - t := mul_le_of_le_one_right (sub_nonneg.mpr ht1) (h01 x).2
  have hs1 (x) : s x < 1 := (hs' x).trans_lt (sub_lt_self _ ht0)
  refine ⟨fun x => blend (s x) p (q x), fun x => blend_law (hs x) (hs1 x).le hp (hq x),
    ?_, ?_, ?_, ?_, fun x h => blend_entropy (hs x) (hs1 x) hp (hq x) h⟩
  · intro j
    have hcs : Continuous s := continuous_const.mul f.continuous
    exact (hcs.mul (hc j)).add ((continuous_const.sub hcs).mul continuous_const)
  · filter_upwards [hf.compl_mem_cocompact] with x hx
    funext j
    simp [blend, s, image_eq_zero_of_notMem_tsupport hx]
  · intro x j
    refine le_add_of_nonneg_of_le (mul_nonneg (hs x) ((hq x).1 j)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hs' x]) (hp.1 j)
  · intro x j
    change |blend (s x) p (q x) j - q x j| ≤ t
    rw [show blend (s x) p (q x) j - q x j = (1 - s x) * (p j - q x j) by
      rw [blend]; ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hs1 x).le)]
    by_cases hx : x ∈ K
    · have hfx : f x = 1 := hKf hx
      have hu : |p j - q x j| ≤ 1 := by
        rw [abs_sub_le_iff]
        constructor <;> linarith only [hp.1 j, (hq x).1 j, hp.le_one j, (hq x).le_one j]
      rw [show 1 - s x = t by unfold s; rw [hfx]; ring]
      exact mul_le_of_le_one_right ht0.le hu
    · have hq' : |q x j - p j| < t := hk hx j
      rw [abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hs x))).trans hq'.le

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
