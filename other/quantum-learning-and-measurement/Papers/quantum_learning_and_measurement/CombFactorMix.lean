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

public import Papers.quantum_learning_and_measurement.CombFactorStrict

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Removing strict positivity

Mix with the fully depolarizing deterministic strategy. Convexity of the
fixed-trial bound gives upper semicontinuity along these mixtures.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology

variable {P : List Port} {κ : ℝ} {J : Response P} {K : ℕ → Response P}

theorem depolarizing_continuous (P : List Port) :
    ContinuousOn (depolarizing P).top boundary := by
  simp_rw [show (depolarizing P).top = fun z : ℂ =>
    (outputDim P : ℂ)⁻¹ • (1 : Sq P ℂ) from funext (depolarizing_top P)]
  exact continuousOn_const

theorem depolarizing_real (P : List Port) (z : ℂ) :
    (depolarizing P).top z = (outputDim P : ℝ)⁻¹ • (1 : Sq P ℂ) := by
  rw [depolarizing_top, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

theorem depolarizing_score (hk : 0 < κ) (ho : outputDim P ≠ 0)
    {F : Sq P ℂ} (hf : F ∈ testers P) {Z : ℝ → Sq P ℂ} (hz : Admissible Z) :
    score κ F (depolarizing P).top Z ≤ 0 := by
  obtain ⟨_, t, rfl⟩ := hf
  have hc := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ho) : 0 < (outputDim P : ℝ))
  have hb : ∀ z ∈ boundary, Dominates ((depolarizing P).top z) (outputDim P : ℝ)⁻¹ := by
    intro z _
    rw [Dominates, depolarizing_real, sub_self]
    exact PosSemidef.zero
  have ht := score_positive_bound hk hc t.wires (depolarizing_continuous P) hb
    (by simp [depolarizing_top]) hz
  simpa [depolarizing_top, Tester.F] using ht

/-- Fields of `Regularization` for removing strict positivity: `causal`, `eqTop`. -/
structure Regularization (J : Response P) (K : ℕ → Response P) : Prop where
  /-- `Regularization.causal` has type `∀ n, (K n).Causal`. -/
  causal : ∀ n, (K n).Causal
  /-- `Regularization.eqTop` has type `∀ n, (K n).top = (1 - 1 / radius n) • J.top +`. -/
  eqTop : ∀ n, (K n).top = (1 - 1 / radius n) • J.top +
    (1 / radius n) • (depolarizing P).top

theorem regularize (ho : outputDim P ≠ 0) (h : J.Causal) : ∃ K, Regularization J K := by
  choose K hc he using fun n =>
    Response.affine h (depolarizing_causal P ho) h (fun _ => 1 / radius n)
  refine ⟨K, hc, fun n => ?_⟩
  rw [he n]
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, sub_smul, one_smul]
  abel

theorem fraction_le_one (n : ℕ) : 1 / radius n ≤ 1 :=
  (div_le_one (radius_pos n)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem Regularization.continuous (h : Regularization J K)
    (hj : ContinuousOn J.top boundary) (n : ℕ) :
    ContinuousOn (K n).top boundary := by
  rw [h.eqTop n]
  exact (hj.const_smul _).add ((depolarizing_continuous P).const_smul _)

theorem Regularization.dominates (h : Regularization J K)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) (n : ℕ) (z : ℂ) (hz : z ∈ boundary) :
    Dominates ((K n).top z) (1 / radius n * (outputDim P : ℝ)⁻¹) := by
  rw [h.eqTop, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, depolarizing_real, Dominates,
    smul_smul, add_sub_cancel_right]
  exact (hs z hz).smul (sub_nonneg.mpr (fraction_le_one n))

theorem Regularization.integrable (h : Regularization J K)
    (hi : Integrable (fun x => ‖J.top (cayley κ x) - J.top 1‖ ^ 2)) (n : ℕ) :
    Integrable (fun x => ‖(K n).top (cayley κ x) - (K n).top 1‖^2) := by
  simp only [h.eqTop n, Pi.add_apply, Pi.smul_apply, depolarizing_top, add_sub_add_right_eq_sub,
    ← smul_sub, norm_smul, mul_pow]
  exact hi.const_mul _

theorem Regularization.uniform (h : Regularization J K) (hj : ContinuousOn J.top boundary) :
    TendstoUniformlyOn (fun n => (K n).top) J.top atTop boundary := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    ((depolarizing_continuous P).sub hj)
  have ht : Tendsto (fun n => 1 / radius n * C) atTop (𝓝 0) := by
    simpa using inv_radius_lim.mul_const C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro z hz
  have he : (K n).top z - J.top z = (1 / radius n) • ((depolarizing P).top z - J.top z) := by
    rw [h.eqTop, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_sub, sub_smul, one_smul]
    abel
  have hp := (one_div_pos.mpr (radius_pos n)).le
  rw [dist_eq_norm', he, norm_smul, Real.norm_of_nonneg hp]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC z hz) hp) hn

theorem Regularization.upper (h : Regularization J K) (hk : 0 < κ) (ho : outputDim P ≠ 0)
    (hj : ContinuousOn J.top boundary) {F : Sq P ℂ} (hf : F ∈ testers P)
    (hb : BddAbove (dualValues κ F J.top)) (n : ℕ) :
    dualCost κ F J.top ∈ upperBounds (dualValues κ F (K n).top) := by
  rintro _ ⟨Z, hz, rfl⟩
  rw [h.eqTop n, score_mix hk hz F hj (depolarizing_continuous P)]
  have hl := dualCost_lub hk hb
  have ht := (one_div_pos.mpr (radius_pos n)).le
  apply (add_le_add (mul_le_mul_of_nonneg_left (hl.1 ⟨Z, hz, rfl⟩)
    (sub_nonneg.mpr (fraction_le_one n)))
    (mul_le_mul_of_nonneg_left (depolarizing_score hk ho hf hz) ht)).trans
  rw [mul_zero, add_zero, sub_mul, one_mul]
  exact sub_le_self _ (mul_nonneg ht (hl.1 (zero_mem_dual hk F J.top)))

theorem Regularization.optima (h : Regularization J K) (hk : 0 < κ) (ho : outputDim P ≠ 0)
    (hj : ContinuousOn J.top boundary) {F : Sq P ℂ} (hf : F ∈ testers P)
    (hb : BddAbove (dualValues κ F J.top)) :
    Tendsto (fun n => dualCost κ F (K n).top) atTop (𝓝 (dualCost κ F J.top)) := by
  have hl (n : ℕ) := dualCost_lub hk
    (show BddAbove (dualValues κ F (K n).top) from ⟨_, h.upper hk ho hj hf hb n⟩)
  apply optimum_limit hk F hj hb (h.continuous hj) (h.uniform hj) hl
  intro ε hε
  exact Eventually.of_forall fun n =>
    lt_of_le_of_lt ((hl n).2 (h.upper hk ho hj hf hb n)) (lt_add_of_pos_right _ hε)

theorem Regularization.realize_each (h : Regularization J K) (fr : MatrixFejerRiesz)
    (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hj : ContinuousOn J.top boundary) (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : ∀ F ∈ testers P, BddAbove (dualValues κ F J.top)) (n : ℕ) :
    ∃ d, Realization κ (K n) d := by
  have hi := finite_cost_L2 hk ha hj (fun z hz => (hs z hz).isHermitian) hb
  simp_rw [← frob_hsSq] at hi
  have hc := mul_pos (one_div_pos.mpr (radius_pos n))
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ho) : 0 < (outputDim P : ℝ)))
  exact strict_realization fr hk ha ho (h.causal n) hc (h.continuous hj n)
    (h.dominates hs n) (h.integrable hi n)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
