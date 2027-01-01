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

public import Papers.quantum_learning_and_measurement.ResetBridgeKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact cost of splitting a finite difference

Scale every one-copy score into the information polar.  Taking the
supremum proves the split bound with the article's constants.  The
statement includes the kernel condition needed at singular processes.
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n Ω : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype Ω]
variable {V : Submodule ℝ (Mat n)} {C D E : Mat n} {H : Ω → Mat n}
variable {a b : ℝ} {M : ℕ}

lemma score_pair (p d scale : ℝ) :
    (scale * (d / p))^2 * p = scale^2 * (d^2 / p) ∧
    scale * (d / p) * d = scale * (d^2 / p) := by
  by_cases hp : p = 0
  · simp [hp]
  constructor <;> field_simp

omit [Nonempty n] [DecidableEq n] in
lemma reported_score (H : Ω → Mat n) (C E : Mat n) (scale : ℝ) :
    let f := fun i => scale * (rp (H i) E / rp (H i) C)
    rp C (second H f) = scale^2 * oneFisher H C E ∧
    rp E (moment H f) = scale * oneFisher H C E := by
  dsimp only
  rw [second,moment,moment,rp_sum,rp_sum,oneFisher,Finset.mul_sum,Finset.mul_sum]
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [rp_smul,rp_comm C]
    exact (score_pair _ _ _).1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [rp_smul,rp_comm E]
    exact (score_pair _ _ _).2

omit [Nonempty n] in
theorem score_test (hc : C.PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (ht : tester V (∑ i, H i)) (E : Mat n) (a : ℝ) :
    ∃ K ∈ infoBall V C a, K.IsHermitian ∧ rp E K = a * Real.sqrt (oneFisher H C E) := by
  let j := oneFisher H C E
  let s := Real.sqrt j
  have hj : 0 ≤ j := oneFisher_nonneg hH hc E
  have hs : s^2 = j := Real.sq_sqrt hj
  let u := a / s
  have hu : u^2 * j ≤ a^2 ∧ u * j = a*s := by
    rw [← hs]
    by_cases h : s = 0
    · simp [h,sq_nonneg]
    unfold u
    constructor
    · rw [← mul_pow,div_mul_cancel₀ _ h]
    · field_simp
  let f := fun i => u * (rp (H i) E / rp (H i) C)
  have hp := reported_sum hH f
  obtain ⟨h₁,h₂⟩ := reported_score H C E u
  exact ⟨moment H f,⟨_,_,ht,hp,h₁.trans_le hu.1⟩,(moment_swap hp).1,h₂.trans hu.2⟩

theorem polar_info (hv : traceless V) (hc : C.PosSemidef) (ha : 0 < a)
    (hs : ∀ K ∈ infoBall V C a, K.IsHermitian → rp E K ≤ b) :
    a * Real.sqrt (jOne V C E) ≤ b := by
  have hb : 0 ≤ b := by
    simpa only [rp_zero] using hs 0 (info_zero hv _ _) (by simp [Matrix.IsHermitian])
  rw [mul_comm,← le_div_iff₀ ha,Real.sqrt_le_iff]
  refine ⟨by positivity,csSup_le (oneValues_nonempty hv _ _) ?_⟩
  rintro _ ⟨m,G,hG,hT,rfl⟩
  obtain ⟨K,hk,hkh,he⟩ := score_test hc hG hT E a
  have h := hs K hk hkh
  rw [he,mul_comm,← le_div_iff₀ ha] at h
  exact (Real.sqrt_le_iff.mp h).2

theorem finite_split (hv : traceless V) (hc : C.PosSemidef)
    (hd : D.IsHermitian) (hm : 0 < M) :
    ∃ E R : Mat n, E.IsHermitian ∧ R.IsHermitian ∧ D = E+R ∧ respects C E ∧
      infoWeight * Real.sqrt M * Real.sqrt (jOne V C E) +
        defectWeight * M * support V R ≤ 109/20 * reportValue V C D M := by
  obtain ⟨E,R,hE,hR,hD,h⟩ := polar_decomposition hv hc hd hm
  have hs := fun K hk hh => le_sub_iff_add_le.mpr (h K hk hh)
  exact ⟨E,R,hE,hR,hD,polar_kernel hv hE hs,
    le_sub_iff_add_le.mp (polar_info hv hc (infoScale_pos hm) hs)⟩

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
