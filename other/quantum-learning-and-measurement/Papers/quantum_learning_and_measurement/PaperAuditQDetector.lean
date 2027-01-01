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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabPrice
public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyFirst

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# False counts at the first spectral moment

The device may change as the accuracy is increased. Compare the least
preparation count in the physical laboratory, after multiplying by the
detector contrast, with the reciprocal squared accuracy.
-/

open Filter Topology Asymptotics
noncomputable section
namespace QuantumLearning.Stationary.Lab

variable (ι : Type) [Fintype ι]

/-- `firstCount` is given by `↑(sInf (costs ι M 1 G ε p B .unlimited))`. -/
def firstCount (M G p : ℝ) (B : BinaryDevice) (ε : ℝ) : ℝ :=
  ↑(sInf (costs ι M 1 G ε p B .unlimited))

theorem firstCount_nonneg (M G p : ℝ) (B : BinaryDevice) (ε : ℝ) :
    0 ≤ firstCount ι M G p B ε := Nat.cast_nonneg _

variable [Nonempty ι] {M G p : ℝ}
    (hm : 0 < M) (hg : 0 < G) (hp : 1 / 2 < p) (hp' : p < 1)

include hm hg hp hp'

theorem uniform_first_moment :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ B : BinaryDevice,
      sInf (costs ι M 1 G ε p B .unlimited) ∈ costs ι M 1 G ε p B .unlimited ∧
      (2+B.ρ/ε)/ε^2 ≤ D * (B.κ * firstCount ι M G p B ε) ∧
      B.κ * firstCount ι M G p B ε ≤ C * ((2+B.ρ/ε)/ε^2) := by
  obtain ⟨C,D,hC,hD,h⟩ := noisy_unrestricted ι hm hg zero_lt_one hp hp'
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε hε he
  obtain ⟨j,_,hu⟩ := hε
  intro B
  obtain ⟨⟨k,hk,_,hf⟩,hl⟩ := hu B
  obtain ⟨N,hN,hNk⟩ := least (S := costs ι M 1 G ε p B .unlimited) (N := k)
    ⟨j,trivial,hf⟩
  obtain ⟨r,_,hr⟩ := hN.1
  rw [firstCount,hN.csInf_eq,← Operational.first_price B he]
  refine ⟨hN.1,?_,?_⟩
  · rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hl r N hr) B.contrast.le
  · rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hNk).trans hk) B.contrast.le

theorem false_count_threshold (B : ℝ → BinaryDevice) :
    ((fun ε => (B ε).κ * firstCount ι M G p (B ε) ε) =O[𝓝[>] (0:ℝ)]
      (fun ε => (1:ℝ) / ε^2)) ↔
    ((fun ε => (B ε).ρ) =O[𝓝[>] (0:ℝ)] (fun ε => ε)) := by
  obtain ⟨C,D,hC,hD,h⟩ := uniform_first_moment ι hm hg hp hp'
  constructor
  · intro hq
    obtain ⟨A,hA⟩ := isBigO_iff.mp hq
    apply IsBigO.of_bound (D*A)
    filter_upwards [h,hA,self_mem_nhdsWithin] with ε hε ha he
    have ht : 0 < ε := he
    have hk := (B ε).contrast
    have hf := firstCount_nonneg ι M G p (B ε) ε
    rw [Real.norm_of_nonneg (mul_nonneg hk.le hf),Real.norm_of_nonneg (by positivity)] at ha
    rw [Real.norm_of_nonneg (B ε).rho_nonneg,Real.norm_of_nonneg ht.le]
    have hb := (hε (B ε)).2.1.trans (mul_le_mul_of_nonneg_left ha hD.le)
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff_of_pos_right
      (sq_pos_of_pos ht)] at hb
    exact (div_le_iff₀ ht).mp (le_trans (le_add_of_nonneg_left zero_le_two) hb)
  · intro hr
    obtain ⟨A,hA⟩ := isBigO_iff.mp hr
    apply IsBigO.of_bound (C*(2+A))
    filter_upwards [h,hA,self_mem_nhdsWithin] with ε hε ha he
    have ht : 0 < ε := he
    have hk := (B ε).contrast
    have hf := firstCount_nonneg ι M G p (B ε) ε
    rw [Real.norm_of_nonneg (B ε).rho_nonneg,Real.norm_of_nonneg ht.le] at ha
    rw [Real.norm_of_nonneg (mul_nonneg hk.le hf),Real.norm_of_nonneg (by positivity),
      mul_assoc,← mul_div_assoc,mul_one]
    exact (hε (B ε)).2.2.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add le_rfl ((div_le_iff₀ ht).mpr ha))
        (sq_nonneg _)) hC.le)

/-- A fixed detector with zero background changes the constant.
Positive background raises the first-moment exponent from two to three. -/
theorem detector_power (B : BinaryDevice) :
    firstCount ι M G p B =Θ[𝓝[>] (0:ℝ)]
      (fun ε => (1:ℝ)/ε^(if B.b = 0 then (2:ℕ) else 3)) := by
  obtain ⟨C,D,hC,hD,h⟩ := uniform_first_moment ι hm hg hp hp'
  have hk := B.contrast
  have hr := B.rho_nonneg
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 := Ioo_mem_nhdsGT zero_lt_one
  let c : ℝ := if B.b = 0 then 2 else B.ρ
  have hc : 0 < c := by
    dsimp [c]
    split
    · norm_num
    next hb => exact B.rho_pos (lt_of_le_of_ne B.lower (Ne.symm hb))
  have hb (ε : ℝ) (he : 0 < ε) (hl : ε < 1) :
      c * (1/ε^(if B.b = 0 then (2:ℕ) else 3)) ≤ (2+B.ρ/ε)/ε^2 ∧
      (2+B.ρ/ε)/ε^2 ≤ (2+B.ρ) * (1/ε^(if B.b = 0 then (2:ℕ) else 3)) := by
    by_cases h0 : B.b = 0
    · simp [c,h0,BinaryDevice.ρ,div_eq_mul_inv]
    simp only [c,ite_eq_right h0]
    constructor
    · field_simp
      linarith only [he]
    · field_simp
      linarith only [hl]
  constructor
  · apply IsBigO.of_bound (C*(2+B.ρ)/B.κ)
    filter_upwards [h,hu] with ε hε hh
    obtain ⟨he,hl⟩ := hh
    rw [Real.norm_of_nonneg (firstCount_nonneg _ _ _ _ _ _),
      Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,le_div_iff₀ hk,
      mul_comm _ B.κ,mul_assoc]
    exact (hε B).2.2.trans (mul_le_mul_of_nonneg_left (hb ε he hl).2 hC.le)
  · apply IsBigO.of_bound (D*B.κ/c)
    filter_upwards [h,hu] with ε hε hh
    obtain ⟨he,hl⟩ := hh
    rw [Real.norm_of_nonneg (firstCount_nonneg _ _ _ _ _ _),
      Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,le_div_iff₀ hc,
      mul_comm _ c,mul_assoc]
    exact (hb ε he hl).1.trans (hε B).2.1

/-- At the first moment one batch cannot match the two-batch cost,
even with an ideal binary detector and any fixed multiplicative slack. -/
theorem one_batch_gap (A : ℝ) (ha : 0 < A) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ k : ℕ,
      Fitted ι M 1 G ε p Operational.clean 2 k ∧
      ∀ n ∈ costs ι M 1 G ε p Operational.clean (.finite 0), A*k < n := by
  obtain ⟨C,_,_,_,h⟩ := ideal_minimax ι hm hg zero_lt_one hp hp'
  filter_upwards [h, Operational.two_necessary ι hm hg hp hp' (A*C+1),
    self_mem_nhdsWithin] with ε hε hl he
  have ht : 0 < ε := he
  obtain ⟨k,hk,hf,_⟩ := hε.1
  refine ⟨k,hf,?_⟩
  rintro n ⟨j,hj,hn⟩
  have hu := hl Operational.clean n (hn.extend (show j ≤ 1 from hj)).accurate
  change (A*C+1)/ε^2 ≤ 1 * (n:ℝ) at hu
  rw [one_mul] at hu
  have heq : Bands.price 1 ε = 1/ε^2 := by
    rw [Bands.price,div_one,show (1:ℝ)+1 = 2 by norm_num,Real.rpow_neg ht.le,
      Real.rpow_two,one_div,max_self]
  rw [heq] at hk
  refine (mul_le_mul_of_nonneg_left hk ha.le).trans_lt (lt_of_lt_of_le ?_ hu)
  rw [← mul_assoc,← mul_div_assoc,mul_one]
  exact div_lt_div_of_pos_right (lt_add_one _) (sq_pos_of_pos ht)

end QuantumLearning.Stationary.Lab
end

end Papers.quantum_learning_and_measurement
