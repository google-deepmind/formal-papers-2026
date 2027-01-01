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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! The ideal and noisy experiments have the same accuracy, two field labels,
success threshold 3/4 and two batches. Both require at least one preparation. -/

open Filter Topology

noncomputable section
namespace QuantumLearning.PaperWitness.Detector

open Stationary Stationary.Lab Stationary.Lines.Visible


/-- `noisy` has type `BinaryDevice` in the companion construction. -/
def noisy : BinaryDevice :=
  ⟨1/2,1/8,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem contrast : noisy.κ = 1/2 ∧ noisy.ρ = 1/4 := by
  norm_num [noisy,BinaryDevice.ρ]

theorem price {ε : ℝ} (he : 0 < ε) (hu : ε < 1 / 100) :
    0 < darkPrice 1 ε noisy.ρ 2 := by
  have h : 1 ≤ Bands.extent 1 ε := by
    rw [Bands.extent, inv_one, Real.rpow_neg he.le, Real.rpow_one, one_le_inv₀ he]
    linarith
  have ho := overhead_nonneg noisy.rho_nonneg he.le h 2
  have hL := zero_lt_one.trans_le h
  rw [darkPrice, fixedBonus, ite_eq_right (by norm_num)]
  positivity

theorem two_batches :
    ∃ (ε : ℝ) (n k : ℕ), 0 < ε ∧ ε < 1/100 ∧ 0 < n ∧ 0 < k ∧
      Fitted Bool 2 1 1 ε (3/4) Operational.clean 2 n ∧
      Ideal Bool 2 1 1 ε (3/4) 2 n ∧
      Fitted Bool 2 1 1 ε (3/4) noisy 2 k ∧ Solves Bool 2 1 1 ε (3/4) noisy 2 k := by
  have hm : 0 < (2:ℝ) := by norm_num
  have hg : 0 < (1:ℝ) := by norm_num
  have hp : (1:ℝ)/2 < 3/4 := by norm_num
  have hu : (3:ℝ)/4 < 1 := by norm_num
  obtain ⟨_,_,_,_,hi⟩ := Lab.ideal_minimax Bool hm hg hg hp hu
  obtain ⟨_,_,_,_,hd⟩ := Lab.noisy_minimax Bool hm hg hg hp hu
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1/100 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε,⟨he,hb⟩,⟨⟨n,_,hfn,hn⟩,hl⟩,dd⟩ := (hh.and (hi.and hd)).exists
  obtain ⟨⟨k,_,hfk,hk⟩,hl'⟩ := dd noisy 1
  refine ⟨ε,n,k,he,hb,?_,?_,hfn,hn,hfk,hk⟩
  · by_contra! h
    have q := hl 2 n hn
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at q
    exact (Bands.price_pos 1 he).not_ge q
  by_contra! h
  have q := hl' k hk
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero,mul_zero] at q
  exact (price he hb).not_ge q


end QuantumLearning.PaperWitness.Detector
end

end Papers.quantum_learning_and_measurement
