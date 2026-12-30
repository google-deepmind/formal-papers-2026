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
public import Papers.quantum_learning_and_measurement.LearnBridgeScaledPower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Loss without false counts in the Gaussian experiment (S39 and S40)

Separate the recorded probability of an odd outcome from the number
of independent preparations needed for uniform calibration.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.Stationary.Lab

open Wick.Readout Bands Lines.Visible

variable {ι : Type} [Fintype ι] {M s G p ε : ℝ}

/-- The recorded odd probability lies between the background and the
background plus the attenuated band power. It equals the background if
the band is empty. -/
theorem odd_record (T : Tuning M G) (P : Spectrum ι M) (B : BinaryDevice)
    (n : ℤ) (a b : Channel ι) (q : Spoke) :
    let y := (Dark.seen B (T.event P n (a,b,true,q))).val
    B.b ≤ y ∧ y ≤ B.b + B.κ * (T.amp^2 * P.both n) ∧
    (P.both n = 0 → y = B.b) := by
  intro y
  have he : y = B.b + B.κ * T.chances P n (a,b,true,q) := rfl
  have hl : B.b ≤ y := by
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg B.contrast.le (T.event P n (a,b,true,q)).property.1)
  have hu : y ≤ B.b + B.κ * (T.amp^2 * P.both n) := by
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (T.probability_rare P n a b q)
      B.contrast.le)
  refine ⟨hl,hu,fun h => le_antisymm ?_ hl⟩
  simpa only [h,mul_zero,add_zero] using hu

private theorem comparison (s : ℝ) (he : 0 < ε) :
    price s ε ≤ fullPrice s ε 0 := by
  rw [price,fullPrice_eq _ he,zero_mul,add_zero,Real.rpow_neg he.le 2,
    Real.rpow_two,← one_div]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

variable (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 < M) (hg : 0 < G)
    (hs : 0 < s) (hp : 1 / 2 < p) (hp' : p < 1)

include hm hg hs hp hp'

/-- Zero false counts suffice. The full laboratory may use unrestricted
feedback. A two-batch fit on the four-level probe matches its order,
uniformly in the probability of registering a true one. -/
theorem zero_background :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ B : BinaryDevice, B.b = 0 →
        ∃ N : ℕ, IsLeast (costs ι M s G ε p B .unlimited) N ∧
          price s ε ≤ D * (B.κ * N) ∧
          ∃ k : ℕ, N ≤ k ∧ B.κ * k ≤ C * price s ε ∧ Fitted ι M s G ε p B 2 k := by
  obtain ⟨C,hc,hU⟩ := Dark.two_batches ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨_,D,_,hd,hL⟩ := noisy_unrestricted ι hm hg hs hp hp'
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [hU,hL,self_mem_nhdsWithin] with ε hu hl he
  obtain ⟨_,_,h⟩ := hl
  intro B hb
  obtain ⟨k,hk,hf⟩ := hu B hb
  have ht := fitted hf
  obtain ⟨N,hN,hNk⟩ := least (S := costs ι M s G ε p B .unlimited)
    (N := k) ⟨2,trivial,ht.solves⟩
  obtain ⟨j,_,hj⟩ := hN.1
  refine ⟨N,hN,?_,k,hNk,hk,ht⟩
  have hh := mul_le_mul_of_nonneg_left ((h B).2 j N hj) B.contrast.le
  rw [Dark.explicit_price _ he, BinaryDevice.ρ,hb,zero_div,mul_left_comm B.κ] at hh
  exact (comparison s he).trans hh


end QuantumLearning.Stationary.Lab
end

end Papers.quantum_learning_and_measurement
