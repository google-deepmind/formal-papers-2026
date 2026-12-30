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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Why the unknown-sign bound in S42 assumes affine coupling

Here the background is known. A hypothetical Hamiltonian that responds
to the length of each two-component sample respects the same per-pulse
difference bound. It can achieve the known-sign optimum for both signs.
It is outside the tidal interaction in S42.
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Magnitude

open scoped Real
variable {ι : Type*} [Fintype ι]

/-- Each pulse depends only on its current sample. -/
theorem local_bound {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (z v : ℂ) :
    |w*‖z‖ - w*‖v‖| ≤ ‖z-v‖ := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (abs_norm_sub_norm_le z v)

/-- These pulses realize an admissible run under the difference bound. -/
theorem magnitude_train {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Run (Tape ι) Qubit (fun x => rotated (w*‖x‖)) (fun x y => ‖x-y‖) := by
  have h := train (fun i (x : Tape ι) => w*‖x i‖) Finset.univ
  have hsum (x : Tape ι) : ∑ i, w*‖x i‖ = w*‖x‖ := by
    rw [PiLp.norm_eq_of_L1,Finset.mul_sum]
  simp only [hsum] at h
  refine Run.relax (fun x y => ?_) h
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum (fun i _ => local_bound hw hw' (x i) (y i))

/-- At all intermediate angles, this admissible run beats the affine
unknown-sign optimum. It achieves the known-sign value separately
under both signs of the incident waveform. -/
theorem both_directions (e : Tape ι)
    (h0 : 0 < separation e ⊥) (h1 : separation e ⊥ < π / 2) :
    signOdds e ⊥ < odds e ⊥ ∧
    ∃ (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) (M : Readout Bool),
      let R := experiment (magnitude_train (ι := ι) hw hw') (implement M)
      ¬ apparatus.{0} R ∧
      ∀ x ∈ (⊥ : Submodule ℝ (Tape ι)),
        randomSign R e x = odds e ⊥ ∧ eitherSign R e x = odds e ⊥ := by
  have hgap : signOdds e ⊥ < odds e ⊥ := by
    have hc := Real.cos_pos_of_mem_Ioo
      (show separation e ⊥ ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],h1⟩)
    have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    have hs' : Real.sin (separation e ⊥) < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (separation e ⊥)]
    unfold signOdds odds
    nlinarith
  obtain ⟨L,_,he⟩ := choose_phase e ⊥
  have hl := L.bound e
  rw [he,abs_of_pos h0] at hl
  have hpos := h0.trans_le hl
  let w := separation e ⊥ / ‖e‖
  have hw : 0 ≤ w := (div_pos h0 hpos).le
  have hw' : w ≤ 1 := (div_le_one hpos).mpr hl
  have hwE : w*‖e‖ = separation e ⊥ := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨hv,ha⟩ := exact_pair h0.le h1.le
  obtain ⟨M,hm,hme⟩ := realize hv.1 hv.2 ha.le h0.le h1.le
  let R := experiment (magnitude_train (ι := ι) hw hw') (implement M)
  have hR (x : Tape ι) : R.law x = prob M (w*‖x‖) := implemented M _
  have hr (x : Tape ι) (hx : x ∈ (⊥ : Submodule ℝ (Tape ι))) :
      randomSign R e x = odds e ⊥ ∧ eitherSign R e x = odds e ⊥ := by
    rw [Submodule.mem_bot] at hx
    subst x
    simp [randomSign,eitherSign,averageSuccess,hR,hm,hme,hwE,binary,odds]
  refine ⟨hgap,w,hw,hw',M,?_,hr⟩
  intro h
  exact hgap.not_ge (random_upper h (fun x hx => (hr x hx).1.ge))


end QuantumLearning.Receiver.Decision.Magnitude
end

end Papers.quantum_learning_and_measurement
