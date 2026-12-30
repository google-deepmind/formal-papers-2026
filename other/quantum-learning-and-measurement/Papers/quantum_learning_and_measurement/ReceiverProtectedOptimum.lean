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

public import Papers.quantum_learning_and_measurement.ReceiverTangency
public import Papers.quantum_learning_and_measurement.ReceiverInfluence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One protected sign attains the minimum with both backgrounds removed
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

/-- `opposite` is given by `⟨-d.signal,-d.plus,-d.cross⟩`. -/
def opposite (d : Direction) : Direction := ⟨-d.signal,-d.plus,-d.cross⟩

theorem reversed_rate (w : Fit) (d : Direction) (b : Step → ℝ) :
    signal (driveAt w (opposite d)) b = -signal (driveAt w d) b := by
  rw [signal,signal,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [driveAt,responseAt,Orientation.rate,Axis.rate,opposite]
  ring

variable {w : Fit} {b : Step → ℝ}

theorem nuisance_null (hw : Window protectedFit.center protectedRadius w)
    (hm : ∀ v, fullSlope w ≤ fullSlope v) (hb : Maximizes w b)
    {d : Direction} (hd : d.signal = 0) : signal (driveAt w d) b = 0 := by
  have hx : (opposite d).signal = 0 := by simp [opposite,hd]
  have hy := nonneg_rate hw hm hb hx
  rw [reversed_rate] at hy
  exact le_antisymm (neg_nonneg.mp hy) (nonneg_rate hw hm hb hd)

theorem full_response (hw : Window protectedFit.center protectedRadius w)
    (hm : ∀ v, fullSlope w ≤ fullSlope v) (hb : Maximizes w b) (d : Direction) :
    response (driveAt w d) (lossRatios exposureLoss) b = fullSlope w * d.signal := by
  have he : signal (driveAt w d) b = signal (demand w) b * d.signal +
      signal (driveAt w (remainderDir w d)) b := by
    rw [signal,signal,signal,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [driveAt,driveAt,demand,split_panel (exposures i) w d]
    ring
  rw [nuisance_null hw hm hb (d := remainderDir w d) rfl,add_zero] at he
  rw [← hb.2,response,response,he]
  ring

theorem Maximizes.positive (hb : Maximizes w b) (hw : Window protectedFit.center protectedRadius w)
    :
    0 < fullSlope w := by
  rw [← hb.2,response]
  refine div_pos ?_ (normalizer_pos ratios_pos b)
  unfold signal
  apply Finset.sum_pos
  · exact fun i _ => mul_pos (demand_pos hw i) ((hb.stationary hw) i).1
  · exact Finset.univ_nonempty

theorem protected_attained (hw : Window protectedFit.center protectedRadius w)
    (hm : ∀ v, fullSlope w ≤ fullSlope v) : Achieves (fullSlope w) := by
  obtain ⟨b,hb,he⟩ := full_best w
  have hmz : Maximizes w b := ⟨hb,he⟩
  have hp := hmz.positive hw
  obtain ⟨Z,hZ,hlaw⟩ := one_device exposureLoss_valid hb
  let z := fun i : Step => directions w (exposures i)
  refine ⟨hp,z,Z,hZ,sign_calibration
    (fun d t => sign_prob exposureLoss_valid hZ (measured z d) t) hp ?_⟩
  intro d y
  have hy := hlaw (driveAt w d) y
  rw [full_response hw hm hmz] at hy
  exact hy

theorem protected_one :
    ∃ w, Inside protectedFit.center protectedRadius w ∧
      (∀ v, fullSlope w ≤ fullSlope v) ∧ Achieves (fullSlope w) :=
  protected_minimizer.imp fun _ h => ⟨h.1,h.2,protected_attained h.1.closed h.2⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
