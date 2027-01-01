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

public import Papers.quantum_learning_and_measurement.ReceiverVariation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Continuity and attainment of the minimum for a protected coherence
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

theorem joint_response : Continuous (fun p : Fit × (Step → ℝ) =>
    response (demand p.1) (lossRatios exposureLoss) p.2) := by
  have hs : Continuous (fun p : Fit × (Step → ℝ) => signal (demand p.1) p.2) := by
    apply continuous_finsetSum
    exact fun i _ => ((continuous_panel (exposures i)).comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)
  have hn : Continuous (normalizer (lossRatios exposureLoss)) := by
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_const.add (continuous_const.mul ((continuous_apply i).pow 2))).sqrt
  exact hs.div (hn.comp continuous_snd) fun p => (normalizer_pos ratios_pos p.2).ne'

theorem continuous_full : Continuous fullSlope :=
  (cube_compact Step).continuous_sSup
    (f := fun w => response (demand w) (lossRatios exposureLoss)) joint_response

theorem vectorize {α : Type} {ds : List α} {n : ℕ} (he : ds.length = n) :
    ∃ a : Fin n → α, List.ofFn a = ds := by
  subst n
  exact ⟨ds.get,List.ofFn_get _⟩

theorem guard_center : fullPrice protectedFit.center ≤ protectedCeiling := by
  obtain ⟨d,hd⟩ := vectorize distances_size
  obtain ⟨b,hb,he⟩ := full_best protectedFit.center
  have hc : Covers protectedFit (List.ofFn exposures) (List.ofFn d) := by
    rw [exposures_eq,hd]; exact protected_cover
  have hx : ∀ i, demand protectedFit.center i ≤ (d i:ℝ) := by
    intro i
    have h := hc.rate i (directions protectedFit.center (exposures i))
    rw [demand,← along_rate]
    exact (le_abs_self _).trans h
  have hr : lossRatios exposureLoss = fun _ => costRatio := funext exposureLoss_eq
  have hm : fullSlope protectedFit.center ≤
      response (fun i => (d i:ℝ)) (fun _ => costRatio) b := by
    rw [← he,← hr,response,response]
    apply div_le_div_of_nonneg_right _ (normalizer_pos ratios_pos b).le
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx i) (hb i).1
  exact (pow_le_pow_left₀ (fullSlope_nonneg _) hm 2).trans (full_bound d hd b hb)

theorem protected_minimizer :
    ∃ w, Inside protectedFit.center protectedRadius w ∧ ∀ v, fullSlope w ≤ fullSlope v := by
  obtain ⟨w,hw,hm⟩ := captured_min (Q := fullPrice) (continuous_full.pow 2)
    protected_radius_pos.le guard_center guard_outside
  exact ⟨w,hw,fun v => le_of_sq_le_sq (hm v) (fullSlope_nonneg _)⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
