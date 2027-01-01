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

public import Papers.quantum_learning_and_measurement.ReceiverProtectedFit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniqueness of the best strengths and stability along converging fits
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase Filter Topology

/-- `Maximizes` is given by `b ∈ cube Step ∧ response (demand w) (lossRatios exposureLoss) b =
fullSlope w`. -/
def Maximizes (w : Fit) (b : Step → ℝ) :=
  b ∈ cube Step ∧ response (demand w) (lossRatios exposureLoss) b = fullSlope w

variable {w : Fit} {a b : Step → ℝ}

theorem guard_nonzero (hw : Window protectedFit.center protectedRadius w) (i : Step) :
    Separated w (exposures i) :=
  guard_separation hw _ (List.get_mem _ _)

theorem demand_pos (hw : Window protectedFit.center protectedRadius w) (i : Step) :
    0 < demand w i := by
  obtain ⟨ha,hb,hc⟩ := guard_nonzero hw i
  unfold demand panelSpeed
  positivity

theorem Maximizes.stationary (h : Maximizes w b) (hw : Window protectedFit.center protectedRadius
    w) :
    Stationary (demand w) (lossRatios exposureLoss) b :=
  stationary_of_max (demand_pos hw) ratios_pos h.1
    (fun _ hx => (response_le_full w hx).trans_eq h.2.symm)

theorem Maximizes.unique (ha : Maximizes w a) (hb : Maximizes w b)
    (hw : Window protectedFit.center protectedRadius w) : a = b :=
  stationary_unique (demand_pos hw) ratios_pos (by simp [Step]) ha.1 hb.1
    (ha.stationary hw) (hb.stationary hw)

theorem Maximizes.closed {v : ℕ → Fit} {c : ℕ → Step → ℝ}
    (h : ∀ n, Maximizes (v n) (c n)) (hv : Tendsto v atTop (𝓝 w))
    (hc : Tendsto c atTop (𝓝 b)) (hb : b ∈ cube Step) : Maximizes w b := by
  have hl := (joint_response.tendsto (w,b)).comp (hv.prodMk_nhds hc)
  have hr := (continuous_full.tendsto w).comp hv
  have eq : (fun p : Fit × (Step → ℝ) =>
      response (demand p.1) (lossRatios exposureLoss) p.2) ∘ (fun n => (v n,c n)) =
      fullSlope ∘ v := funext fun n => (h n).2
  rw [eq] at hl
  exact ⟨hb,tendsto_nhds_unique hl hr⟩

theorem Maximizes.subsequence (h : Maximizes w b)
    (hw : Window protectedFit.center protectedRadius w)
    {v : ℕ → Fit} (hv : Tendsto v atTop (𝓝 w)) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → Step → ℝ), StrictMono φ ∧
      (∀ n, Maximizes (v (φ n)) (c n)) ∧ Tendsto c atTop (𝓝 b) := by
  choose m hm he using fun n => full_best (v n)
  obtain ⟨a,ha,φ,hφ,hc⟩ := (cube_compact Step).tendsto_subseq hm
  have hx : ∀ n, Maximizes ((v ∘ φ) n) ((m ∘ φ) n) := fun n => ⟨hm _,he _⟩
  have hu := Maximizes.closed hx (hv.comp hφ.tendsto_atTop) hc ha
  rw [hu.unique h hw] at hc
  exact ⟨φ,m ∘ φ,hφ,hx,hc⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
