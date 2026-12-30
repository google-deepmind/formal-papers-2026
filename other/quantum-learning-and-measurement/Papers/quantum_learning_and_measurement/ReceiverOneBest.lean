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

public import Papers.quantum_learning_and_measurement.ReceiverFullBlock
public import Papers.quantum_learning_and_measurement.ReceiverNecessity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single protected readout attains the full adaptive optimum
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {w : Fit} {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ}

theorem fullPrice_nonneg (w : Fit) : 0 ≤ fullPrice w := sq_nonneg _

theorem Protocol.every_bound (h : Protocol 200 ps f s) (he : ps = template)
    (hw : Window protectedFit.center protectedRadius w) :
    Certified (fullPrice w) (f (probe w)) s := by
  induction h with
  | done => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin ha hb _ _ il ir => exact (il he).mix (ir he) (fullPrice_nonneg _) ha hb
  | @measure n m ps B hn _ f s hc _ =>
    by_cases hk : 200 ≤ n
    · exact measure_final B w hc he hk
    have hl := congrArg List.length he
    rw [List.length_append,List.length_ofFn,template_size] at hl
    have ha := Protocol.measure (limit := 199) B hn (by omega)
      (fun y => (hc y).limit_of_length (by omega))
    rw [he] at ha
    exact (cut_shift ha hw).weaken (split_strict w).le

theorem protected_optimal_bound (hw : Window protectedFit.center protectedRadius w) :
    Ceiling Protected protectedFit (fullPrice w) := by
  intro f s h hd
  obtain ⟨_,a,ha,hb⟩ := h.every_bound rfl hw
  have he : a = 1 := by simpa [probe] using ha.unique (hd (probe w))
  rwa [he,one_pow,h.nominal (probe w) (residual protectedFit)] at hb

theorem protected_exact :
    ∃ w, Inside protectedFit.center protectedRadius w ∧
      (∀ v, fullSlope w ≤ fullSlope v) ∧
      Ceiling Protected protectedFit (fullPrice w) ∧
      Achieves (fullSlope w) ∧ splitPrice < fullPrice w ∧
      best Protected protectedFit = fullPrice w := by
  obtain ⟨w,hw,hm,ha⟩ := protected_one
  have hc := protected_optimal_bound hw.closed
  exact ⟨w,hw,hm,hc,ha,split_strict w,
    le_antisymm (hc.best_le (fullPrice_nonneg w))
      (hc.le_best (fullPrice_nonneg w) (ha.feasible _))⟩

theorem one_best_readout :
    ∃ a, Achieves a ∧ best Protected protectedFit = a^2 := by
  obtain ⟨w,_,_,_,ha,_,he⟩ := protected_exact
  exact ⟨fullSlope w,ha,he⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
