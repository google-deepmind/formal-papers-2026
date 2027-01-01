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

public import Papers.quantum_learning_and_measurement.ReceiverLimitProgram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extracting the attainable single-readout precision from its programmed sign
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

variable {q : Fit}

theorem sign_calibration {ys : List Sample} {y : Direction → ℝ} {a : ℝ}
    (hn : ys ≠ []) (hy : Program arbitrary q ys y)
    (ha : ∀ d, y d = a * d.signal) (hv : 0 < transmission ys * a) :
    ∃ f, Survey arbitrary q [ys] f (1/(transmission ys*a)^2) ∧
      Selective f 1 ∧ ∀ d, f d 0 = 0 := by
  let w := 1/(transmission ys*a)
  have hr := Survey.read hn hy (Survey.done w) (Survey.done (-w))
  have hx : (w^2+(-w)^2)/2 = 1/(transmission ys*a)^2 := by
    unfold w
    rw [div_pow]
    ring
  rw [hx] at hr
  refine ⟨_,hr,fun d => ?_,fun d => ?_⟩
  · have he := sign_response (v := transmission ys) (y := y d)
      (hasDerivAt_const (0:ℝ) w) (hasDerivAt_const (0:ℝ) (-w))
    convert he using 1
    rw [ha]
    unfold w
    have hv' := hv.ne'
    calc
      _ = (1 / (transmission ys*a)) * (transmission ys*a) * d.signal := by
        rw [div_mul_cancel₀ _ hv']
      _ = _ := by ring
  · simp only [signMean,mul_zero,Real.sin_zero]
    ring

theorem readout_le_best {ys : List Sample} {y : Direction → ℝ} {a : ℝ} {ε : ℝ}
    (hn : ys ≠ []) (hy : Program arbitrary q ys y) (he : permitted ε ys)
    (ha : ∀ d, y d = a * d.signal) (hv : 0 < transmission ys * a) :
    (transmission ys*a)^2 ≤ best (Survey arbitrary q [ys]) singleTiming.fit := by
  obtain ⟨f,hf,hd,hz⟩ := sign_calibration hn hy ha hv
  let B := fun ps => transmission ps * free (0,0) ps
  have hb : Ceiling (Survey arbitrary q [ys]) singleTiming.fit (charge B [ys]) := by
    apply Survey.ceiling (shifted (0,0) q) rfl
    intro us hu y' hy'
    rw [List.mem_singleton] at hu
    subst us
    rw [abs_mul,abs_of_pos (transmission_pos he)]
    exact mul_le_mul_of_nonneg_left (free_ceiling _ hy') (transmission_pos he).le
  apply hb.le_best (charge_nonneg _ _)
  exact ⟨f,_,hf,hd,by rw [hz]; simp⟩

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
