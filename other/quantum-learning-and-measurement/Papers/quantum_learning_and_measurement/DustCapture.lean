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

public import Papers.quantum_learning_and_measurement.DustExchange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the change in the contact set to the change in captured material
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



/-- `gains` is given by `meets r \ reference r`. -/
def gains (r : ℝ) := meets r \ reference r
/-- `losses` is given by `reference r \ meets r`. -/
def losses (r : ℝ) := reference r \ meets r

/-- All integrals use the original impact disk for normalization. -/
def weighted (r : ℝ) (s : Set ℂ) (f : ℂ → ℝ) :=
  (∫ z in s, f z) / volume.real (impact r)

/-- The expected fraction if the no-contact value is c and contact adds d.
Each can include an average over incident and post-collision momenta. -/
def captured (r : ℝ) (s : Set ℂ) (c d : ℂ → ℝ) :=
  weighted r (impact r) (fun z => c z + s.indicator d z)

/-- `change` is given by `captured r (meets r) c d - captured r (reference r) c d`. -/
def change (r : ℝ) (c d : ℂ → ℝ) :=
  captured r (meets r) c d - captured r (reference r) c d

variable {r : ℝ} {s t : Set ℂ} {c d : ℂ → ℝ}

theorem gains_meas (r : ℝ) : MeasurableSet (gains r) :=
  (meets_meas r).diff measurableSet_closedBall

theorem losses_meas (r : ℝ) : MeasurableSet (losses r) :=
  measurableSet_closedBall.diff (meets_meas r)

theorem gains_sub (r : ℝ) : gains r ⊆ impact r := fun _ hz => enclosed _ hz.1

theorem losses_sub (hr : 0 < r) : losses r ⊆ impact r := fun _ hz => reference_inside hr hz.1

theorem split_capture (hs : MeasurableSet s) (h : s ⊆ impact r)
    (hc : IntegrableOn c (impact r)) (hd : IntegrableOn d (impact r)) :
    captured r s c d = weighted r (impact r) c + weighted r s d := by
  unfold captured weighted
  rw [integral_add hc (hd.indicator hs),setIntegral_indicator hs,inter_eq_self_of_subset_right h,
      add_div]

theorem weighted_diff (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ⊆ impact r) (hd : IntegrableOn d (impact r)) :
    weighted r (s \ t) d = weighted r s d - weighted r (t ∩ s) d := by
  unfold weighted
  rw [← sub_div,← setIntegral_sdiff (ht.inter hs) (hd.mono_set h) inter_subset_right,
    sdiff_inter_self_eq_sdiff]

theorem change_rule (hr : 0 < r) (hc : IntegrableOn c (impact r))
    (hd : IntegrableOn d (impact r)) :
    change r c d = weighted r (gains r) d - weighted r (losses r) d := by
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  unfold change gains losses
  rw [split_capture (meets_meas r) (enclosed r) hc hd,split_capture hm (reference_inside hr) hc hd,
    weighted_diff (meets_meas r) hm (enclosed r) hd,
    weighted_diff hm (meets_meas r) (reference_inside hr) hd,inter_comm]
  ring

theorem weighted_const (r : ℝ) (s : Set ℂ) (b : ℝ) :
    weighted r s (fun _ => b) = b * fraction r s := by
  unfold weighted fraction
  rw [setIntegral_const,smul_eq_mul]
  ring

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
