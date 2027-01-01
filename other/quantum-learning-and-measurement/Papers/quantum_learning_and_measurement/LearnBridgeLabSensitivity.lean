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

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local spectral mass detected against vacuum
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

open Wick.During (operational operational_nonneg)
open Wick.Receiver (scale scale_nonneg)
open Spectrum
variable {P R : Spectrum ι M} {n : ℤ} {ε : ℝ}

theorem mode_difference (T : Tuning M G) (P R : Spectrum ι M) (n : ℤ) (i j : ι) :
    ‖P.mode i j n - R.mode i j n‖ ≤ 256 / T.amp^2 * distance G id P R := by
  rw [distance_law]
  exact T.mode_diff P R n (fun z => Wick.During.questions T id (n,z) P R) i j

theorem power_difference (T : Tuning M G) (P R : Spectrum ι M) (n : ℤ) :
    |P.power n - R.power n| ≤ (Fintype.card ι : ℝ) * (256 / T.amp^2 * distance G id P R) := by
  calc
    _ = ‖∑ i, (P.mode i i n - R.mode i i n)‖ := by
      rw [sum_sub_distrib,P.mode_trace,R.mode_trace,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ ∑ _i : ι, 256/T.amp^2 * distance G id P R :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => mode_difference T _ _ _ i i)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem vacuum_power (ι : Type) [Fintype ι] (hm : 0 ≤ M) (n : ℤ) :
    (Bands.vacuum ι hm).power n = 0 := by simp [power,Bands.vacuum]

theorem vacuum_mode (hm : 0 ≤ M) (i j : ι) (n : ℤ) :
    (Bands.vacuum ι hm).mode i j n = 0 := by simp [mode,Bands.vacuum]

theorem local_vacuum (ι : Type) [Fintype ι] [Nonempty ι] (hg : 0 < G) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Spectrum ι M, ∀ w : ℝ,
      P.ν.real (Set.Icc (w-1) (w+1)) ≤ C * distance G id P (Bands.vacuum ι hm) := by
  let T := Tuning.fixed M hg
  have ht := T.positive
  obtain ⟨d,hd,hb⟩ := taper_local
  refine ⟨Fintype.card ι * (256 / T.amp^2) / d,by positivity,?_⟩
  intro P w
  obtain ⟨n,hn⟩ := nearest_band w
  have hp := power_difference T P (Bands.vacuum ι hm) n
  rw [vacuum_power,sub_zero,abs_of_nonneg (P.power_nonneg n)] at hp
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  exact ((P.local_power hb hn).trans hp).trans_eq (by ring)


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
