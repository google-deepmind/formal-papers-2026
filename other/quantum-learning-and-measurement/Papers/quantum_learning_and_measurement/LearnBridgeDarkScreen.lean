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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkRadius

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rejection of a weak mode by the physical signed measurements
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

variable [Nonempty ι] {U : Feature ι}

open scoped Classical in
/-- `threshold` is given by `1 + traceFactor ι * parityFactor T * (2 * (4 * level T))`. -/
def threshold (T : Tuning M G) (ι : Type) [Fintype ι] :=
  1 + traceFactor ι * parityFactor T * (2 * (4 * level T))

open scoped Classical in
theorem threshold_one (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] :
    1 ≤ threshold T ι :=
  le_add_of_nonneg_right (by
    have := traceFactor_pos ι
    have := parityFactor_pos T
    have := level_pos T
    positivity)

open scoped Classical in
/-- `Keep` is given by `threshold T ι * t < near (recover B T y) U`. -/
def Keep (B : BinaryDevice) (T : Tuning M G) (t : ℝ) (U : Feature ι) (y : Data ι k) : Prop :=
  threshold T ι * t < near (recover B T y) U

open scoped Classical in
theorem pass_witness {y' : Data ι k} (hy : Keep B T t U (k := k) y')
    (ht : 0 < t) (hu : near (target P n) U ≤ t) :
    ∃ z, 2*(4*level T*t) < discrepancy B T P n y' z := by
  by_contra! he
  have := level_pos T
  have hb := mul_le_mul_of_nonneg_left (recovery (by positivity) he) (traceFactor_pos ι).le
  have hc := near_trans (recover B T y') (target P n) U
  apply not_lt_of_ge (hc.trans _) hy
  change traceFactor ι * _ + _ ≤ threshold _ _ * _
  rw [threshold]
  linarith

open scoped Classical in
theorem pass_small (T : Tuning M G) (hb : Budget B h t R D k)
    (h₀ : radius U ≤ h) (hu : near (target P n) U ≤ t) :
    (observe B T P n k).avg (fun y => mark (Keep B T t U y)) ≤
      (width ι:ℝ) * (2 * (Real.exp (-R) + near (target P n) U / t)) := by
  refine le_trans (Law.mono _ (fun y => mark_union (I := Menu ι)
    (fun hy => pass_witness (y' := y) hy hb.accuracy hu))) ?_
  rw [Law.sum_avg]
  have hs (z : Menu ι) :
      (observe B T P n k).avg
          (fun y => mark (2*(4*level T*t) < discrepancy B T P n y z)) ≤
        2 * (Real.exp (-R) + near (target P n) U / t) := by
    exact (independent_one (Y := fun _ : Menu ι => Outcomes k) (fun i => shots B (ideal T P n i) k)
      z (fun y => mark (2*(4*level T*t) < weightAt T P n z *
        |reading B y - (ideal T P n z).val|))).trans_le
      ((proxy B T P n z).small hb (near_pos _ _) hu (baseline_power P n h₀))
  exact (sum_le_sum (fun z _ => hs z)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]; rfl)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
