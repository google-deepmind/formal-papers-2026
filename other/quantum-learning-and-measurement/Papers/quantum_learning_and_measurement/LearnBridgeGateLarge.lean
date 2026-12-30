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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateStrong

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Failure at a strong signal is exponentially rare in the stage number and signal size
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}

open scoped Classical in
/-- `large` is given by `4 * threshold T ι v`. -/
def large (T : Tuning M G) (ι : Type) [Fintype ι] (v : ℝ) := 4 * threshold T ι v

open scoped Classical in
theorem large_ge (T : Tuning M G) (ι : Type) [Fintype ι] (hv : 1 ≤ v) :
    2 ≤ large T ι v := by unfold large; linarith [threshold_ge T ι hv]

open scoped Classical in
theorem failure_witness (hg : Geometry P n U v h) (ht : 0 < t)
    (hu : large T ι v * t ≤ gap (target P n) U) (he : gap V U ≤ gap (target P n) U / 4)
    {data : Data ι k} (hy : ¬survive B T v t V data) :
    ∃ z, 2*(4*weight T v*(gap (target P n) U / large T ι v)) <
      Original.discrepancy B T P n data z := by
  by_contra! H
  have hh := zero_lt_one.trans_le (weight_ge T hg.lower)
  have hd : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have ha : 0 < large T ι v := by linarith [large_ge T ι hg.lower]
  have hx := (mul_pos ha ht).trans_le hu
  have hm : gap (Original.read B T data) (target P n) ≤
      margin T ι v * (gap (target P n) U / large T ι v) := by
    refine (Original.size_upper _).trans ((mul_le_mul_of_nonneg_left
      (Original.recovery (by positivity) H) hd).trans_eq ?_)
    rw [margin]
    ring
  have hm' : gap (Original.read B T data) (target P n) ≤ gap (target P n) U / 4 := by
    refine hm.trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ ha (by norm_num : (0:ℝ) < 4),large,threshold]
    linarith
  rw [survive,not_lt] at hy
  rw [large] at hu
  rw [gap_comm] at hm'
  linarith [triangle (target P n) (Original.read B T data) U,triangle (Original.read B T data) V U]

open scoped Classical in
theorem failure (T : Tuning M G) (hg : Geometry P n U v h) (hb : Budget B h t R D k)
    (hu : large T ι v * t ≤ gap (target P n) U) (he : gap V U ≤ gap (target P n) U / 4) :
    (observe B T P n k).avg (fun w => mark (¬survive B T v t V w)) ≤
      2 * (width ι:ℝ) * Real.exp (-exponent (large T ι v) D t (gap (target P n) U)) := by
  obtain ⟨ht,hx,hk,hd,hq⟩ := strong_scale hb (large_ge T ι hg.lower) hu
  refine (Law.mono _ (fun w => mark_union (I := Menu ι)
    (fun h => failure_witness (data := w) hg hb.accuracy hu he h))).trans ?_
  rw [Law.sum_avg]
  have hs (z : Menu ι) :
      (observe B T P n k).avg (fun w => mark
        (2*(4*weight T v*(gap (target P n) U / large T ι v)) <
          Original.discrepancy B T P n w z)) ≤
        2 * Real.exp (-exponent (large T ι v) D t (gap (target P n) U)) :=
    (independent_one (Y := fun _ : Menu ι => Outcomes k)
      (fun i => shots B (ideal T P n i) k) z (fun w =>
        mark (2*(4*weight T v*(gap (target P n) U / large T ι v)) <
          weightAt T P n z * |raw B w - (ideal T P n z).val|))).trans_le
      (quadratic (hg.proxy B T z) ht hx.le hk hd hq)
  refine (sum_le_sum fun z _ => hs z).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,width]
  ring


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
