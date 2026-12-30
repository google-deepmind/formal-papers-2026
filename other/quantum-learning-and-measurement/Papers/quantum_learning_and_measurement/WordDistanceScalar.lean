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

public import Papers.quantum_learning_and_measurement.WordDistanceProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local information along a probability segment
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision

/-- `scale` is given by `min 1 (min (14*t) (14*(1-t)))`. -/
def scale (t : ℝ) := min 1 (min (14*t) (14*(1-t)))

theorem scale_le {t : ℝ} (hi : t ∈ Ioo (0 : ℝ) 1) : scale t ≤ 28*t*(1-t) := by
  have hb := min_le_right (1:ℝ) (min (14*t) (14*(1-t)))
  rcases le_total t (1/2) with ht | ht
  · refine (hb.trans (min_le_left _ _)).trans ?_
    nlinarith [hi.1]
  · refine (hb.trans (min_le_right _ _)).trans ?_
    nlinarith [hi.2]

theorem local_bound {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    scale t * ((q - p)^2 / ((1-t)*p + t*q)) ≤
      28 * (Real.sqrt q - Real.sqrt p)^2 := by
  have ho : 0 ≤ (1-t)*p + t*q :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hp) (mul_nonneg ht.1.le hq)
  rcases ho.eq_or_lt with he | he
  · rw [← he,div_zero,mul_zero]; positivity
  rw [← mul_div_assoc,div_le_iff₀ he]
  refine (mul_le_mul_of_nonneg_right (scale_le ht) (sq_nonneg _)).trans ?_
  have hb : t*(1-t)*(Real.sqrt q + Real.sqrt p)^2 ≤ (1-t)*p+t*q := by
    have hr : (1-t)*p+t*q - t*(1-t)*(Real.sqrt q + Real.sqrt p)^2 =
        (t*Real.sqrt q - (1-t)*Real.sqrt p)^2 := by
      rw [add_sq,sub_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
      ring
    exact sub_nonneg.mp (hr.ge.trans' (sq_nonneg _))
  have ha : q - p = (Real.sqrt q - Real.sqrt p)*(Real.sqrt q + Real.sqrt p) := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq]
  rw [ha,mul_pow]
  calc
    _ = 28*(Real.sqrt q-Real.sqrt p)^2 *
      (t*(1-t)*(Real.sqrt q+Real.sqrt p)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
