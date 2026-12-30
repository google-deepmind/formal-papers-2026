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

public import Papers.quantum_learning_and_measurement.WordDistanceAmplify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering an equal-prior error from a bound on the affinity
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


theorem seventh {a p : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 3))
    (ha : a ^ 2 ≤ 4 * p * (1 - p)) : a^7 ≤ 2*p := by
  have h0 := hp.1
  have h1 : 0 ≤ 1-p := by linarith only [hp.2]
  have h2 : p*(1-p) ≤ 2/9 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2)
      (show 0 ≤ 2/3-p by linarith only [hp.2])]
  have h3 : p*(1-p)^2 ≤ 4/27 := by
    linarith only [mul_nonneg (sq_nonneg (p-1/3))
      (show 0 ≤ 4/3-p by linarith only [hp.2])]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 7).trans ?_
  calc
    _ = (2*p)^2 * (4096 * ((p*(1-p)^2)^2*(p*(1-p))^3)) := by ring
    _ ≤ (2*p)^2 * (4096 * ((4/27)^2*(2/9)^3)) := by
      gcongr
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (by norm_num)

theorem Record.seventh {d : Record} (hd : d.valid) (he : d.err ≤ 1 / 3) :
    (1-d.h)^7 ≤ 2*d.err :=
  WordDistance.seventh ⟨(Record.err_range hd).1,he⟩ (Record.err_lower hd)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
