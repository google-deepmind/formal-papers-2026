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

public import Papers.quantum_learning_and_measurement.EchoAmplify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A matrix-entry obstruction persists under tensor powers
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



open QuantumLearning.Block.Lower
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y E F : Mat ι}

theorem norm_entry_test (i j : ι) : ‖(Matrix.single i j (1:ℂ))‖ ≤ 1 := by
  apply norm_contraction
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one,
    Matrix.single_mul_single_same,mul_one]
  have h : IsStarProjection (Matrix.single j j (1:ℂ)) := by
    constructor
    · exact (Matrix.single_mul_single_same (1:ℂ) j j j 1).trans (by rw [mul_one])
    · change (Matrix.single j j (1:ℂ))ᴴ = Matrix.single j j 1
      rw [Matrix.conjTranspose_single,star_one]
  exact sub_nonneg.mp h.one_sub_nonneg

theorem bound_entry (X : Mat ι) (i j : ι) : ‖X i j‖ ≤ traceNorm X := by
  have h := witness_trace X (norm_entry_test j i)
  rwa [Matrix.trace_single_mul,one_smul] at h

theorem tensor_entry {s : ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) {i j : ι} (he : s ≤ ‖2 * X i j - 2 * Y i j‖)
    {n : ℕ} (hn : 1 ≤ n) :
    min 1 (Real.sqrt n * s) / 40 ≤ traceNorm (copies n X-copies n Y)/2 := by
  have h := bound_entry (X-Y) i j
  rw [Matrix.sub_apply] at h
  rw [← _root_.mul_sub,norm_mul,Complex.norm_ofNat] at he
  apply le_trans _ (collective_distance hx hy tx ty hn)
  have hd : s ≤ 2*traceNorm (X-Y) := by linarith only [h,he]
  have hh := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg n)
  have ha := min_le_left (1 : ℝ) (Real.sqrt n*s)
  have hb := min_le_right (1 : ℝ) (Real.sqrt n*s)
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  rw [min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 40)]
  exact le_min (by linarith only [ha]) (by linarith only [hh,hb])

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
