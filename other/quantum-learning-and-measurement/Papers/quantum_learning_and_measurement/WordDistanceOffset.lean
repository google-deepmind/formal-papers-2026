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

public import Papers.quantum_learning_and_measurement.WordDistanceAngles

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local interpolation at a chosen endpoint
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


variable {n : Type} [Fintype n] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} {X Y Z F : Mat n}

theorem disk_entry (hf : tester V F) {z : ℂ} (hz : ‖z‖ ≤ 1) : cross V (z • F) := by
  obtain ⟨p,hp,he⟩ := WordBinary.phase_decompose z
  have hh := hf.cross_self.rotate hp
  have h0 : cross V (0 : Mat n) := by
    have h := hf.cross_self.mix (hf.cross_self.rotate (u := -1) (by simp))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [neg_one_smul, smul_neg, add_neg_cancel] at h
    exact h
  have h := hh.mix h0 (norm_nonneg z) (sub_nonneg.mpr hz) (by ring)
  rwa [smul_zero,add_zero,← Complex.coe_smul,smul_smul,he] at h

theorem offset (hx : proc V X) (hy : proc V Y) (hf : tester V F)
    (hz : cross V Z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ W, cross V W ∧ (X * W).trace = (blend X Y t * Z).trace ∧
      (Y * W).trace = (Y * Z).trace := by
  have h := hz.mix (disk_entry hf (hz.disk hy)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨_, h, ?_, ?_⟩ <;>
    simp only [blend, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      trace_add, trace_smul, hf.2 _ hx, hf.2 _ hy, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one] <;> ring

theorem directed (hx : proc V X) (hy : proc V Y)
    (hz : cross V Z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (he : (blend X Y t * Z).trace.im = 0) :
    ∃ W, cross V W ∧ (blend X Y t * W).trace = (blend X Y t * Z).trace ∧
      ((Y - X) * W).trace.im = |((Y - X) * Z).trace.im| := by
  by_cases hs : 0 ≤ ((Y-X) * Z).trace.im
  · exact ⟨_, hz, rfl, (abs_of_nonneg hs).symm⟩
  refine ⟨_,hz.adjoint,?_,?_⟩
  · rw [trace_adj (hx.blend hy ht.1 ht.2).1.isHermitian]
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im,he,neg_zero])
  · rw [trace_adj (hy.1.isHermitian.sub hx.1.isHermitian),
      Complex.conj_im,abs_of_neg (lt_of_not_ge hs)]

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
