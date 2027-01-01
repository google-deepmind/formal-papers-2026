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

public import Papers.quantum_learning_and_measurement.WordDistanceSlope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From all fixed parity measurements to the optimal local phase score
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

theorem Gap.phase (h : Gap V X Y (Real.sqrt (8 * r))) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : Z ∈ Stream.phaseSet V (segment X Y t))
    (hr : r ∈ Icc (0 : ℝ) (1 / 100)) :
    Stream.phaseScore (segment X Y t) (delta X Y) Z ≤ 875/324 * Real.sqrt (8*r) := by
  have hd (i : ι) : proc (V i) (segment X Y t i) := (hx i).blend (hy i) ht.1 ht.2
  have hl := Stream.listLoss_nonneg hd hz.1
  have hu := hz.2.2
  have he : Real.sqrt (8*r) ≤ 2/7 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith only [hr.2]
  have hb := h.slope hx hy hf ht hz (by linarith only [hu,he])
  unfold Stream.phaseScore
  by_cases hs : 0 ≤ Stream.listSlope (delta X Y) Z
  · refine (mul_le_mul_of_nonneg_right (small_constant hl hu he) hs).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (by linarith only [hu]) _) (le_of_not_ge hs)).trans (by positivity)

theorem Gap.sigma [∀ i, Nonempty (n i)] (h : Gap V X Y (Real.sqrt (8 * r)))
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) (1 / 100)) :
    Stream.rSigma V (segment X Y t) (delta X Y) ^ 2 ≤ 60*r := by
  have hd (i : ι) : proc (V i) (segment X Y t i) := (hx i).blend (hy i) ht.1 ht.2
  obtain ⟨W,hw,he⟩ := (Stream.rSigma_greatest hv hd (delta X Y)).1
  have hs := h.phase hx hy (fun i => uniform_tester (hv i)) ht hw hr
  rw [he] at hs
  have hp := Stream.rSigma_nonneg (D := delta X Y) hv hd
    (fun i => (hy i).1.isHermitian.sub (hx i).1.isHermitian)
  refine (pow_le_pow_left₀ hp hs 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) hr.1)]
  linarith only [hr.1]

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
