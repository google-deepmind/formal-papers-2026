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

public import Papers.quantum_learning_and_measurement.WordDistanceReal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Directing each imaginary contribution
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

/-- `delta` is given by `fun i => Y i - X i`. -/
def delta (X Y : ∀ i, Mat (n i)) : ∀ i, Mat (n i) := fun i => Y i - X i

theorem orient (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : Z ∈ Stream.phaseSet V (segment X Y t)) :
    ∃ W, W ∈ Stream.phaseSet V (segment X Y t) ∧
      Stream.listLoss (segment X Y t) W = Stream.listLoss (segment X Y t) Z ∧
      Stream.listSlope (delta X Y) Z ≤ Stream.listSlope (delta X Y) W ∧
      (∀ i, (X i * W i).trace.im ≤ 0) ∧ (∀ i, 0 ≤ (Y i * W i).trace.im) := by
  choose W hw he hs using fun i => directed (hx i) (hy i) (hz.1 i) ht (hz.2.1 i)
  have hm : Stream.listLoss (segment X Y t) W = Stream.listLoss (segment X Y t) Z := by
    simp only [Stream.listLoss,rp,segment,he]
  have ho (i : ι) : (segment X Y t i * W i).trace.im = 0 :=
    (congrArg Complex.im (he i)).trans (hz.2.1 i)
  have hb (i : ι) : (X i * W i).trace.im ≤ 0 ∧ 0 ≤ (Y i * W i).trace.im := by
    have h := ho i
    have hn := (abs_nonneg _).trans_eq (hs i).symm
    rw [Matrix.sub_mul,trace_sub,Complex.sub_im] at hn
    simp only [segment,blend,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
      Complex.add_im,Complex.smul_im,smul_eq_mul] at h
    constructor
    · nlinarith only [h,mul_nonneg ht.1 hn]
    · nlinarith only [h,mul_nonneg (sub_nonneg.mpr ht.2) hn]
  refine ⟨W,⟨hw,ho,hm.trans_le hz.2.2⟩,hm,?_,fun i => (hb i).1,fun i => (hb i).2⟩
  exact Finset.sum_le_sum (fun i _ => (le_abs_self _).trans_eq (hs i).symm)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
