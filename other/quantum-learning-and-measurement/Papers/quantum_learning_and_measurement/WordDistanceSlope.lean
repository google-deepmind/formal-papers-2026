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

public import Papers.quantum_learning_and_measurement.WordDistanceOrient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A phase slope bounded by the binary gap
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

theorem Gap.slope (h : Gap V X Y E) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : Z ∈ Stream.phaseSet V (segment X Y t))
    (hm : 0 ≤ 1 - Stream.listLoss (segment X Y t) Z - E) :
    (1 - Stream.listLoss (segment X Y t) Z - E) * Stream.listSlope (delta X Y) Z ≤ E := by
  obtain ⟨W,hw,he,hs,hx',hy'⟩ := orient hx hy ht hz
  refine (mul_le_mul_of_nonneg_left hs hm).trans ?_
  rw [← he] at hm ⊢
  have hb := product_lower_all hm hy'
    (fun i => (Complex.re_le_norm _).trans ((hw.1 i).disk (hy i))) (h.right hx hy hf ht hw)
  have ha := product_lower_all (z := fun i => conj (X i * W i).trace) hm
    (fun i => by rw [Complex.conj_im]; exact neg_nonneg.mpr (hx' i))
    (fun i => by rw [Complex.conj_re]; exact (Complex.re_le_norm _).trans ((hw.1 i).disk (hx i)))
    (fun J => by rw [← map_prod,Complex.conj_re]; exact h.left hx hy hf ht hw J)
  have hh := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (h.symm W hw.1))
  rw [Complex.sub_im] at hh
  rw [← map_prod,Complex.conj_im] at ha
  simp only [Complex.conj_im, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] at ha
  simp only [Stream.listSlope,delta,Matrix.sub_mul,trace_sub,Complex.sub_im,
    Finset.sum_sub_distrib,mul_sub]
  exact (sub_le_sub hb ha).trans hh

theorem small_constant {y E : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) (hE : E ≤ 2 / 7) :
    (1-y/3)^3 ≤ 875/324 * (1-y-E) := by
  have h : (1-y/3)^3 ≤ 1 - 91/108 * y := by
    have h0 : 0 ≤ y * (1/2-y) * (17/2-y) :=
      mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy')) (by linarith only [hy'])
    linarith only [h0]
  linarith only [h,hy',hE]

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
