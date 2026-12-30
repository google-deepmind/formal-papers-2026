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

public import Papers.quantum_learning_and_measurement.WordDistanceSites

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scores of optimal designs at intermediate mixtures
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision WordFamily
open scoped Matrix.Norms.L2Operator
variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
    {t r : ℝ}

omit [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)] in
theorem diff [∀ i, Finite (n i)] (X Y : ∀ i, Mat (n i)) (t : ℝ) (i : ι) :
    HasDerivAt (fun x => segment X Y x i) (delta X Y i) t := by
  classical
  let _ : ∀ i, Fintype (n i) := fun i => Fintype.ofFinite (n i)
  have h := hasDerivAt_id' t
  simpa only [segment,blend,delta,neg_one_smul,one_smul,sub_eq_neg_add] using!
    (((h.const_sub 1).smul_const (X i)).add (h.smul_const (Y i)))

omit [∀ i, Fintype (n i)] in
theorem process (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, proc (V i) (segment X Y t i) :=
  fun _ ht i => (hx i).blend (hy i) ht.1.le ht.2.le

theorem scale_pos (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < scale t :=
  lt_min zero_lt_one (lt_min (mul_pos (by norm_num) ht.1)
    (mul_pos (by norm_num) (sub_pos.mpr ht.2)))

variable [DecidableEq ι] [∀ i, Nonempty (n i)] {I : Finset ι}

theorem word (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) (1 / 100))
    (hh : ∀ d, Fixed (onWord I V) (onWord I X) (onWord I Y) d → d.h ≤ r) :
    scale t * score V (segment X Y t) (delta X Y) I ≤ 60*r := by
  have hx' : ∀ i : I, proc (onWord I V i) (onWord I X i) := fun i => hx i
  have hy' : ∀ i : I, proc (onWord I V i) (onWord I Y i) := fun i => hy i
  have hs := (scale_pos ht).le
  rw [WordFamily.score,mul_max_of_nonneg _ _ hs]
  apply max_le
  · obtain ⟨d⟩ := design hv ht (process hx hy) (diff X Y t) I
    have hl := fixed_local hx' hy' d.local_pos d.local_total ht hr hh
    rw [← Finset.sum_coe_sort I (fun i => jStar (V i) (segment X Y t i) (delta X Y i))]
    simp_rw [← d.site]
    exact hl
  · exact (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans
      (fixed_phase (fun i => hv i) hx' hy' ⟨ht.1.le,ht.2.le⟩ hr hh)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
