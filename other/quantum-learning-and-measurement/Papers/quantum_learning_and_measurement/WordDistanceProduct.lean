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

public import Papers.quantum_learning_and_measurement.WordDistanceCoherent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Affinity of records from separate measurements
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision

/-- `single` is given by `rp (G y) X`. -/
def single {m : Type} [Fintype m] {A : Type} (X : Mat m) (G : A → Mat m) (y : A) :=
  rp (G y) X

theorem single_law {m : Type} [Fintype m] [DecidableEq m] {A : Type} [Fintype A]
    {X : Mat m} {V : Submodule ℝ (Mat m)} {G : A → Mat m}
    (hx : proc V X) (hg : ∀ y, (G y).PosSemidef) (ht : tester V (∑ y, G y)) :
    Law (single X G) := by
  refine ⟨fun y => rp_nonneg (hg y) hx.1, ?_⟩
  have hh := ht.rp_eq hx
  rw [rp_comm] at hh
  simpa only [single,rp,Matrix.sum_mul,trace_sum,Complex.re_sum] using hh

open Receiver.Decision

variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

variable [DecidableEq ι] {A : Type} [Fintype A]
  {H : A → Mat (∀ i, n i)} {G : ∀ i, n i → Mat (n i)}

theorem factor (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hg : ∀ i y, (G i y).PosSemidef) :
    (pair X Y (Stream.independent G)).h =
      1 - ∏ i, affinity (single (X i) (G i)) (single (Y i) (G i)) := by
  change 1 - affinity (sample X (Stream.independent G)) (sample Y (Stream.independent G)) = _
  unfold affinity
  rw [Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [sample,Stream.independent_weight (fun i => (hx i).1) hg,
    Stream.independent_weight (fun i => (hy i).1) hg,Stream.recordWeight,single]
  rw [Real.sqrt_prod _ (fun i _ => rp_nonneg (hg i _) (hx i).1),
    Real.sqrt_prod _ (fun i _ => rp_nonneg (hg i _) (hy i).1), Finset.prod_mul_distrib]

omit [Fintype ι] in
omit [DecidableEq ι] in
theorem loss_sum {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (s : Finset ι) :
    (∏ i ∈ s, a i) * ∑ i ∈ s, (1 - a i) ≤ 1 - ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hn ih =>
    have hl := mul_le_mul_of_nonneg_left ih (ha i).1
    have hu := Finset.prod_le_one₀ (s := s) (f := a) (fun j _ => (ha j).1) (fun j _ => (ha j).2)
    have hp := mul_le_of_le_one_right (ha i).1 hu
    have hq := mul_le_of_le_one_left (sub_nonneg.mpr (ha i).2) (hp.trans (ha i).2)
    rw [Finset.prod_insert hn,Finset.sum_insert hn]
    linarith only [hl,hq]

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
