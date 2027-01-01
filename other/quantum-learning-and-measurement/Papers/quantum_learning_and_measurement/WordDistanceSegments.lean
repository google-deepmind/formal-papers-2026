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

public import Papers.quantum_learning_and_measurement.WordDistanceOffset

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product signals on every subset of a fixed word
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

/-- `segment` is given by `fun i => blend (X i) (Y i) t`. -/
def segment (X Y : ∀ i, Mat (n i)) (t : ℝ) : ∀ i, Mat (n i) :=
  fun i => blend (X i) (Y i) t

/-- `Gap` is given by `∀ W : ∀ i, Mat (n i), (∀ i, cross (V i) (W i)) → ‖(∏ i, (X i * W i).trace)
- ∏ i, (Y i * W i).trace‖ ≤ E`. -/
def Gap (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) (E : ℝ) : Prop :=
  ∀ W : ∀ i, Mat (n i), (∀ i, cross (V i) (W i)) →
    ‖(∏ i, (X i * W i).trace) - ∏ i, (Y i * W i).trace‖ ≤ E

theorem Gap.symm (h : Gap V X Y E) : Gap V Y X E :=
  fun W hw => by rw [norm_sub_rev]; exact h W hw

theorem Gap.subsets (h : Gap V X Y E) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (hz : ∀ i, cross (V i) (Z i)) (J : Finset ι) :
    ‖(∏ i ∈ J, (X i * Z i).trace) - ∏ i ∈ J, (Y i * Z i).trace‖ ≤ E := by
  classical
  let W := fun i => if i ∈ J then Z i else F i
  have hw : ∀ i, cross (V i) (W i) := by
    intro i
    unfold W
    split
    · exact hz i
    · exact (hf i).cross_self
  have he (A : ∀ i, Mat (n i)) (ha : ∀ i, proc (V i) (A i)) :
      ∏ i, (A i * W i).trace = ∏ i ∈ J, (A i * Z i).trace := by
    have hr : ∀ i, (A i * W i).trace = if i ∈ J then (A i * Z i).trace else 1 := by
      intro i
      unfold W
      split
      · rfl
      · exact (hf i).2 _ (ha i)
    simp only [hr,Finset.prod_ite_mem,Finset.univ_inter]
  simpa only [he X hx,he Y hy] using h W hw

theorem Gap.part (h : Gap V X Y E) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (hz : ∀ i, cross (V i) (Z i)) (ht : t ∈ Icc (0 : ℝ) 1) (J : Finset ι) :
    ‖(∏ i ∈ J, (segment X Y t i * Z i).trace) - ∏ i ∈ J, (Y i * Z i).trace‖ ≤ E := by
  choose W hw hX hY using fun i => offset (hx i) (hy i) (hf i) (hz i) ht
  simpa only [hX,hY,segment] using h.subsets hx hy hf hw J

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
