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

public import Papers.quantum_learning_and_measurement.WordDistanceRounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed experiment for every number of repetitions
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


theorem boost {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (he : y ≤ 100 * x)
    (n : ℕ) : 1 - (1-y)^n ≤ 100 * (1-(1-x)^n) := by
  have hx0 := sub_nonneg.mpr hx.2
  have hy0 := sub_nonneg.mpr hy.2
  have hw (k : ℕ) := sub_nonneg.mpr (pow_le_one₀ hx0 (sub_le_self _ hx.1) (n := k))
  rcases le_total y x with h | h
  · have hh := pow_le_pow_left₀ hx0 (sub_le_sub_left h 1) n
    linarith only [hh,hw n]
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hi := mul_le_mul_of_nonneg_left ih hy0
    have hj := mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (hw n)
    rw [pow_succ,pow_succ]
    linarith only [hi,hj,he]

open Receiver.Decision WordFamily
open scoped Matrix.Norms.L2Operator
variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
    {t r : ℝ}

variable [DecidableEq ι] {slots : Ω → Finset ι} {A : Ω → Type}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    [Fintype Ω] [∀ w, Fintype (A w)]

theorem repeat_guarantee [Nonempty Ω] [∀ i, Nonempty (n i)]
    (slots : Ω → Finset ι) (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) :
    ∃ d, Available slots V X Y d ∧ d.valid ∧
      ∀ m, Run (Available slots V X Y) m (d.copies m) ∧
        (d.copies m).h = 1 - (1-d.h)^m ∧
        ∀ e, Run (Wide slots V X Y) m e → e.h ≤ 100*(d.copies m).h := by
  obtain ⟨d,hd,hb⟩ := hundred slots hv hx hy
  have hvd := hd.valid hx hy
  have hw : ∀ e, Wide slots V X Y e → e.valid := fun _ he => he.valid hx hy
  refine ⟨d,hd,hvd,fun m => ⟨repeated hd m,Record.copies_h hvd m,?_⟩⟩
  intro e he
  rw [Record.copies_h hvd]
  exact (he.bound hw).trans (boost (Record.range hvd) (best_spec hw).1 hb m)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
