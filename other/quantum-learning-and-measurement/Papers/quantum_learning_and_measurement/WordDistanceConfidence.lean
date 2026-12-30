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

public import Papers.quantum_learning_and_measurement.WordDistanceCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fixed design, variable target error and adaptive competitors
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

variable [DecidableEq ι] {slots : Ω → Finset ι} {A : Ω → Type}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    [Fintype Ω] [∀ w, Fintype (A w)]

theorem hard {W : Record → Prop} (hw : ∀ e, W e → e.valid)
    (he : ∀ e, W e → 1 / 4 ≤ e.err) : best W ≤ 1/2 := by
  refine best_le (by norm_num) ?_
  intro e h
  linarith only [he e h, Record.err_le (hw e h)]

theorem every_confidence [Nonempty Ω] [∀ i, Nonempty (n i)]
    (slots : Ω → Finset ι) (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) :
    ∃ d, Available slots V X Y d ∧ d.valid ∧
      ∀ (m : ℕ) (e : Record), Run (Wide slots V X Y) m e →
        e.h ≤ 100*(d.copies m).h ∧
        ∀ ε ≤ (1/3:ℝ), e.err ≤ ε →
          (∀ k : ℕ, 7*m ≤ k → (1/2:ℝ)^k ≤ 2*ε → (d.copies (139*k)).err ≤ ε) ∧
          ((∀ b, Wide slots V X Y b → 1/4 ≤ b.err) → (d.copies (973*m)).err ≤ ε) := by
  obtain ⟨d,hd,hb⟩ := hundred slots hv hx hy
  have hvd := hd.valid hx hy
  have hw : ∀ e, Wide slots V X Y e → e.valid := fun _ he => he.valid hx hy
  refine ⟨d,hd,hvd,?_⟩
  intro m e he
  constructor
  · rw [Record.copies_h hvd]
    exact (he.bound hw).trans (boost (Record.range hvd) (best_spec hw).1 hb m)
  intro ε hε hu
  constructor
  · exact fun _ hk ha => cost hvd hw hb he hk hε hu (Or.inr ha)
  · intro hr
    rw [show 973*m = 139*(7*m) by ring]
    exact cost hvd hw hb he le_rfl hε hu (Or.inl (hard hw hr))

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
