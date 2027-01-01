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

public import Papers.quantum_learning_and_measurement.WordDistanceControl

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A comparison with arbitrary normalized families of word measurements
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

omit [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem ends (X Y : ∀ i, Mat (n i)) :
    segment X Y 0 = X ∧ segment X Y 1 = Y := by
  constructor <;> funext i <;> simp [segment,blend]

theorem bounded [Nonempty Ω] [∀ i, Nonempty (n i)] (h : Test slots V H)
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hr : r ∈ Icc (0 : ℝ) (1 / 100))
    (hh : ∀ d, Available slots V X Y d → d.h ≤ r) :
    (both slots H X Y).h ≤ 4800/49*r := by
  let p := fun (a : Σ w, A w) t => output slots H (segment X Y t) a
  have hb : PathBound p r := by
    refine ⟨hr.1,smooth slots H X Y,fun _ ht => lawful h hx hy ht,?_,?_⟩
    · intro t ht a
      exact h.null_deriv ht (process hx hy) (diff X Y t) a.1 a.2
    · intro t ht
      rw [info,Fintype.sum_sigma]
      exact upper h hv hx hy ht hr hh
  have hd := hb.distance
  unfold p at hd
  rw [(ends X Y).1,(ends X Y).2] at hd
  exact hd

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
