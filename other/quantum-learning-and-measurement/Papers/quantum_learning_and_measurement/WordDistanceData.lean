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

public import Papers.quantum_learning_and_measurement.WordDistanceHellinger

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two attainable types of records
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision

/-- Fields of `Record` for the two attainable types of records: `alphabet`, `finite`, `p`, `q`. -/
structure Record where
  /-- `Record.alphabet` has type `Type`. -/
  alphabet : Type
  /-- `Record.finite` has type `Fintype alphabet`. -/
  finite : Fintype alphabet
  /-- `Record.p` has type `alphabet → ℝ`. -/
  p : alphabet → ℝ
  /-- `Record.q` has type `alphabet → ℝ`. -/
  q : alphabet → ℝ

attribute [instance] Record.finite

/-- `Record.h` is given by `distSq d.p d.q`. -/
def Record.h (d : Record) := distSq d.p d.q

/-- `Record.valid` is given by `Law d.p ∧ Law d.q`. -/
def Record.valid (d : Record) := Law d.p ∧ Law d.q

theorem Record.range {d : Record} (hd : d.valid) : d.h ∈ Icc (0:ℝ) 1 :=
  dist_range hd.1 hd.2
open Receiver.Decision

variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

variable [DecidableEq ι] {A : Type} [Fintype A]
  {H : A → Mat (∀ i, n i)} {G : ∀ i, n i → Mat (n i)}

/-- `sample` is given by `rp (H y) (Stream.tensor X)`. -/
def sample (X : ∀ i, Mat (n i)) (H : A → Mat (∀ i, n i)) (y : A) :=
  rp (H y) (Stream.tensor X)

/-- `pair` is given by `⟨A,inferInstance,sample X H,sample Y H⟩`. -/
def pair (X Y : ∀ i, Mat (n i)) (H : A → Mat (∀ i, n i)) : Record :=
  ⟨A,inferInstance,sample X H,sample Y H⟩

theorem sample_law (hx : ∀ i, proc (V i) (X i))
    (hp : ∀ y, (H y).PosSemidef) (ht : Stream.normalized V (∑ y, H y)) :
    Law (sample X H) := by
  refine ⟨fun y => rp_nonneg (hp y) (Stream.tensor_psd (fun i => (hx i).1)), ?_⟩
  have hh := congrArg Complex.re (ht X hx)
  simpa only [sample,rp,Matrix.sum_mul,trace_sum,Complex.re_sum,Complex.one_re] using hh

/-- Either read and store the independent records, or read a single bit
from a coherent product of local cross blocks. -/
def Fixed (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) (d : Record) : Prop :=
  (∃ G : ∀ i, n i → Mat (n i), (∀ i y, (G i y).PosSemidef) ∧
    (∀ i, tester (V i) (∑ y, G i y)) ∧ d = pair X Y (Stream.independent G)) ∨
  (∃ T Z u H K, WordBinary.Certificate V X Y T Z u H K ∧
    d = pair X Y (Stream.bitEffects H K))

theorem Fixed.valid {d : Record} (h : Fixed V X Y d) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) : d.valid := by
  rcases h with ⟨G,hg,ht,rfl⟩ | ⟨_,_,_,_,_,hc,rfl⟩
  · exact ⟨sample_law hx (Stream.independent_psd hg) (Stream.independent_normalized ht),
      sample_law hy (Stream.independent_psd hg) (Stream.independent_normalized ht)⟩
  · obtain ⟨hp,ht⟩ := hc.valid.bit_test
    exact ⟨sample_law hx hp ht,sample_law hy hp ht⟩

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
