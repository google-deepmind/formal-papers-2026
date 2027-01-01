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

public import Papers.quantum_learning_and_measurement.WordSelectionBinaryMenu

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing the local objectives before selecting a direction
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordBinary

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

lemma binary_score (I : Finset ι) (Z : ∀ i : I, Mat (n i)) (j : Fin 32) :
    (binary hv hx hy j).score I Z =
    Stream.binaryDirected (onWord I X) (onWord I Y) (root32 j) Z := by
  simp only [Menu.score, binary, Stream.binaryDirected, Stream.binaryObjective,
    Stream.binaryCharge, Stream.binaryContrast, onWord, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  set x := ∑ i : I, (root32 j * ((Y i - X i) * Z i).trace).re
  set y := ∑ i : I, (1 - rp (mid (X i) (Y i)) (Z i))
  rw [show 1 + 32/11 * y = 32/11 * (11/32 + y) by ring, mul_div_mul_left _ _ (by norm_num)]

variable (O : Scheduler slots α) (F : ∀ j, Local (binary hv hx hy j))

/-- `contrast` has type `ℝ` in summing the local objectives before selecting a direction. -/
def contrast (s : ℕ) (j : Fin 32) : ℝ :=
  let I := slots ((F j).chosen O s)
  Stream.binaryScore (onWord I X) (onWord I Y) ((F j).setting O s)

theorem directed (hm : ∀ w, (slots w).card ≤ m) (hs : 1 + 6 * (m : ℝ) ≤ factor s)
    (w : Ω) (b : ∀ i : slots w, Mat (n i)) (hb : ∀ i : slots w, cross (S i) (b i))
    (j : Fin 32) :
    128 / 129 * (α * Stream.binaryDirected (onWord (slots w) X)
      (onWord (slots w) Y) (root32 j) b) ≤ contrast hv hx hy O F s j := by
  have h := ((F j).guarantee O hm hs w b hb).2
  rw [binary_score, binary_score] at h
  refine h.trans (Stream.binaryDirected_le_score (V := onWord (slots ((F j).chosen O s)) S) ?_ ?_
      ?_ _)
  · exact fun i => hx i
  · exact fun i => hy i
  · exact (F j).valid O s

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
