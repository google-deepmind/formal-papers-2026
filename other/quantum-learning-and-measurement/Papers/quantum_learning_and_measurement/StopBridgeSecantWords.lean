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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantRows

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}
open WordFamily
variable {a : ι → Type} {S : Finset ι} {i : ι}
variable [∀ j, Fintype (a j)] {Z' : ∀ j, Mat (a j)} {G' : Time → ∀ j, Mat (a j)}

omit [∀ j, Fintype (a j)] in
theorem word [∀ j, Finite (a j)] (h : Close t u δ) (hk : 0 ≤ k)
    (hs : ∀ j ∈ S, Contact (Z' j) (fun x => G' x j) t u δ k) :
    Contact (Stream.tensor (onWord S Z')) (fun x => Stream.tensor (onWord S (G' x)))
      t u δ ((4*k)^S.card) := by
  let _ : ∀ j, Fintype (a j) := fun j => Fintype.ofFinite (a j)
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : (fun x => Stream.tensor (onWord ∅ (G' x))) =
        fun _ => Stream.tensor (onWord ∅ Z') := funext fun _ => empty_tensor _ _
    rw [he,card_empty,pow_zero]
    apply Contact.constant h.pos.le
    exact Stream.tensor_psd fun j => (hs j j.prop).positive
  | @insert i T hi ih =>
    have hf := hs i (mem_insert_self i T)
    have hp := ih fun j hj => hs j (mem_insert_of_mem hj)
    have hq := (hf.tensor hp h hk (pow_nonneg (by positivity) _)).relabel (fields a i T)
    rw [card_insert_of_notMem hi,pow_succ']
    simp_rw [insert_tensor hi]
    exact hq

variable [∀ j, DecidableEq (a j)]

omit [∀ j, Fintype (a j)] in
theorem unit_word [∀ j, Finite (a j)] (h : Close t u δ) (hk : 1 ≤ k) {m : ℕ} (hm : S.card ≤ m)
    (hs : ∀ j ∈ S, Contact (1 : Mat (a j)) (fun x => G' x j) t u δ k) :
    Contact (1:Mat (Row a S)) (fun x => Stream.tensor (onWord S (G' x)))
      t u δ ((4*k)^m) := by
  let _ : ∀ j, Fintype (a j) := fun j => Fintype.ofFinite (a j)
  have hw := word (Z':=fun _ => 1) h (zero_le_one.trans hk) hs
  have hh : Stream.tensor (onWord S (fun j => (1 : Mat (a j)))) = 1 := Stream.tensor_one
  rw [hh] at hw
  exact hw.widen h.pos.le (pow_le_pow_right₀ (by linarith only [hk]) hm)

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
