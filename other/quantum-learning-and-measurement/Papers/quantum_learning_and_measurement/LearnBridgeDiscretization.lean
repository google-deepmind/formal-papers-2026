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

public import Papers.quantum_learning_and_measurement.LearnBridgeApply
public import Papers.quantum_learning_and_measurement.LearnBridgeChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pointwise finite-label approximation of strongly measurable operator products

A fixed countable family suffices at each step. Use all vectors output by
the previously approximated suffix on all its finite alphabets.
-/

open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*}
  {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, MeasurableSpace (X i)]

/-- `pointwise` is given by `∀ i v, StronglyMeasurable (fun x => A i x v)`. -/
def pointwise (A : Chain X E) :=
  ∀ i v, StronglyMeasurable (fun x => A i x v)

/-- Abbreviation for `∀ i, Label (X i)`. -/
abbrev Labels (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)] :=
  ∀ i, Label (X i)

/-- Abbreviation for `∀ i, Fin (L i).m`. -/
abbrev Cols (L : Labels X) := ∀ i, Fin (L i).m

/-- `encode` is given by `fun i => (L i).code (x i)`. -/
def encode (L : Labels X) (x : ∀ i, X i) : Cols L := fun i => (L i).code (x i)

/-- `restrictChain` is given by `fun i j => A i ((L i).read j)`. -/
def restrictChain (A : Chain X E) (L : Labels X) :
    Chain (fun i => Fin (L i).m) E :=
  fun i j => A i ((L i).read j)

variable {A : Chain X E}

theorem restrict_contract (ha : Contracts A) (L : Labels X) :
    Contracts (restrictChain A L) := fun i j => ha i ((L i).read j)

theorem run_approx (ha : Contracts A) (hm : pointwise A) (w : E n) :
    ∃ L : ℕ → Labels X, ∀ x,
      Tendsto (fun k => run (restrictChain A (L k)) w (encode (L k) x)) atTop
        (𝓝 (run A w x)) := by
  induction n generalizing E with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i, fun x => ?_⟩
    simp only [run]
    exact tendsto_const_nhds
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih (A := rest A) (fun i => ha i.succ) (fun i => hm i.succ) w
    let J := Σ k, Cols (L k)
    let v := fun j : J => run (restrictChain (rest A) (L j.1)) w j.2
    obtain ⟨M, hM⟩ := approximate
      (f := fun j : J => fun x => A 0 x (v j)) (fun j => hm 0 (v j))
    refine ⟨fun k => Fin.cons (M k) (L k), fun x => ?_⟩
    simp only [run]
    apply moving (ha 0 (x 0)) (fun k => ha 0 ((M k).snap (x 0))) (hL (Fin.tail x))
    intro j
    exact hM ⟨j, encode (L j) (Fin.tail x)⟩ (x 0)

theorem coefficient_approx (ha : Contracts A) (hm : pointwise A) (v : E 0) (w : E n) :
    ∃ L : ℕ → Labels X, ∀ x,
      Tendsto (fun k => coefficient (restrictChain A (L k)) v w (encode (L k) x)) atTop
        (𝓝 (coefficient A v w x)) := by
  obtain ⟨L, hL⟩ := run_approx ha hm w
  exact ⟨L, fun x => tendsto_const_nhds.inner (𝕜 := ℝ) (hL x)⟩


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
