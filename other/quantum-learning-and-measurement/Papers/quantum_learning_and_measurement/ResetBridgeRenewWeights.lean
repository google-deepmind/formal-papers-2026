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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewChoices

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}
open Prices Declared
variable {u : Prices.Tree} {a : Choices} {c : ℕ → Prices.Tree} {q : ℕ → ℝ}
  {p : Fin m → ℝ} {B : Multiset ℕ}

/-- `durationLaw` is given by `∑ i, if duration i = n then p i else 0`. -/
def durationLaw (p : Fin m → ℝ) (n : ℕ) := ∑ i, if duration i = n then p i else 0

lemma duration_sum (hp : Choice (Prices.Tree.node a c).allowed p) (f : ℕ → ℝ) :
    ∑ n ∈ a.set, durationLaw p n * f n = ∑ i, p i * f (duration i) := by
  simp only [durationLaw,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : duration i ∈ a.set
  · simp [hi]
  have hh := hp.2.2 i (mt (choice_after a c _).mp hi)
  simp [hh]

lemma duration_weights (hp : Choice (Prices.Tree.node a c).allowed p) :
    Weights a.set (durationLaw p) := by
  refine ⟨fun n _ => Finset.sum_nonneg fun i _ => ?_,?_⟩
  · split
    · exact hp.1 _
    exact le_rfl
  simpa only [_root_.mul_one,hp.2.1] using duration_sum hp (fun _ => 1)

lemma duration_reward (hp : Choice (Prices.Tree.node a c).allowed p) :
    gain p duration m ^ 2 = reward m a.set (durationLaw p) := by
  unfold gain reward survival spanSum Prices.reach
  congr 1
  refine Finset.sum_congr rfl (fun j _ => congrArg Real.sqrt ?_)
  simpa only [mul_ite,_root_.mul_one,mul_zero] using
    (duration_sum hp (fun n => if j < n then 1 else 0)).symm

theorem duration_objective (hp : Choice (Prices.Tree.node a c).allowed p) :
    objective (Prices.Tree.node a c).allowed p =
      reward m a.set (durationLaw p) +
        ∑ i ∈ a.set, durationLaw p i * F (m-i) (c i).allowed := by
  rw [objective,duration_reward hp,← duration_sum hp (atEnd m (Prices.Tree.node a c).allowed)]
  congr 1
  exact Finset.sum_congr rfl fun _ hi => by rw [atEnd,after_eq hi]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
