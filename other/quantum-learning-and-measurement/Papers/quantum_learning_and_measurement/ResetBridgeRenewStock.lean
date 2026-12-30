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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewTree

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

/-- `permutations` is given by `{l | (l : Multiset ℕ) = B}`. -/
def permutations (B : Multiset ℕ) : Set (List ℕ) := {l | (l : Multiset ℕ) = B}

theorem realize_stock (hb : Positive B) (he : B.sum = m) :
    ∃ u : Prices.Tree, Stock B u ∧ u.allowed = permutations B ∧ u.Whole m := by
  obtain ⟨u,hu⟩ := hb.tree
  exact ⟨u,hu,Set.ext hu,he ▸ hu.whole⟩

theorem legal_stock (hb : Positive B) (he : B.sum = m) :
    Schedules m (permutations B) := by
  obtain ⟨u,_,ha,hu⟩ := realize_stock hb he
  exact ha ▸ schedules hu

theorem stock_energy (hb : Positive B) : greatest (permutations B) = energy B := by
  obtain ⟨u,hb,ha,_⟩ := realize_stock hb rfl
  rw [← ha,declared_eq,hb.fixed_cost]

theorem fixed_bound (hb : Positive B) (he : B.sum = m) :
    F m (permutations B) / greatest (permutations B) ≤ rho m := by
  obtain ⟨u,hb,ha,hu⟩ := realize_stock hb he
  rw [← ha,stopped_eq hu,declared_eq]
  exact (fixed_max m).2 ⟨B,u,he,hb,rfl⟩

theorem stock_phase (hm : 2 ≤ m) :
    Real.log m / 4 - 15/2 ≤ F m (permutations (sharpStock m)) /
      greatest (permutations (sharpStock m)) := by
  obtain ⟨u,hb,ha,hu⟩ := realize_stock (sharp_positive hm) (sharp_sum m)
  rw [← ha,stopped_eq hu,declared_eq]
  exact sharp_ratio hm hb

theorem stock_sharp (hm : 2 ≤ m) :
    |F m (permutations (sharpStock m)) / greatest (permutations (sharpStock m)) -
      Real.log m / 4| ≤ 15/2 := by
  refine abs_le.mpr ⟨by linarith only [stock_phase hm],?_⟩
  have hh := (abs_le.mp (fixed_sharp hm)).2
  linarith only [hh,fixed_bound (sharp_positive hm) (sharp_sum m)]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
