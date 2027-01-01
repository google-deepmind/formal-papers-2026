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

public import Papers.quantum_learning_and_measurement.GateTetraEquivalence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The trace identities at both turns of an individual device
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

/-- `preceding` is given by `Channel X ∧ ∀ u v : Port, ∀ a b : D, (∑ r : D, Z (u,(r,a)) (v,(r,b)))
= (1:Mat D) a b * X u v`. -/
def preceding (Z : Mat Space) (X : Mat Port) : Prop :=
  Channel X ∧ ∀ u v : Port, ∀ a b : D, (∑ r : D, Z (u,(r,a)) (v,(r,b))) =
    (1:Mat D) a b * X u v

theorem preceding_exists {Z : Mat Space} (h : memory Z) : ∃ X, preceding Z X := by
  obtain ⟨X,Y,hx,hy,e⟩ := matching_earlier (physical h).1
  refine ⟨X,hx,?_⟩
  intro u v a b
  simp only [device,traceOut_smul] at e
  have hh := congrFun (congrFun e (a,timesOne.symm u)) (b,timesOne.symm v)
  have hs : (∑ r : D, Y (r,a) (r,b)) = (1:Mat D) a b := congrFun (congrFun hy.2 a) b
  simp only [Matrix.smul_apply,smul_eq_mul,traceOut,
    submatrix_apply,times,timesOne,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,
    kroneckerMap_apply,of_apply] at hh
  rw [← Finset.mul_sum,hs] at hh
  exact (mul_left_cancel₀ (by norm_num : (9:ℂ) ≠ 0) hh).trans (mul_comm _ _)

/-- Depth in the trace identities at both turns of an individual device. -/
inductive Depth where | fresh | first | both

/-- `historyEntry` in the trace identities at both turns of an individual device. -/
def historyEntry (Z : Mat Space) (X : Mat Port) : Depth → Space → Space → ℂ
  | .fresh, _, _ => 1
  | .first, u, v => X u.1 v.1
  | .both, u, v => Z u v

/-- `takePort` in the trace identities at both turns of an individual device. -/
def takePort : Bool → Port → Space → Space
  | false, t, u => (t,u.2)
  | true, t, u => (u.1,t)

/-- `beforeCall` is given by `if k then .first else .fresh`. -/
def beforeCall (k : Bool) : Depth := if k then .first else .fresh
/-- `afterCall` is given by `if k then .both else .first`. -/
def afterCall (k : Bool) : Depth := if k then .both else .first

lemma read_history {Z : Mat Space} {X : Mat Port} (h : preceding Z X) (k : Bool)
    (u v : Space) (a b : D) :
    (∑ r : D, historyEntry Z X (afterCall k)
      (takePort k (r,a) u) (takePort k (r,b) v)) =
    (1:Mat D) a b * historyEntry Z X (beforeCall k) u v := by
  cases k
  · rw [show beforeCall false = .fresh from rfl,historyEntry,mul_one]
    exact congrFun (congrFun h.1.2 a) b
  · exact h.2 u.1 v.1 a b

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
