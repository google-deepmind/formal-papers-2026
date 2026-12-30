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

public import Papers.quantum_learning_and_measurement.GateTetraBranching
public import Papers.quantum_learning_and_measurement.GateTetraMillion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every adaptively interleaved circuit is normalized on independent two-turn processes
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

/-- `rootWire` is given by `Matrix.of fun _ j => if j = (fun _ => ((0,0),(0,0))) then 1 else 0`.
-/
def rootWire (n : ℕ) : Matrix Unit (ListSpace n) ℂ :=
  Matrix.of fun _ j => if j = (fun _ => ((0,0),(0,0))) then 1 else 0

/-- `interleaved` is given by `Branch n (fun _ => .fresh) (rootWire n) E`. -/
def interleaved (E : Panel n) := Branch n (fun _ => .fresh) (rootWire n) E

lemma mass_start (Z : Fin n → Mat Space) (X : Fin n → Mat Port) :
    mass (rootWire n) (logbook Z X (fun _ => .fresh)) = 1 := by
  simp [mass,Matrix.trace,Matrix.mul_apply,rootWire,logbook_empty]

theorem all_orders {E : Panel n} (h : interleaved E) : admissibleOn memory E := by
  refine ⟨branch_positive h,fun Z hz => ?_⟩
  choose X hx using fun j => preceding_exists (hz j)
  rw [rp,branch_mass hx h,mass_start]
  rfl

theorem circuit_score {E : Panel n} (h : interleaved E) :
    listScore E ≤ optimum^n := upper_list (all_orders h)

theorem circuit_rate {X : Label → Mat Space} {s : ℝ}
    (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ)
    (E : Panel (10000 * m)) (he : interleaved E) :
    pass X E m ≤ (0.93:ℝ)^m := ordinary_accuracy h hs m (all_orders he)

private lemma circuit_target {X : Label → Mat Space} {s : ℝ}
    (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ)
    (t : ℝ) (ht : (0.93 : ℝ) ^ m < t) :
    ∀ E : Panel (10000*m), interleaved E → pass X E m < t :=
  fun E he => (circuit_rate h hs m E he).trans_lt ht

theorem circuit_million {X : Label → Mat Space} {s : ℝ}
    (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ) (hm : m = 100) :
    ∀ E : Panel (10000*m), interleaved E → pass X E m < 0.001 :=
  circuit_target h hs m 0.001 (by rw [hm]; norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
