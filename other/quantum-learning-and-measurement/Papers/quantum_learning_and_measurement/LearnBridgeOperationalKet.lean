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

public import Papers.quantum_learning_and_measurement.LearnBridgeIntertwine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The actual Schrödinger propagator followed by final processing
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
open Probe Volterra Joint
namespace Setting
variable (S : Setting H G) (M : Bath E a) {l b r t : ℝ}

/-- `send` is given by `action (ContinuousLinearMap.id ℂ E) A`. -/
def send (A : H →L[ℂ] G) : Joint E H →L[ℂ] Joint E G :=
  action (ContinuousLinearMap.id ℂ E) A

theorem send_atom (A : H →L[ℂ] G) (v : E) (u : H) :
    send A (atom v u) = atom v (A u) := action_atom _ _ _ _

theorem send_bound {A : H →L[ℂ] G} (hA : ‖A‖ ≤ 1) : ‖send (E := E) A‖ ≤ 1 :=
  (action_bound (ContinuousLinearMap.id ℂ E) A).trans ((mul_le_of_le_one_left
    (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hA)

theorem send_ket (K : Letters n) (x : Times n) :
    send S.accept (S.system.full.ket M K x) = S.ket M K x := by
  rw [full_ket,send_atom,map_smul]
  rfl

theorem send_word (ha : 0 ≤ a) (K : Letters n) (T : ℝ) :
    send S.accept (S.system.full.word T M K) = S.word T M K := by
  rw [word,word,← ContinuousLinearMap.integral_comp_comm _
    (S.system.full.ket_integrable ha T M K)]
  simp_rw [send_ket]

theorem send_layer (ha : 0 ≤ a) (T : ℝ) (n : ℕ) :
    send S.accept (S.system.full.vectorLayer T M n) = S.vectorLayer T M n := by
  simp only [vectorLayer,map_sum,send_word S M ha]

/-- `propagate` is given by `send S.accept (evolve (interaction S.system M) l r (atom v
S.system.e))`. -/
def propagate (l r : ℝ) (v : E) : Joint E G :=
  send S.accept (evolve (interaction S.system M) l r (atom v S.system.e))

/-- `mass` is given by `‖S.propagate M l r v‖^2`. -/
def mass (l r : ℝ) (v : E) := ‖S.propagate M l r v‖^2

theorem accepted_propagate (ha : 0 ≤ a) (hT : 0 ≤ T) :
    S.accepted T M = S.propagate M 0 T M.e := by
  have hh := (evolve_sum_apply (interaction_generator S.system M) hT
    (atom M.e S.system.e)).mapL (send S.accept)
  simp_rw [← layer_iter S.system M ha,send_layer S M ha] at hh
  exact (S.accepted_sum ha hT M).unique hh

theorem born_mass (ha : 0 ≤ a) (hT : 0 ≤ T) :
    S.born T M = S.mass M 0 T M.e := by
  rw [born,mass,accepted_propagate S M ha hT]

theorem born_le_one (ha : 0 < a) (hT : 0 ≤ T) :
    S.born T M ≤ 1 := by
  have hh := (S.system.full.accepted_sum ha.le hT M).mapL (send S.accept)
  simp_rw [send_layer S M ha.le] at hh
  have he := (S.accepted_sum ha.le hT M).unique hh
  rw [born,he]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((send S.accept).le_of_opNorm_le
    (send_bound S.small) _) 2).trans ?_
  rw [one_mul]
  exact (full_born S.system M ha hT).le


end Setting
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
