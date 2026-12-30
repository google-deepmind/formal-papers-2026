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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewMenu

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

/-- `duration` is given by `i.val + 1`. -/
def duration (i : Fin m) := i.val + 1

/-- `Choice` is given by `(∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i, ¬ (after L (duration i)).Nonempty →
q i = 0`. -/
def Choice (L : Set (List ℕ)) (q : Fin m → ℝ) :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i, ¬ (after L (duration i)).Nonempty → q i = 0

lemma survival_finite (q : Fin m → ℝ) (i : Fin m) :
    tailMass q i.castSucc = survival q duration i.val := by
  have ht : (past i.castSucc)ᶜ = univ.filter (fun j => i ≤ j) := by
    ext j
    simp [mem_past]
  rw [tailMass,ht,sum_filter,survival]
  exact sum_congr rfl fun j _ => by simp only [duration,Fin.le_def,Nat.lt_succ_iff]

lemma signal (γ : Angle) (ha : available m L) (q : Fin m → ℝ) :
    (menu γ ha).signal q = γ.θ * gain q duration m := by
  rw [gain,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  exact sum_congr rfl fun i _ => congrArg (γ.θ * ·) (congrArg Real.sqrt (survival_finite q i))

/-- `result` is given by `(γ.θ * gain q duration m)^2 + ∑ i, q i * (design γ (m-duration i) (after
L (duration i))).info`. -/
def result (γ : Angle) (L : Set (List ℕ)) (q : Fin m → ℝ) :=
  (γ.θ * gain q duration m)^2 +
    ∑ i, q i * (design γ (m-duration i) (after L (duration i))).info

theorem best (γ : Angle) (ha : available m L) :
    (∃ q : Fin m → ℝ, Choice L q ∧ (design γ m L).info = result γ L q) ∧
    ∀ q : Fin m → ℝ, Choice L q → result γ L q ≤ (design γ m L).info := by
  rw [unfold_design γ ha]
  have hr := Tree.info_max (menu γ ha) (fun i : Fin m =>
    design γ (m-duration i) (after L (duration i)))
  refine ⟨?_,?_⟩
  · obtain ⟨q,hq,he⟩ := hr.1
    let q' : Fin m → ℝ := q
    refine ⟨q',hq,?_⟩
    rw [result,← signal γ ha]
    exact he
  · intro q hq
    rw [result,← signal γ ha]
    exact hr.2 q hq

/-- `atEnd` is given by `F (m-n) (after L n)`. -/
def atEnd (m : ℕ) (L : Set (List ℕ)) (n : ℕ) := F (m-n) (after L n)

/-- `objective` is given by `gain q duration m ^ 2 + ∑ i, q i * atEnd m L (duration i)`. -/
def objective (L : Set (List ℕ)) (q : Fin m → ℝ) :=
  gain q duration m ^ 2 + ∑ i, q i * atEnd m L (duration i)

lemma unit_result (L : Set (List ℕ)) (q : Fin m → ℝ) :
    result unitAngle L q = objective L q := by
  rw [result,show unitAngle.θ = 1 by rfl,one_mul]
  rfl

theorem bellman (ha : available m L) :
    (∃ q : Fin m → ℝ, Choice L q ∧ F m L = objective L q) ∧
      ∀ q : Fin m → ℝ, Choice L q → objective L q ≤ F m L := by
  have he := best unitAngle ha
  simp only [unit_result] at he
  exact he

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
