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

public import Papers.quantum_learning_and_measurement.RetryObserved

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A channel-uniform error and query bound on the actual protocol -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

variable {n : ℕ} {J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)
  {k : ℝ} (hk : w k < x) (i : Fin n)

/-- `singleTrial` is given by `observedTrial F z (probe hk i true) (z i)`. -/
def singleTrial : Trial := observedTrial F z (probe hk i true) (z i)

/-- `reserveCap` is given by `rate k + (2+rate k)*noise`. -/
def reserveCap (k : ℝ) : ℝ := rate k + (2+rate k)*noise

lemma charge_identity (a : Reply) :
    noise*((3:ℝ)-remains 1 a) = 2*noise + used a * noise := by
  rcases a with ⟨b,j⟩
  cases b <;> norm_num [remains,used] <;> ring

lemma damage_probe {f : Reply → ℝ} (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    Circuit.val F noise z (probe hk i true) seed f ≤
    Circuit.val F 0 z (probe hk i true) seed f + (2+rate k)*noise := by
  have h := Circuit.damage F z noise_range _ seed hf _ (probe_fits hk i)
  rw [Nat.cast_ofNat] at h
  simp_rw [charge_identity] at h
  rw [Circuit.val_add,Circuit.val_add _ _ _ _ _ (fun _ => 2*noise),Circuit.val_const,
    seed_one,one_mul,Circuit.val_mul,clean_retry] at h
  linarith

theorem single_error : (singleTrial F z hk i).errors ≤ errorCap k := by
  have h : ∀ u, missed (z i) u ∈ Set.Icc (0:ℝ) 1 := by
    intro u
    unfold missed
    split <;> simp
  rw [singleTrial,trial_miss,errorCap,← clean_miss F z hk i]
  exact damage_probe F z hk i h

theorem single_retry : (singleTrial F z hk i).retries ≤ reserveCap k := by
  have h : ∀ u, used u ∈ Set.Icc (0:ℝ) 1 := by
    intro u
    unfold used
    split <;> simp
  rw [singleTrial,trial_use]
  have H := damage_probe F z hk i h
  rw [clean_retry] at H
  exact H

/-- `allTrials` is given by `L.map (singleTrial F z hk)`. -/
def allTrials (L : List (Fin n)) : List Trial := L.map (singleTrial F z hk)

lemma all_length (L : List (Fin n)) : (allTrials F z hk L).length = L.length :=
  List.length_map _

theorem all_limit {p q : ℝ} (L : List (Fin n)) (hp : errorCap k ≤ p)
    (hq : reserveCap k ≤ q) : Limited (allTrials F z hk L) p q := by
  intro P hP
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
  exact ⟨(single_error F z hk i).trans hp,(single_retry F z hk i).trans hq⟩

lemma cost242 : reserveCap 242 < 95/10000 := by
  unfold reserveCap noise
  linarith [box242.2]

lemma cost186 : reserveCap 186 < 57/10000 := by
  unfold reserveCap noise
  linarith [box186.2]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
