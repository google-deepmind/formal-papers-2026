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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoisePolicy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The adaptive optimum is attained by predetermined binary blocks
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


/-- `pair` is given by `chain (Ω:=fun _ => Ω) Q (fun _ => P)`. -/
def pair {ι Ω : Type} (Q : ι → ℝ → ℝ) (P : Ω → ℝ → ℝ) :=
  chain (Ω:=fun _ => Ω) Q (fun _ => P)

theorem pair_info {ι : Type} [Fintype ι] {Q : ι → ℝ → ℝ} (hq : Law Q) (hp : Law P) :
    StopFilter.information (pair Q P) =
      StopFilter.information Q + StopFilter.information P := by
  rw [pair,info_chain hq (fun _ => hp),← Finset.sum_mul,hq.total,one_mul]

/-- Plan in the adaptive optimum is attained by predetermined binary blocks. -/
inductive Plan (v : ℝ) (L : ℕ) : ℕ → {Ω : Type} → [Fintype Ω] → (Ω → ℝ → ℝ) → Prop
  | done : Plan v L 0 (fun _ : Unit => fun _ => 1)
  | next {n k : ℕ} (hn : 0 < n) (hl : n ≤ L)
      {Q : Bool → ℝ → ℝ} (hq : Experiment v n Q) (hb : ∀ i, Q i 0 = 1/2)
      {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}
      (hp : Plan v L k P) : Plan v L (n+k) (pair Q P)

theorem Plan.policy (h : Plan v L m P) : Policy v L m P := by
  induction h with
  | done => exact Policy.done
  | next hn hl hq _ _ ih => exact Policy.next hn hl hq (fun _ => ih)

theorem plan_optimal (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Plan v L m P ∧ StopFilter.information P = bellman v L m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨Unit,inferInstance,_,Plan.done,by
        simp [StopFilter.information,StopFilter.contribution,bellman_zero]⟩
    obtain ⟨n,hn,hL,hM,he⟩ := bellman_choice v hl hm
    obtain ⟨Ω,fΩ,P,hp,hP⟩ := ih (m-n) (Nat.sub_lt hm hn)
    obtain ⟨Q,hq,hQ,hb⟩ := hv.bit n
    refine ⟨Σ _ : Bool, Ω,inferInstance,pair Q P,?_,?_⟩
    · have hh := Plan.next hn hL hq hb hp
      rwa [Nat.add_sub_of_le hM] at hh
    · rw [pair_info (hq.law hv) (hp.policy.law hv),hP,hQ,← he]

theorem maximum (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    IsGreatest {a : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Policy v L m P ∧ StopFilter.information P = a} (bellman v L m) := by
  constructor
  · obtain ⟨Ω,fΩ,P,hp,he⟩ := plan_optimal hv hl m
    exact ⟨Ω,fΩ,P,hp.policy,he⟩
  · rintro _ ⟨_,_,_,hp,rfl⟩
    exact hp.upper hv

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
