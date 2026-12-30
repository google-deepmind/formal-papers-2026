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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoisePeriod

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Repeating a single ordinary interrogation and reconstructing its record
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


/-- Repeat in repeating a single ordinary interrogation and reconstructing its record. -/
inductive Repeat (Q : Bool → ℝ → ℝ) :
    ℕ → {Ω : Type} → [Fintype Ω] → (Ω → ℝ → ℝ) → Prop
  | nil : Repeat Q 0 (fun _ : Unit => fun _ => 1)
  | append {r : ℕ} {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}
      (h : Repeat Q r P) : Repeat Q (r+1) (pair Q P)

variable {Q : Bool → ℝ → ℝ} {n r : ℕ}

theorem Repeat.realized (Q : Bool → ℝ → ℝ) (r : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ), Repeat Q r P := by
  induction r with
  | zero => exact ⟨Unit,inferInstance,_,.nil⟩
  | succ r ih =>
    obtain ⟨Ω,fo,P,hp⟩ := ih
    exact ⟨Σ _ : Bool, Ω,inferInstance,_,.append hp⟩

theorem Repeat.plan (h : Repeat Q r P) (hn : 0 < n) (hl : n ≤ L)
    (hq : Experiment v n Q) (hb : ∀ i, Q i 0 = 1 / 2) :
    Plan v L (r*n) P := by
  induction h with
  | nil => rw [Nat.zero_mul]; exact .done
  | append _ ih => rw [Nat.succ_mul,Nat.add_comm];exact Plan.next hn hl hq hb ih

theorem Repeat.independent (h : Repeat Q r P) (hq : Law Q) :
    Law P ∧ StopFilter.information P = (r:ℝ)*StopFilter.information Q := by
  induction h with
  | nil => exact ⟨done_law,by simp [StopFilter.information,StopFilter.contribution]⟩
  | append _ ih =>
    refine ⟨hq.chain (P:=fun _ => _) (fun _ => ih.1),?_⟩
    rw [pair_info hq ih.1,ih.2,Nat.cast_succ]
    ring

theorem Visible.period_run (hv : Visible v) (L : ℕ) :
    ∃ Q : Bool → ℝ → ℝ, Basis v (period L v) Q ∧ (∀ i, Q i 0 = 1/2) ∧
      StopFilter.information Q = (period L v:ℝ) * price L v := by
  obtain ⟨Q,hq,he,hb⟩ := hv.ordinary (period L v)
  exact ⟨Q,hq,hb,he.trans (full_reward _ _)⟩

theorem Visible.repeated (hv : Visible v) (hl : 0 < L) (r : ℕ) :
    ∃ (Q : Bool → ℝ → ℝ) (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Basis v (period L v) Q ∧ Repeat Q r P ∧ Plan v L (r*period L v) P ∧
        StopFilter.information P = (r:ℝ)*period L v*price L v := by
  obtain ⟨Q,hq,hb,he⟩ := hv.period_run L
  obtain ⟨Ω,fo,P,hp⟩ := Repeat.realized Q r
  refine ⟨Q,Ω,fo,P,hq,hp,hp.plan (hv.period_positive hl) (period_le _ _) hq.experiment hb,?_⟩
  rw [(hp.independent (hq.experiment.law hv)).2,he,mul_assoc]

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
