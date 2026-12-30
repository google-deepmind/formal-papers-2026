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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaNoise
public import Papers.quantum_learning_and_measurement.PaperAuditRotationEvery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A million devices with up to a hundred mistakes
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

open Set Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra QuantumLearning.Reset.Ports

variable {n m : ℕ}

open QuantumLearning.PaperAudit.Rotations

variable {X : Label → Mat Space} {s : ℝ}

theorem all_lengths (h : channelFault X s) (hs : 0.99999 ≤ s) (n : ℕ) :
    1 - pass X (built effect : Panel n) (n/10000) ≤ (0.246:ℝ)^(n/10000+1) ∧
    ∀ E : Panel n, admissibleOn memory E → pass X E (n/10000) ≤ (0.895:ℝ)^(n/10000) := by
  refine ⟨?_,fun _ he => sequential_bound h hs he (Nat.mul_div_le _ _)⟩
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^(n/10000+1) by positivity)
  rw [← mul_pow]
  exact tester_bound h hs (by omega) _

theorem full_blocks (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ) :
    1 - pass X (built effect : Panel (10000*m)) m ≤ (0.246:ℝ)^m / 10 ∧
    ∀ E : Panel (10000*m), admissibleOn memory E → pass X E m ≤ (0.895:ℝ)^m := by
  refine ⟨?_,fun _ he => sequential_bound h hs he le_rfl⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^m by positivity)
  have h₀ := tester_bound h hs (n:=10000*m) (q:=m) le_rfl m
  rw [pow_succ, mul_pow] at h₀
  exact le_trans (le_of_eq (by ring)) h₀

theorem circuit_rates (m : ℕ)
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*m)) ∧
    1 - pass X (built effect : Panel (10000*m)) m ≤ (0.246:ℝ)^m / 10 ∧
    ∀ p : Report (10000*m), runLab p →
      boxRate p (atRate A f) (atRate B g) m ≤ (0.895:ℝ)^m := by
  have H := full_blocks (smaller_faults A B hA hB f g hf hg) (by norm_num) m
  refine ⟨joint_list _,H.1,?_⟩
  intro p hp
  obtain ⟨E,he,hl⟩ := lab_law hp
  rw [hl _ _ (channel A hA f hf) (channel B hB g hg)]
  exact H.2 _ he

private lemma numerical_rates (m : ℕ) (x y : ℝ)
    (hx : (0.246 : ℝ) ^ m / 10 < x) (hy : (0.895 : ℝ) ^ m < y)
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*m)) ∧
    1 - pass X (built effect : Panel (10000*m)) m < x ∧
    ∀ p : Report (10000*m), runLab p →
      boxRate p (atRate A f) (atRate B g) m < y := by
  obtain ⟨h₁,h₂,h₃⟩ := circuit_rates m A B hA hB f g hf hg
  exact ⟨h₁,h₂.trans_lt hx,fun p hp => (h₃ p hp).trans_lt hy⟩

/-- Rates may depend on the call and on the label. Earlier outcomes may
influence the order in which the circuit calls the million devices. -/
theorem million_calls
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*100)) ∧
    1 - pass X (built effect : Panel (10000*100)) 100 < (2:ℝ)/10^62 ∧
    ∀ p : Report (10000*100), runLab p →
      boxRate p (atRate A f) (atRate B g) 100 < (1:ℝ)/65000 :=
  numerical_rates 100 _ _ million_discount.2 million_discount.1 A B hA hB f g hf hg

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
