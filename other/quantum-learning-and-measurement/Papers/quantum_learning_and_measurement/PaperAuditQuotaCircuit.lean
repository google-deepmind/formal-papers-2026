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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaComparison
public import Papers.quantum_learning_and_measurement.GateTetraReaderPanel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A quota bound for a circuit that can interleave all devices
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

/-- An upper bound on a quota event for a joint test. Devices are independent.
The candidate answers can have arbitrary correlations. -/
theorem charge_quota {E : Panel n} {X : Label → Mat Space} {s : ℝ}
    (he : admissibleOn memory E) (h : channelFault X s) (m : ℕ)
    (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) :
    v^m * pass X E m ≤ (1-s*(1-optimum)+s*(1-optimum)*v)^n := by
  have hu := cost_moment h he hv.1 hv.2
  rw [show v + (1-v)*rate s = 1-s*(1-optimum)+s*(1-optimum)*v by unfold rate; ring] at hu
  refine le_trans (expectation_bound h he.1 _ _ _ ?_) hu
  intro d
  split
  next hd => rw [mul_one]; exact pow_le_pow_of_le_one hv.1.le hv.2 hd
  next => rw [mul_zero]; exact pow_nonneg hv.1.le d

theorem single_binomial_bound {E : Panel n} {X : Label → Mat Space} {s : ℝ}
    (he : admissibleOn memory E) (h : channelFault X s) (hs : 0 < s) (hm : 0 < m) :
    ∃ k ≤ n, k ≤ m ∧
      pass X E m ≤ Real.sqrt (12*m+1) * mass n (s*(1-optimum)) k := by
  have he' : 0 < 1-optimum := by linarith only [error_bounds.1]
  have hc : s*(1-optimum) < 1 := by
    have hh := rate_pos h
    unfold rate at hh
    linarith
  exact comparison hm ⟨mul_pos hs he',hc⟩ (charge_quota he h m)

/-- Abbreviation for `choiOp (gate j)`. -/
abbrev ideal (j : Label) := choiOp (gate j)

theorem recorded_upper {p : Report n} (hp : runLab p) (m : ℕ) :
    ∃ k ≤ n, k ≤ m ∧ boxRate p ideal ideal m ≤
      Real.sqrt (12*m+1) * ((n.choose k : ℝ) * (1-optimum)^k * optimum^(n-k)) := by
  rcases m.eq_zero_or_pos with rfl|hm
  · refine ⟨0,Nat.zero_le _,le_rfl,?_⟩
    simpa [ideal] using recorded_circuit hp
  obtain ⟨E,he,hl⟩ := lab_law hp
  have hv : ∀ j, Channel (ideal j) := fun j => unitary_channel _ (gate_valid j)
  rw [hl _ _ hv hv]
  obtain ⟨k,hk,hl',hu⟩ := single_binomial_bound he clean one_pos hm
  refine ⟨k,hk,hl',?_⟩
  change pass guess E m ≤ _
  simpa only [mass, one_mul, sub_sub_cancel] using hu

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
