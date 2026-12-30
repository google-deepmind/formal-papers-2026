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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledNormalization

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two-call tester compared with every total-budget laboratory
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports QuantumLearning.PaperAudit.Rotations
    QuantumLearning.PaperAudit.Quota
private lemma finite_pair (m : ℕ) (x y z : ℝ)
    (hx : (0.246 : ℝ) ^ m / 10 < x) (hy : (0.9101 : ℝ) ^ m < y) (hz : (0.9575 : ℝ) ^ m < z)
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*m)) ∧
    1 - pass X (built effect : Panel (10000*m)) m < x ∧
    ∀ q : ℕ, ∀ p : Law (10000*m), Run q p →
      (q ≤ 20000*m → within p m < y) ∧
      (q ≤ 20010*m → within p m < z) := by
  have ht := circuit_rates m A B hA hB f g hf hg
  refine ⟨ht.1,ht.2.1.trans_lt hx,?_⟩
  intro q p h
  constructor
  · intro hq
    exact (shared (m:=m) (from_lab h) (by omega) le_rfl).trans_lt hy
  · intro hq
    exact (extra (m:=m) (from_lab h) (by omega) le_rfl).trans_lt hz

/-- The general tester still makes two calls per label. The laboratory
may spend all its calls on a single label and may see every fault flag. -/
theorem million_shared
    (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel (10000*100)) ∧
    1 - pass X (built effect : Panel (10000*100)) 100 < (2:ℝ)/10^62 ∧
    ∀ q : ℕ, ∀ p : Law (10000*100), Run q p →
      (q ≤ 2000000 → within p 100 < 1/12000) ∧
      (q ≤ 2001000 → within p 100 < 1/75) :=
  finite_pair 100 _ _ _ million_discount.2 (by norm_num) (by norm_num) A B hA hB f g hf hg

theorem limits (n : ℕ) (A B : Label → Mat GateTetra.Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 0.000005) :
    let X := fun j => atRate A f j ⊗ₖ atRate B g j
    admissibleOn single (built effect : Panel n) ∧
    1 - pass X (built effect : Panel n) (n/10000) ≤ (0.246:ℝ)^(n/10000+1) ∧
    ∀ q : ℕ, ∀ p : Law n, Run q p →
      (q ≤ 2*n → within p (n/10000) ≤ (0.9101:ℝ)^(n/10000)) ∧
      (q ≤ 2*n+18*(n/10000) → within p (n/10000) ≤ (0.997:ℝ)^(n/10000)) := by
  have ht := all_lengths (smaller_faults A B hA hB f g hf hg) (by norm_num) n
  exact ⟨joint_list _,ht.1,fun _ _ h => ⟨accuracy h,
    fun hq => more (from_lab h) hq (Nat.mul_div_le _ _)⟩⟩

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
