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

public import Papers.quantum_learning_and_measurement.RetryProbe

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Recovering the four-column Born calculation from the running program -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

variable {n : ℕ} {J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)

lemma last_value (i : Fin n) (v : Ket) (f : Reply → ℝ) :
    Circuit.val F 0 z (lateCall i true) v f =
      weight (complement * (tick (z i) * v)) * f (true,0) +
        ∑ j, Complex.normSq ((frameᴴ * (tick (z i) * v)) j ()) * f (true,j) := by
  simp only [lateCall,ite_true,Circuit.val_clean,Circuit.val,Fintype.sum_option,
    endRead,announce,Option.getD_none,Option.getD_some,row_prob]

lemma late_value {k : ℝ} (hk : w k < x) (i : Fin n) (f : Reply → ℝ) :
    Circuit.val F 0 z (lateCall i true)
      (again k * (post * slot (z i))) f = rate k * f (true,z i) := by
  rw [← Matrix.mul_assoc (again k) post,last_value,third_vector,← Matrix.mul_assoc complement,
    (retry_readout k).2,Matrix.zero_mul,weight_zero,zero_mul,zero_add]
  have hh (j : Label) : Complex.normSq ((frameᴴ * (call (again k * post) *
      slot (z i))) j ()) = if j=z i then rate k else 0 := by
    rw [← Matrix.mul_assoc,select_slot,third_law hk]
  simp [hh]

lemma probe_clean {k : ℝ} (hk : w k < x) (i : Fin n) (f : Reply → ℝ) :
    Circuit.val F 0 z (probe hk i true) seed f =
      rate k * f (true,z i) +
      ∑ j, Complex.normSq ((guess k * post) j (z i)) * f (false,j) := by
  rw [probe,Circuit.val_clean,Circuit.val,Fintype.sum_unique,Circuit.val_clean]
  change Circuit.val F 0 z (splitGate hk i true)
    (tick (z i) * (step * (tick (z i) * seed))) f = _
  rw [second_vector,splitGate,Circuit.val,Fintype.sum_option,Fintype.sum_option]
  simp only [follow,splitRead,late_value F z hk,announce,Circuit.val,Option.getD_none,
    Option.getD_some,row_prob,← Matrix.mul_assoc rest post,← Matrix.mul_assoc (guess k) post,
        on_rest,Matrix.zero_mul,weight_zero,
    zero_mul,zero_add,select_slot]

/-- `missed` is given by `if a.2 = g then 0 else 1`. -/
def missed (g : Label) (a : Reply) : ℝ := if a.2 = g then 0 else 1
/-- `used` is given by `if a.1 then 1 else 0`. -/
def used (a : Reply) : ℝ := if a.1 then 1 else 0

theorem clean_miss {k : ℝ} (hk : w k < x) (i : Fin n) :
    Circuit.val F 0 z (probe hk i true) seed (missed (z i)) = cleanError k := by
  rw [probe_clean,← error_prob hk (z i)]
  simp only [missed,ite_true,mul_zero,zero_add,miss]
  apply Finset.sum_congr rfl
  intro j _
  rw [third_law hk]
  split <;> simp

theorem clean_retry {k : ℝ} (hk : w k < x) (i : Fin n) :
    Circuit.val F 0 z (probe hk i true) seed used = rate k := by
  rw [probe_clean]
  simp [used]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
