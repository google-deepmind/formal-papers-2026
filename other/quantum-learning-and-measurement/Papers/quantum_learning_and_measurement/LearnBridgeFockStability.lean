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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockSupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact stabilization and the number-dependent bound
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
variable {u v : Space E}

theorem field_stable (f : E) (h : q < k) (hv : Supported q v) :
    field k f v = field (q+1) f v := by
  refine supported_ext ?_ hv
  intro n hn x
  change raiseOp k f (put n x) + lowerOp k f (put n x) =
    raiseOp (q+1) f (put n x) + lowerOp (q+1) f (put n x)
  rw [raise_put,raise_put,ite_eq_left (hn.trans_lt h),ite_eq_left (Nat.lt_succ_of_le hn)]
  cases n with
  | zero => rw [lower_ground,lower_ground]
  | succ n =>
    rw [lower_succ,lower_succ,ite_eq_left (by omega : n < k),ite_eq_left (by omega : n < q+1)]

theorem field_support_norm (f : E) (k : ℕ) (hv : Supported q v) :
    ‖field k f v‖ ≤ 2 * √(q+1:ℝ) * ‖f‖ * ‖v‖ := by
  rcases le_or_gt k q with h | h
  · refine (field k f).le_of_opNorm_le ((field_bound k f).trans ?_) _
    have : (k:ℝ) ≤ q+1 := by exact_mod_cast h.trans (Nat.le_succ q)
    gcongr
  rw [field_stable f h hv]
  exact (field (q+1) f).le_of_opNorm_le (by simpa using field_bound (q+1) f) _

theorem field_cut_stable (f : E) (h : q < k) :
    field k f * cut E q = field (q+1) f * cut E q := by
  apply ContinuousLinearMap.ext
  intro v
  exact field_stable f h (show Supported q (cut E q v) from
    congrArg (fun T : Op (Space E) => T v) (cut_idem q))

theorem field_cut_norm (f : E) (q k : ℕ) :
    ‖field k f * cut E q‖ ≤ 2 * √(q+1:ℝ) * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h : Supported q (cut E q v) := congrArg (fun T : Op (Space E) => T v) (cut_idem q)
  exact (field_support_norm f k h).trans (mul_le_mul_of_nonneg_left
    (((cut E q).le_of_opNorm_le (cut_norm _) _).trans_eq (one_mul _)) (by positivity))

theorem field_cut_support (f : E) (q k : ℕ) :
    cut E (q+1) * (field k f * cut E q) = field k f * cut E q := by
  apply ContinuousLinearMap.ext
  intro v
  exact field_support k f (show Supported q (cut E q v) from
    congrArg (fun T : Op (Space E) => T v) (cut_idem q))


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
