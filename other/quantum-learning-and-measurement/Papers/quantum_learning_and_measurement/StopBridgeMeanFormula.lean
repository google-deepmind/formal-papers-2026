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

public import Papers.quantum_learning_and_measurement.StopBridgeCounter

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {x y : Profile p} {k j : ℕ}

namespace Cutoff
variable (c : Cutoff y k)

theorem contracts (hy : Sorted y) : TailLE c.pool y := by
  intro j
  by_cases hj : j ≤ c.index
  · exact (c.tail_before hj).le
  by_cases hk : k ≤ j
  · rw [c.supported.tail_zero hk]
    exact tail_nonneg hy.nonneg _
  have hj' : c.index ≤ j := le_of_not_ge hj
  have hk' := lt_of_not_ge hk
  clear hj hk
  induction j, hj' using Nat.le_induction with
  | base => exact (c.tail_before le_rfl).le
  | succ j hj ih =>
    have hu : j < k := by omega
    have hv := hu.trans_le c.capacity
    have hh := ih hu
    rw [tail_cons c.pool hv,tail_cons y hv] at hh
    have ht : c.pool ⟨j,hv⟩ = c.level := by simp [pool,hu,not_lt.mpr hj]
    exact le_of_add_le_add_left ((add_le_add_left
      ((c.little hy ⟨j,hv⟩ hj).trans_eq ht.symm) _).trans hh)

theorem minimum (hy : Sorted y) (hj : j < k) :
    IsLeast {z : ℝ | ∃ l ≤ j, z = ((k-j:ℕ):ℝ) * mean y k l} (tail c.pool j) := by
  constructor
  · by_cases hh : j ≤ c.index
    · exact ⟨j,le_rfl,(c.tail_before hh).trans (mean_mul y hj).symm⟩
    · exact ⟨c.index,le_of_not_ge hh,c.tail_flat (le_of_not_ge hh)⟩
  rintro z ⟨l,hl,rfl⟩
  rw [← mean_mul c.pool hj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (c.supported.average (c.sorted hy) c.capacity hl hj).trans ?_
  exact div_le_div_of_nonneg_right (c.contracts hy l) (by positivity)

end Cutoff

theorem Counter.shrinks (a : Counter p) (k : ℕ) :
    TailLE (a.step k).x (boost a.x) := by
  change TailLE (a.next k) _
  unfold Counter.next
  split
  · exact Cutoff.contracts _ a.sorted.boost
  exact tail_mono (fun i => (boost_pos a.x i).le)

theorem Counter.keeps_full (a : Counter p) (hk : p ≤ k) :
    (a.step k).x = boost a.x := by
  have hh : Supported (boost a.x) (min p k) := by
    rw [min_eq_left hk]
    exact Supported.full _
  have he (j : ℕ) : tail (a.step k).x j = tail (boost a.x) j :=
    le_antisymm (a.shrinks k j) (a.step_tail k a.sorted.boost hh (fun _ => le_rfl) j)
  funext i
  have h := he i.val
  rw [tail_cons _ i.isLt,tail_cons (boost a.x) i.isLt,he] at h
  exact add_right_cancel h

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
