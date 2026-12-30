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

public import Papers.quantum_learning_and_measurement.StopBridgeLottery

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

variable {k h : ℕ} {y : Profile p}

theorem sum_stages (hh : h ≤ k) (hk : k ≤ p) (u v : ℝ) :
    (∑ i : Fin p, if i.val < h then 0 else if i.val < k then u else v) =
      (k-h:ℕ) * u + (p-k:ℕ) * v := by
  have he (i : Fin p) :
      (if i.val < h then 0 else if i.val < k then u else v) =
        (if i.val < k then u else 0) - (if i.val < h then u else 0) +
        (v - if i.val < k then v else 0) := by
    by_cases hi : i.val < h
    · simp [hi,hi.trans_le hh]
    · by_cases hj : i.val < k <;> simp [hi,hj]
  simp only [he,sum_add_distrib,sum_sub_distrib,front_sum,sum_const,card_fin,nsmul_eq_mul,
    min_eq_right hk,min_eq_right (hh.trans hk),Nat.cast_sub hh,Nat.cast_sub hk]
  ring

theorem tail_const (hh : h ≤ p) (v : ℝ) :
    tail (fun _ : Fin p => v) h = (p-h:ℕ)*v := by
  have he := sum_stages le_rfl hh v v
  rw [tail,sum_filter]
  simpa only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_add,ite_self,← not_lt,ite_not] using he

theorem tail_ite (f : Profile p) (h : ℕ) :
    (∑ i : Fin p, if i.val < h then 0 else f i) = tail f h := by
  simp only [tail,sum_filter,← not_lt,ite_not]

namespace Cutoff
variable (c : Cutoff y k)

/-- `fraction` is given by `y i / c.level`. -/
def fraction (i : Fin p) := y i / c.level

theorem fraction_sum (hy : ∀ i, 0 < y i) :
    tail c.fraction c.index = (k-c.index:ℕ) := by
  rw [tail]
  unfold fraction
  rw [← Finset.sum_div]
  change tail y c.index / c.level = _
  rw [div_eq_iff (c.level_pos hy).ne',level,mean_mul y c.inside]

theorem residual_sum (hy : ∀ i, 0 < y i) :
    tail (fun i => 1-c.fraction i) c.index = (p-k:ℕ) := by
  have hh := c.inside.le.trans c.capacity
  have he := c.fraction_sum hy
  have eq : tail (fun i => 1-c.fraction i) c.index =
      tail (fun _ : Fin p => 1) c.index - tail c.fraction c.index := by simp only [tail,
          sum_sub_distrib]
  rw [eq,tail_const hh,he,Nat.cast_sub hh,Nat.cast_sub c.inside.le,Nat.cast_sub c.capacity]
  ring

theorem fraction_unit (h : Sorted y) (hy : ∀ i, 0 < y i) {i : Fin p}
    (hi : c.index ≤ i.val) : c.fraction i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (h.nonneg i) (c.level_nonneg h),
    (div_le_one (c.level_pos hy)).mpr (c.little h i hi)⟩

end Cutoff
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
