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

public import Papers.quantum_learning_and_measurement.StopBridgeMeanFormula

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {x : Profile p} {k : ℕ}

theorem front_card (p k : ℕ) :
    (univ.filter fun i : Fin p => i.val < k).card = min p k := by
  by_cases hk : k < p
  · have he : (univ.filter fun i : Fin p => i.val < k) = Iio ⟨k,hk⟩ := by
      ext i; simp [Fin.lt_def]
    rw [he,Fin.card_Iio,min_eq_right hk.le]
  have he : (univ.filter fun i : Fin p => i.val < k) = univ := by
    ext i; simp [show i.val < k by omega]
  rw [he,card_fin,min_eq_left (le_of_not_gt hk)]

theorem front_sum (p k : ℕ) (c : ℝ) :
    (∑ i : Fin p, if i.val < k then c else 0) = (min p k : ℕ) * c := by
  rw [← sum_filter,sum_const,front_card,nsmul_eq_mul]

theorem Supported.root_bound (hs : Supported x k) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, root x i ≤ Real.sqrt ((min p k : ℕ) * ∑ i, x i) := by
  let f := fun i : Fin p => if i.val < k then (1:ℝ) else 0
  have hf : ∀ i, 0 ≤ f i := by intro i; unfold f; split <;> norm_num
  have hh := Real.sum_sqrt_mul_sqrt_le univ hf hx
  have he (i : Fin p) : Real.sqrt (f i) * Real.sqrt (x i) = root x i := by
    by_cases hi : i.val < k
    · simp [f,hi,root]
    · simp [f,hi,root,hs i (le_of_not_gt hi)]
  simp only [he,f,front_sum,mul_one] at hh
  rw [Real.sqrt_mul (by positivity)]
  exact hh

/-- `advanceBound` is given by `u + p + 2 * Real.sqrt ((k:ℝ)*u)`. -/
def advanceBound (p k : ℕ) (u : ℝ) := u + p + 2 * Real.sqrt ((k:ℝ)*u)

theorem advance_mono {u v : ℝ} (hu : u ≤ v) (p k : ℕ) :
    advanceBound p k u ≤ advanceBound p k v := by
  unfold advanceBound
  gcongr

theorem advance_strict {u v : ℝ} (hu : u < v) (p k : ℕ) :
    advanceBound p k u < advanceBound p k v := by
  unfold advanceBound
  exact add_lt_add_of_lt_of_le (by gcongr)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.le
      (by positivity))) (by norm_num))

theorem advance_more {u : ℝ} (hu : 0 < u) {l : ℕ} (hl : k < l) (p : ℕ) :
    advanceBound p k u < advanceBound p l u := by
  unfold advanceBound
  gcongr

theorem advance_full (p m : ℕ) :
    advanceBound p p (p * (m:ℝ)^2) = p * ((m:ℝ)+1)^2 := by
  rw [advanceBound,show (p:ℝ)*(p*m^2) = ((p:ℝ)*m)^2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem Counter.limited (a : Counter p) (hs : Supported a.x k) (l : ℕ) :
    (a.step l).info ≤ advanceBound p (min p k) a.info := by
  rw [Counter.step_info,advanceBound,gain,← add_assoc]
  have hh := hs.root_bound a.sorted.nonneg
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (hh.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left a.kept
    (by positivity)))) (by norm_num)) _

theorem Counter.bounded (a : Counter p) (l : ℕ) :
    (a.step l).info ≤ advanceBound p p a.info := by
  simpa only [min_self] using a.limited (Supported.full _) l

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
