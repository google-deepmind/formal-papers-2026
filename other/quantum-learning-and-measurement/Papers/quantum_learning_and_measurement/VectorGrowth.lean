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

public import Papers.quantum_learning_and_measurement.VectorLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Intermediate storage and the large-budget limit
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory



variable {p k j : ℕ}

theorem f_dilation (p k j : ℕ) :
    f p k (j+1) ≤ (Real.sqrt ((j+1:ℝ)*p)+j*Real.sqrt k)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Real.sqrt_le_sqrt ih
    rw [Real.sqrt_sq (by positivity)] at hh
    have ha : 0 ≤ ((j:ℝ)+1)*p := by positivity
    have hb : 0 ≤ ((j:ℝ)+1+1)*p := by positivity
    have hl := Real.sqrt_le_sqrt (show ((j:ℝ)+1)*p ≤ ((j:ℝ)+1+1)*p by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [f_succ p k (j+1),Nat.cast_succ,Real.sqrt_mul (Nat.cast_nonneg k)]
    apply (add_le_add (add_le_add ih (le_refl _))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
        (show (0:ℝ) ≤ 2 by norm_num))).trans
    linarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt k),
      mul_le_mul_of_nonneg_right hl
        (show 0 ≤ 2*((j:ℝ)+1)*Real.sqrt k by positivity)]

theorem f_fixed (p k j : ℕ) (h : k ≤ p) :
    k*(j:ℝ)^2 + (p-(k:ℝ))*j ≤ f p k j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (f_lower h j)
      (Nat.cast_nonneg k : 0 ≤ (k:ℝ)))
    rw [show (k:ℝ)*(k*(j:ℝ)^2)=((k:ℝ)*j)^2 by ring,Real.sqrt_sq (by positivity)] at ht
    rw [f_succ,Nat.cast_succ]
    linarith only [ih,ht]

theorem f_loose (p k j : ℕ) :
    f p k j ≤ (Real.sqrt ((j:ℝ)*p)+j*Real.sqrt k)^2 := by
  cases j with
  | zero => simp
  | succ j =>
    apply (f_dilation p k j).trans
    rw [Nat.cast_succ]
    gcongr
    linarith


open Filter Topology

theorem limit_quadratic (h : k ≤ p) :
    Tendsto (fun m : ℕ => f p k m / (m:ℝ)^2) atTop (𝓝 (k:ℝ)) := by
  have hl : Tendsto (fun m : ℕ => (p:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => (Real.sqrt ((p:ℝ)/m) + Real.sqrt k)^2)
      atTop (𝓝 (k:ℝ)) := by
    simpa using ((hl.sqrt.add (tendsto_const_nhds (x := Real.sqrt k))).pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (le_div_iff₀ (by positivity)).mpr (f_lower h m)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmp : 0 < (m:ℝ) := by positivity
  rw [div_le_iff₀ (by positivity), ← mul_pow,add_mul,mul_comm (Real.sqrt k)]
  have he : Real.sqrt ((p:ℝ)/m)*m = Real.sqrt ((m:ℝ)*p) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  rw [he]
  exact f_loose p k m

theorem limit_fraction (hp : 0 < p) (h : k ≤ p) :
    Tendsto (fun m : ℕ => f p k m / (p*(m:ℝ)^2)) atTop (𝓝 ((k:ℝ)/p)) := by
  have ht := (limit_quadratic h).div (tendsto_const_nhds (x := (p:ℝ))) (by positivity)
  change Tendsto (fun m : ℕ => f p k m / (m:ℝ)^2 / p) atTop (𝓝 ((k:ℝ)/p)) at ht
  simpa only [div_div, mul_comm _ (p:ℝ)] using ht

end Phase.VectorMemory




end

end Papers.quantum_learning_and_measurement
