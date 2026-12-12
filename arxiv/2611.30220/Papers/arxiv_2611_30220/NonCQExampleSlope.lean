/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.NonCQExample
public import Papers.arxiv_2611_30220.BinaryLogIntervals

/-! Right derivative and exact rational certificate for the violation at t=1/100. -/
public section
noncomputable section
open Set Filter Matrix
open scoped Topology
namespace Papers.arxiv_2611_30220.NonCQ
open Papers.arxiv_2611_30220.BinarySpectra Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.BinaryIntervals

private theorem differentiable_fifth : DifferentiableAt ℝ (phi 0) (1/5) := by
  let f (u : ℝ) := -((1-u)^2 * Real.log (1-u) - u^2 * Real.log u)/(1-2*u)
  have hf : DifferentiableAt ℝ f (1/5) := by
    unfold f
    fun_prop (disch := norm_num)
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (a := (0 : ℝ)) (b := 1/2) (by norm_num : 0 < (1/5 : ℝ))
    (by norm_num : (1/5:ℝ) < 1/2)] with u hu
  exact binary_curve_log hu

theorem slope_exceeds_one : 1 < 1 + deriv (phi 0) (1/5) / 5 := by
  have hs := (phi_strictConcave 0).slope_lt_of_hasDerivAt
    (by norm_num : (1/5:ℝ) ∈ Icc 0 1) (by norm_num : (1/3:ℝ) ∈ Icc 0 1)
    (by norm_num) differentiable_fifth.hasDerivAt
  have hm := phi_strictMono 0 (by norm_num [uniformError] : (1/5:ℝ) ∈ Icc 0 (uniformError 0))
    (by norm_num [uniformError] : (1/3:ℝ) ∈ Icc 0 (uniformError 0)) (by norm_num)
  have hp : 0 < slope (phi 0) (1/5) (1/3) := by
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hm) (by norm_num)
  linarith

theorem change_slope : Tendsto (fun t ↦ changeValue t/t) (𝓝[>] (0:ℝ))
    (𝓝 (1 + deriv (phi 0) (1/5) / 5)) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (1-t)/5) (-1/5) 0 := by
    convert ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0)).div_const 5 using 1 <;> norm_num
  have hd : HasDerivAt (phi 0) (deriv (phi 0) (1/5)) ((1-(0:ℝ))/5) := by
    simpa only [sub_zero] using differentiable_fifth.hasDerivAt
  have hcomp := hd.comp 0 hlin
  have hbase := ((phi_hasDerivWithinAt_zero 0).add_const (phi 0 (1/5))).sub hcomp.hasDerivWithinAt
  have hh : HasDerivWithinAt changeValue (1 + deriv (phi 0) (1/5) / 5) (Ioi 0) 0 := by
    convert hbase using 1 <;> first | rfl | ring
  have hzero : changeValue 0 = 0 := by simp [changeValue, phi_zero]
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _)).mp hh

/-- Strict rational endpoints for the change in conditional subentropy at t=1/100. -/
theorem change_at_one_percent :
    1045371079/100000000000 < changeValue (1/100) ∧
      changeValue (1/100) < 1045371080/100000000000 := by
  have h := binary_interval 22 7 (u:=1/100) (by norm_num) (by norm_num) (by norm_num)
  have g := binary_interval 22 3 (u:=1/5) (by norm_num) (by norm_num) (by norm_num)
  have k := binary_interval 22 3 (u:=99/500) (by norm_num) (by norm_num) (by norm_num)
  have bounds :
      (1045371079/100000000000:ℚ) < phiLo 22 7 (1/100) + phiLo 22 3 (1/5) - phiHi 22 3 (99/500) ∧
      phiHi 22 7 (1/100) + phiHi 22 3 (1/5) - phiLo 22 3 (99/500) < 1045371080/100000000000 := by
    decide +kernel
  have hl := (Rat.cast_lt (K := ℝ)).mpr bounds.1
  have hu := (Rat.cast_lt (K := ℝ)).mpr bounds.2
  push_cast at h g k hl hu
  rw [changeValue, show (1-(1/100:ℝ))/5 = 99/500 by norm_num]
  constructor <;> linarith [h.1,h.2,g.1,g.2,k.1,k.2]

/-- At the paper's parameter the actual change exceeds the joint trace distance. -/
theorem two_qubit_violation :
    MixedQubit.traceDistance (state 0 (by norm_num)).1 (state (1/100) (by norm_num)).1 <
      conditional (1/100) (by norm_num) - conditional 0 (by norm_num) := by
  rw [distance, conditional_change]
  linarith [change_at_one_percent.1]

/-- Every entry of the joint state is rational for every rational parameter. -/
theorem rational_entries (s : ℚ) (hs : (s : ℝ) ∈ Icc 0 1) (i j : Bit × Bit) :
    ∃ q : ℚ, (state s hs).1 i j = (q:ℂ) := by
  let v (u : Bit × Bit) : ℚ := if u=(0,0) then 2 else if u=(1,1) then 1 else 0
  let w (u : Bit × Bit) : ℚ := if u=(1,0) then 1 else 0
  refine ⟨((1-s)/5)*v i*v j + s*w i*w j, ?_⟩
  change sandwich (1-(s : ℝ)) (s : ℝ) i j = _
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [sandwich, pair, columns, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, v, w, map_ofNat (starRingEnd ℂ) 2] <;> ring

end Papers.arxiv_2611_30220.NonCQ
