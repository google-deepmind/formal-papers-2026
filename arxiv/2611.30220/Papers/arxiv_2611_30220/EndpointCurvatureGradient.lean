/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ExponentialSignMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! First derivatives of the Gaussian spectral functional in exponential coordinates. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology
namespace Papers.arxiv_2611_30220.EndpointCurvature
open Papers.arxiv_2611_30220.ConditionalContinuity
attribute [local instance] unitExponentialProbability
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The vector obtained by adding `t` to coordinate `i` of `w`. -/
@[expose] def addCoordinate (w : D → ℝ) (i : D) (t : ℝ) (j : D) := w j + if j=i then t else 0
/-- The weighted sum of the exponential coordinates. -/
@[expose] def energy (w z : D → ℝ) := ∑ j, w j*z j
/-- The product distribution of independent unit exponential variables. -/
abbrev expLaw (D : Type*) [Fintype D] := Measure.pi (fun _ : D ↦ expMeasure 1)

/-- F(w)=E[(w·Z) log(w·Z)] in the independent exponential coordinates of Section 2. -/
@[expose] def spectralGaussianF (w : D → ℝ) : ℝ :=
  ∫ z : D → ℝ, (∑ j, w j*z j) * log (∑ j, w j*z j) ∂Measure.pi (fun _ ↦ expMeasure 1)

/-- The integral giving the coordinate slope of the Gaussian spectral functional. -/
@[expose] def slope (w : D → ℝ) (i : D) : ℝ :=
  ∫ z : D → ℝ, z i*(log (energy w z)+1) ∂expLaw D

/-- Perturbing one weight changes the weighted sum by that coordinate times the perturbation. -/
theorem shift_energy (w z : D → ℝ) (i : D) (h : ℝ) :
    energy (addCoordinate w i h) z = energy w z + h * z i := by
  simp [energy,addCoordinate,add_mul,Finset.sum_add_distrib,ite_mul]

omit [DecidableEq D] in
private theorem energy_pos {w z : D → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, 0 < z j) (i : D) :
    0 < energy w z := (mul_pos (hw i) (hz i)).trans_le
      (Finset.single_le_sum (fun j _ ↦ (mul_pos (hw j) (hz j)).le) (Finset.mem_univ i))

omit [DecidableEq D] in
/-- Each coordinate is integrable under the product of unit exponential laws. -/
theorem unit_coord_integrable (i : D) : Integrable (fun z : D → ℝ ↦ z i) (expLaw D) :=
  integrable_comp_eval (μ := fun _ : D ↦ expMeasure 1) (f := fun x : ℝ ↦ x)
    (Integrable.of_integral_ne_zero (exp_moments.1.trans_ne one_ne_zero))

omit [DecidableEq D] in
private theorem const_scale (a : ℝ) (w z : D → ℝ) :
    energy (fun j ↦ a * w j) z = a * energy w z := by simp [energy,Finset.mul_sum,mul_assoc]

/-- The coordinate derivative of the Gaussian spectral functional equals its integral slope. -/
theorem gaussian_coordinate_derivative (w : D → ℝ) (hw : ∀ j, 0 < w j) (i : D) :
    HasDerivAt (fun h ↦ spectralGaussianF (addCoordinate w i h)) (slope w i) 0 := by
  let T := energy w
  let F := fun h (z : D → ℝ) ↦ (T z+h*z i)*log (T z+h*z i)
  let G := fun h (z : D → ℝ) ↦ z i*(log (T z+h*z i)+1)
  let L := energy (fun j ↦ (1/2:ℝ)*w j)
  let U := energy (fun j ↦ 2*w j)
  let b := fun z : D → ℝ ↦ z i+|z i*log (L z)|+|z i*log (U z)|
  let s := Ioo (-(w i)/2) (w i/2)
  have hs : s ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith [hw i]) (by linarith [hw i])
  have hb : Integrable b (expLaw D) :=
    ((unit_coord_integrable i).add ((exponential_log_integrable _ (fun k ↦
      mul_pos (by norm_num : (0:ℝ)<1/2) (hw k)) i).2.abs)).add
      ((exponential_log_integrable _ (fun k ↦ mul_pos (by norm_num : (0:ℝ)<2) (hw k)) i).2.abs)
  have hi : Integrable (F 0) (expLaw D) := by
    simp only [F,zero_mul,add_zero]
    have he := integrable_finsetSum Finset.univ (fun j _ ↦
      ((exponential_log_integrable w hw j).2.const_mul (w j)))
    apply he.congr <| .of_forall fun z ↦ ?_
    simp [T,energy,Finset.sum_mul,mul_assoc]
  have bds {z : D → ℝ} (hz : ∀ k, 0<z k) {h : ℝ} (hh : h ∈ s) :
      0 < L z ∧ L z ≤ T z+h*z i ∧ T z+h*z i ≤ U z := by
    have h1 : w i*z i ≤ T z :=
      Finset.single_le_sum (fun k _ ↦ (mul_pos (hw k) (hz k)).le) (Finset.mem_univ i)
    have h2 := mul_lt_mul_of_pos_right hh.1 (hz i)
    have h3 := mul_lt_mul_of_pos_right hh.2 (hz i)
    have ht := energy_pos hw hz i
    dsimp only [L,U,T]
    rw [const_scale,const_scale]
    change w i*z i ≤ energy w z at h1
    refine ⟨mul_pos (by norm_num) ht,?_,?_⟩ <;> linarith
  have hi' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=expLaw D)
    (F:=F) (F':=G) (bound:=b) hs (.of_forall fun _ ↦ by dsimp [F,T,energy]; fun_prop) hi
    (by dsimp [G,T,energy]; fun_prop)
    (exp_coord_pos.mono (fun z hz h hh ↦ by
      obtain ⟨hL,hlo,hup⟩ := bds hz hh
      have a := mul_le_mul_of_nonneg_left (log_le_log hL hlo) (hz i).le
      have d := mul_le_mul_of_nonneg_left (log_le_log (hL.trans_le hlo) hup) (hz i).le
      rw [Real.norm_eq_abs]
      dsimp only [G,b]
      apply abs_le.mpr
      constructor <;> nlinarith [abs_nonneg (z i*log (L z)), abs_nonneg (z i*log (U z)),
        neg_abs_le (z i*log (L z)), le_abs_self (z i*log (U z)),hz i]))
    hb (exp_coord_pos.mono (fun z hz h hh ↦ by
      have ht := (bds hz hh).1.trans_le (bds hz hh).2.1
      have dd : HasDerivAt (fun t : ℝ ↦ T z+t*z i) (z i) h := by
        simpa using (hasDerivAt_id h).mul_const (z i) |>.const_add (T z)
      simpa [F,G,Function.comp_def,mul_comm] using (hasDerivAt_mul_log ht.ne').comp h dd))
  change HasDerivAt (fun h ↦ ∫ z,
    energy (addCoordinate w i h) z*log (energy (addCoordinate w i h) z) ∂expLaw D)
    (slope w i) 0
  simpa only [F,G,T,zero_mul,add_zero,slope,shift_energy] using hi'.2

end Papers.arxiv_2611_30220.EndpointCurvature
