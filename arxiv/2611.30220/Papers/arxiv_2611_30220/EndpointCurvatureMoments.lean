/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ExponentialSignMoments
import Mathlib.MeasureTheory.Integral.Pi

/-! The normalized exponential second moments in the uniform Gaussian Hessian. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology
namespace Papers.arxiv_2611_30220.EndpointCurvature
open Papers.arxiv_2611_30220.ConditionalContinuity Papers.arxiv_2611_30220.Representations
attribute [local instance] unitExponentialProbability
variable {D : Type*} [Fintype D] [DecidableEq D]

private theorem tilted_second (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, x ^ 2 * exp (-(t * x)) ∂expMeasure 1) = 2 * ((1 + t)⁻¹) ^ 3 := by
  rw [unit_exponential_integral]
  have hv := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<3)
    (by linarith : 0<1+t)
  norm_num [one_div] at hv
  calc
    _ = ∫ z in Ioi (0:ℝ), z^2*exp (-((1+t)*z)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z _
      dsimp only
      rw [mul_left_comm,← exp_add]; ring_nf
    _ = _ := by simpa [inv_pow, mul_comm] using hv

private theorem tilted_two_coords (i j : D) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z : D → ℝ, z i * z j * exp (-(t*∑ x, z x)) ∂Measure.pi (fun _ ↦ expMeasure 1)) =
      (if i = j then 2 else 1) * ((1 + t)⁻¹ ^ (Fintype.card D + 2)) := by
  let b := (1+t)⁻¹
  let f (k : D) (x : ℝ) := (if k=i then x else 1)*(if k=j then x else 1)*exp (-(t*x))
  have hv (z : D → ℝ) : z i*z j*exp (-(t*∑ x, z x)) = ∏ k, f k (z k) := by
    simp only [f,Finset.prod_mul_distrib,← exp_sum]
    simp [Finset.mul_sum]
  have hm (k : D) : (∫ x, f k x ∂expMeasure 1) =
      (if k=i ∧ k=j then 2 else 1)*(if k=i then b else 1)*(if k=j then b else 1)*b := by
    by_cases hi : k=i <;> by_cases hj : k=j
    · subst i; subst j
      simpa [f,b,sq,pow_succ,mul_assoc] using tilted_second t ht
    · subst i
      simpa [f,hj,b] using exp_radial_first_moment t ht
    · subst j
      simpa [f,hi,b] using exp_radial_first_moment t ht
    · simpa [f,hi,hj,b] using exp_radial_factor t ht
  simp_rw [hv,integral_fintype_prod_eq_prod,hm]
  simp only [Finset.prod_mul_distrib]
  by_cases hij : i=j
  · subst j
    simp only [and_self, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.prod_const,
      Finset.card_univ, ← show b = (1 + t)⁻¹ from rfl, pow_add]; ring
  · have hc (k : D) : ¬(k=i ∧ k=j) := fun h ↦ hij (h.1.symm.trans h.2)
    simp only [hc, ↓reduceIte, Finset.prod_const_one, Finset.prod_ite_eq', Finset.mem_univ,
      one_mul, Finset.prod_const, Finset.card_univ, hij, ← show b = (1 + t)⁻¹ from rfl, pow_add];
    ring

private def mass (z : D → ℝ) := ∑ j, z j
private abbrev law (D : Type*) [Fintype D] := Measure.pi (fun _ : D ↦ expMeasure 1)
private def kernelMass (D : Type*) [Fintype D] := ∫ t in Ioi (0:ℝ), (1+t)⁻¹^(Fintype.card D+2)

omit [DecidableEq D] in
private theorem coord_integrable (i : D) : Integrable (fun z : D → ℝ ↦ z i) (law D) :=
  integrable_comp_eval (μ := fun _ : D ↦ expMeasure 1) (f := fun x : ℝ ↦ x)
    (Integrable.of_integral_ne_zero (exp_moments.1.trans_ne one_ne_zero))

omit [DecidableEq D] in
private theorem moment_bound (i j : D) (z : D → ℝ) (hz : ∀ k, 0 ≤ z k) :
    0 ≤ z i * z j / mass z ∧ z i * z j / mass z ≤ z i := by
  have hs : 0 ≤ mass z := Finset.sum_nonneg (fun k _ ↦ hz k)
  have hj : z j ≤ mass z := Finset.single_le_sum (fun k _ ↦ hz k) (Finset.mem_univ j)
  refine ⟨div_nonneg (mul_nonneg (hz i) (hz j)) hs,?_⟩
  by_cases hh : mass z = 0
  · simpa [hh] using hz i
  · exact (div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm hh))).mpr
      (mul_le_mul_of_nonneg_left hj (hz i))

omit [DecidableEq D] in
private theorem moment_integrable (i j : D) :
    Integrable (fun z : D → ℝ ↦ z i * z j / mass z) (law D) := by
  apply (coord_integrable i).mono' (by
    apply Measurable.aestronglyMeasurable
    dsimp [mass]
    fun_prop)
  filter_upwards [pi_positive (D:=D)] with z hz
  rw [Real.norm_of_nonneg (moment_bound i j z hz).1]
  exact (moment_bound i j z hz).2

private theorem moment_laplace (i j : D) :
    (∫ z : D → ℝ, z i * z j / mass z ∂law D) = (if i = j then 2 else 1) * kernelMass D := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F (z : D → ℝ) (t : ℝ) := z i*z j*exp (-(t*mass z))
  have hs (z : D → ℝ) (hz : ∀ k, 0 < z k) : 0 < mass z :=
    (hz i).trans_le (Finset.single_le_sum (fun k _ ↦ (hz k).le) (Finset.mem_univ i))
  have slice (z : D → ℝ) (hz : ∀ k, 0 < z k) :
      Integrable (F z) ν ∧ (∫ t, F z t ∂ν) = z i*z j/mass z := by
    have hp := hs z hz
    refine ⟨by simpa [F,mul_comm] using (exp_neg_integrableOn_Ioi 0 hp).const_mul (z i*z j),?_⟩
    change (∫ t in Ioi (0:ℝ), z i*z j*exp (-(t*mass z))) = _
    simp_rw [show ∀ t : ℝ, -(t*mass z) = (-mass z)*t by intro t; ring]
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hp)]
    simp [div_eq_mul_inv]
  have hi : Integrable (Function.uncurry F) ((law D).prod ν) := by
    apply (integrable_prod_iff (by dsimp [F,mass,Function.uncurry]; fun_prop)).mpr
    refine ⟨exp_coord_pos.mono fun z hz ↦ (slice z hz).1,?_⟩
    apply (coord_integrable i).mono'
    · exact (show AEStronglyMeasurable (fun p : (D → ℝ) × ℝ ↦ ‖F p.1 p.2‖) ((law D).prod ν) by
        dsimp [F,mass]; fun_prop).integral_prod_right'
    · filter_upwards [exp_coord_pos (D:=D)] with z hz
      have hn (t : ℝ) : ‖F z t‖ = F z t :=
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hz i).le (hz j).le) (exp_pos _).le)
      have hb := moment_bound i j z (fun k ↦ (hz k).le)
      change ‖∫ t, ‖F z t‖ ∂ν‖ ≤ z i
      simpa only [hn,(slice z hz).2,Real.norm_of_nonneg hb.1] using hb.2
  calc
    _ = ∫ z, ∫ t, F z t ∂ν ∂law D :=
      integral_congr_ae (exp_coord_pos.mono fun z hz ↦ (slice z hz).2.symm)
    _ = ∫ t, ∫ z, F z t ∂law D ∂ν := integral_integral_swap hi
    _ = ∫ t in Ioi (0:ℝ), (if i=j then 2 else 1)*((1+t)⁻¹^(Fintype.card D+2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ tilted_two_coords i j ht.le
    _ = _ := integral_const_mul _ _

/-- For unit exponential coordinates, E[Zi Zj / (Σ Z / d)] is the stated uniform Hessian entry. -/
theorem uniform_exponential_hessian_moment (i j : D) :
    (∫ z : D → ℝ, z i * z j / ((∑ k,
      z k) / (Fintype.card D : ℝ)) ∂Measure.pi (fun _ ↦ expMeasure 1)) =
      (Fintype.card D : ℝ) * (1 + (if i = j then 1 else 0)) / (Fintype.card D + 1 : ℝ) := by
  have hi : (∫ z : D → ℝ, z i ∂law D) = 1 := by
    have eq := integral_map (μ:=law D) (φ:=fun z : D → ℝ ↦ z i) (f:=fun x : ℝ ↦ x)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : D ↦ expMeasure 1) i).map_eq] at eq
    exact eq.symm.trans exp_moments.1
  have hsum : (∑ k, ∫ z : D → ℝ, z i*z k/mass z ∂law D) = 1 := by
    rw [← integral_finsetSum _ (fun k _ ↦ moment_integrable i k),← hi]
    apply integral_congr_ae
    filter_upwards [exp_coord_pos (D:=D)] with z hz
    have hs : 0 < mass z :=
      (hz i).trans_le (Finset.single_le_sum (fun k _ ↦ (hz k).le) (Finset.mem_univ i))
    rw [← Finset.sum_div,← Finset.mul_sum]
    change z i*mass z/mass z = _
    field_simp
  simp_rw [moment_laplace] at hsum
  have hcount (k : D) : (if i=k then (2:ℝ) else 1) = 1+(if k=i then 1 else 0) := by
    by_cases hh : i=k <;> simp [hh,eq_comm]
    norm_num
  simp_rw [hcount,add_mul,one_mul,ite_mul,one_mul,zero_mul] at hsum
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hsum
  have hv : kernelMass D = 1/(Fintype.card D+1 : ℝ) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  simp_rw [show ∀ z : D → ℝ, z i*z j/((∑ k, z k)/(Fintype.card D : ℝ)) =
      (Fintype.card D : ℝ)*(z i*z j/mass z) by intro z; dsimp [mass]; rw [div_div_eq_mul_div]; ring]
  rw [integral_const_mul,moment_laplace,hv]
  by_cases hh : i=j <;>
    simp only [hh, ↓reduceIte, one_div, one_mul, add_zero, mul_one] <;> ring

end Papers.arxiv_2611_30220.EndpointCurvature
