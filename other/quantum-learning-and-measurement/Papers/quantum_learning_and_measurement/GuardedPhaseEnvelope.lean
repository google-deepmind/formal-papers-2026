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

public import Papers.quantum_learning_and_measurement.GuardedPhaseOptimum
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From a supported quadratic form to a physical response

At a fixed direction d, the vector r of pairings against the outcome
score gives the supporting functional 2⟨·,r⟩. Completing the square at
one distinguished index at a time bounds each rᵢ² by the same residual.
The resulting relaxation is compared with a physical exposure by
shrinking all strengths by the factor (1 + ∑ Cᵢ bᵢ²)⁻¹ᐟ².
-/

open Finset
noncomputable section
namespace QuantumLearning.GuardedPhase

variable {ι : Type*} [Fintype ι] {C d r b : ι → ℝ} {J : ℝ}

/-- `cost` is given by `∑ i, C i * (b i)^2`. -/
def cost (C b : ι → ℝ) := ∑ i, C i * (b i)^2

/-- `relaxed` is given by `(signal d b)^2 / (1+cost C b)`. -/
def relaxed (d C b : ι → ℝ) := (signal d b)^2 / (1+cost C b)

/-- `relaxedValue` is given by `sSup (relaxed d C '' cube ι)`. -/
def relaxedValue (d C : ι → ℝ) := sSup (relaxed d C '' cube ι)

/-- `coherentValue` is given by `sSup (response d C '' cube ι)`. -/
def coherentValue (d C : ι → ℝ) := sSup (response d C '' cube ι)

theorem cost_nonneg (hC : ∀ i, 0 < C i) (b : ι → ℝ) :
    0 ≤ cost C b := sum_nonneg fun i _ => mul_nonneg (hC i).le (sq_nonneg _)

theorem coherent_greatest (hC : ∀ i, 0 < C i) (d : ι → ℝ) :
    IsGreatest (response d C '' cube ι) (coherentValue d C) := by
  obtain ⟨b,hb,hmax⟩ := exists_max hC d
  have hg : IsGreatest (response d C '' cube ι) (response d C b) := by
    refine ⟨⟨b,hb,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmax _ hx
  rw [coherentValue,hg.csSup_eq]
  exact hg

theorem relaxed_greatest (hC : ∀ i, 0 < C i) (d : ι → ℝ) :
    IsGreatest (relaxed d C '' cube ι) (relaxedValue d C) := by
  have hne : (cube ι).Nonempty := ⟨fun _ => 1, fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hs : Continuous (signal d) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)
  have hc : Continuous (cost C) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2)
  have hr : Continuous (relaxed d C) := (hs.pow 2).div (continuous_const.add hc)
    fun b => (add_pos_of_pos_of_nonneg zero_lt_one (cost_nonneg hC b)).ne'
  obtain ⟨b,hb,hmax⟩ := (cube_compact ι).exists_isMaxOn hne hr.continuousOn
  have hg : IsGreatest (relaxed d C '' cube ι) (relaxed d C b) := by
    refine ⟨⟨b,hb,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact isMaxOn_iff.mp hmax _ hx
  rw [relaxedValue,hg.csSup_eq]
  exact hg

/-- The response budget uses the same residual for every coordinate. -/
theorem residual_bound (hd : ∀ i, 0 ≤ d i) (hC : ∀ i, 0 < C i)
    (hr : signal d r = J) (h : ∀ i, (r i) ^ 2 + cost C r ≤ J) :
    J ≤ relaxedValue d C := by
  let R := J - cost C r
  have hs (i : ι) : (r i)^2 ≤ R := le_sub_iff_add_le.mpr (h i)
  by_cases hJ : 0 < J
  · have hR : 0 < R := by
      by_contra! hn
      have hzero (i : ι) : r i = 0 :=
        sq_eq_zero_iff.mp (le_antisymm ((hs i).trans hn) (sq_nonneg _))
      have : signal d r = 0 := sum_eq_zero fun i _ => by rw [hzero i,mul_zero]
      exact hJ.ne' (hr.symm.trans this)
    let b := fun i => |r i| / √R
    have hb : b ∈ cube ι := by
      intro i
      refine ⟨div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _),
        (div_le_one (Real.sqrt_pos.mpr hR)).mpr ?_⟩
      exact le_of_sq_le_sq (by rw [sq_abs,Real.sq_sqrt hR.le]; exact hs i) (Real.sqrt_nonneg _)
    have hscale (i : ι) : √R * b i = |r i| := mul_div_cancel₀ _ (Real.sqrt_pos.mpr hR).ne'
    have hcost : R * cost C b = cost C r := by
      rw [cost,cost,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← Real.sq_sqrt hR.le, ← mul_pow, hscale, sq_abs]
    have hj : R * (1+cost C b) = J := by
      rw [mul_add,mul_one,hcost]
      exact sub_add_cancel _ _
    have hu : J ≤ √R * signal d b := by
      rw [← hr,signal,signal,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm,hscale]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (hd i)
    have hsq := pow_le_pow_left₀ hJ.le hu 2
    rw [mul_pow,Real.sq_sqrt hR.le] at hsq
    refine le_trans ?_ ((relaxed_greatest hC d).2 ⟨b,hb,rfl⟩)
    rw [relaxed, le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (cost_nonneg hC _))]
    apply le_of_mul_le_mul_left _ hR
    rw [mul_left_comm,hj,← pow_two]
    exact hsq
  · refine (le_of_not_gt hJ).trans (le_trans ?_ ((relaxed_greatest hC d).2
      ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,rfl⟩))
    exact div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (cost_nonneg hC _))

variable [DecidableEq ι]

/-- `weight` is given by `C i + if i = j then 1 else 0`. -/
def weight (C : ι → ℝ) (j i : ι) := C i + if i = j then 1 else 0

omit [Fintype ι] in
theorem weight_pos (hC : ∀ i, 0 < C i) (j i : ι) : 0 < weight C j i := by
  unfold weight
  split
  · exact add_pos (hC i) zero_lt_one
  · exact add_pos_of_pos_of_nonneg (hC i) le_rfl

/-- The supporting functional is tested in the direction
xᵢ = (Cᵢ + 1ᵢ₌ⱼ) rᵢ. No division by the information is required. -/
theorem supported_bound (hd : ∀ i, 0 ≤ d i) (hC : ∀ i, 0 < C i)
    (hr : signal d r = J)
    (h : ∀ (j : ι) (x : ι → ℝ), 2 * signal x r ≤ J + ∑ i, (x i) ^ 2 / weight C j i) :
    J ≤ relaxedValue d C := by
  apply residual_bound hd hC hr
  intro j
  let x := fun i => weight C j i * r i
  have he : (∑ i, (x i)^2 / weight C j i) = signal x r := by
    refine sum_congr rfl fun i _ => ?_
    have := weight_pos hC j i
    unfold x
    field_simp
  have hs : signal x r = cost C r + (r j)^2 := by
    simp only [signal,x,weight,mul_assoc, ← sq,add_mul,ite_mul,one_mul,zero_mul,
      sum_add_distrib,cost]
    simp
  have hu := h j x
  rw [he,hs] at hu
  linarith only [hu]

omit [DecidableEq ι] in
theorem normalizer_le_exp (hC : ∀ i, 0 < C i) (b : ι → ℝ) :
    (normalizer C b)^2 ≤ Real.exp (cost C b) := by
  rw [normalizer_sq hC, cost, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
    (mul_nonneg (hC i).le (sq_nonneg _))) fun i _ => ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

omit [DecidableEq ι] in
/-- A physical vector witnessing the comparison. The exponent is
strictly below one at each finite cost. -/
theorem physical_rescale (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) (d : ι → ℝ) :
    ∃ x ∈ cube ι, cost C x = cost C b / (1+cost C b) ∧ cost C x < 1 ∧
      relaxed d C b ≤ Real.exp (cost C x) * (response d C x)^2 := by
  let L := 1+cost C b
  have hL : 1 ≤ L := le_add_of_nonneg_right (cost_nonneg hC b)
  have hpos := zero_lt_one.trans_le hL
  let x := fun i => b i / √L
  have hx : x ∈ cube ι := by
    intro i
    exact ⟨div_nonneg (hb i).1 (Real.sqrt_nonneg _),
      (div_le_one (Real.sqrt_pos.mpr hpos)).mpr ((hb i).2.trans (Real.one_le_sqrt.mpr hL))⟩
  have he : cost C x = cost C b / (1+cost C b) := by
    change cost C x = cost C b / L
    simp only [cost,x,div_pow,Real.sq_sqrt hpos.le]
    simp only [div_eq_mul_inv,sum_mul,mul_assoc]
  have hs : signal d x = signal d b / √L := by
    simp only [signal,x,div_eq_mul_inv,sum_mul,mul_assoc]
  have hr : relaxed d C b = (signal d x)^2 := by
    rw [hs,div_pow,Real.sq_sqrt hpos.le]
    rfl
  refine ⟨x,hx,he,he.trans_lt ((div_lt_one hpos).mpr (by unfold L; linarith)),?_⟩
  rw [hr,response,div_pow,← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (normalizer_pos hC _)),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (normalizer_le_exp hC x) (sq_nonneg _)

omit [DecidableEq ι] in
theorem factor_e (hd : ∀ i, 0 ≤ d i) (hC : ∀ i, 0 < C i) :
    relaxedValue d C ≤ Real.exp 1 * (coherentValue d C)^2 := by
  obtain ⟨b,hb,he⟩ := (relaxed_greatest hC d).1
  obtain ⟨x,hx,_,hlt,h⟩ := physical_rescale hC hb d
  have hx0 : 0 ≤ response d C x := div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (hd i) (hx i).1) (normalizer_pos hC _).le
  exact he.symm.trans_le (h.trans (mul_le_mul (Real.exp_le_exp.mpr hlt.le)
    (pow_le_pow_left₀ hx0 ((coherent_greatest hC d).2 ⟨x,hx,rfl⟩) 2)
    (sq_nonneg _) (Real.exp_pos _).le))

variable {Ω : Type*} [Fintype Ω]

/-- Directional Fisher information for a finite table of outcome
derivatives. Zero probabilities contribute zero throughout. -/
def information (P : Ω → ℝ) (D : Ω → ι → ℝ) (x : ι → ℝ) :=
  ∑ y, (signal x (D y))^2 / P y

/-- The derivative table paired against the score in direction d. -/
def pairing (P : Ω → ℝ) (D : Ω → ι → ℝ) (d : ι → ℝ) (i : ι) :=
  ∑ y, D y i * signal d (D y) / P y

omit [DecidableEq ι] in
theorem pairing_identity (P : Ω → ℝ) (D : Ω → ι → ℝ) (d x : ι → ℝ) :
    signal x (pairing P D d) = ∑ y, signal x (D y) * signal d (D y) / P y := by
  rw [signal]
  unfold pairing
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [signal,div_eq_mul_inv,sum_mul,mul_assoc]

omit [DecidableEq ι] in
theorem supporting_inequality {P : Ω → ℝ} (hp : ∀ y, 0 ≤ P y)
    (D : Ω → ι → ℝ) (d x : ι → ℝ) :
    2 * signal x (pairing P D d) ≤ information P D d + information P D x := by
  rw [pairing_identity,information,information,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (hp y)
  nlinarith only [sq_nonneg (signal d (D y) - signal x (D y))]

theorem information_bound {P : Ω → ℝ} {D : Ω → ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hC : ∀ i, 0 < C i) (hp : ∀ y, 0 ≤ P y)
    (h : ∀ j x, information P D x ≤ ∑ i, (x i) ^ 2 / weight C j i) :
    information P D d ≤ relaxedValue d C := by
  have he : signal d (pairing P D d) = information P D d := by
    rw [pairing_identity,information]
    simp only [pow_two]
  exact supported_bound hd hC he fun j x =>
    (supporting_inequality hp D d x).trans (add_le_add le_rfl (h j x))

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
