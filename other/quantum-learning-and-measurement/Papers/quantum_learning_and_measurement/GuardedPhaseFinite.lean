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

public import Papers.quantum_learning_and_measurement.GuardedPhaseReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The finite comparison factor

For m = k+1, take u² = m/(m + k s), where s is the original cost.
The mean of the rescaled quadratic factors is then exactly u²(1+s).
The arithmetic-geometric mean inequality cancels one copy of this
mean, leaving k copies. This includes m = 1 and zero cost.
-/

open Finset
noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `finiteFactor` is given by `(1+((m-1 : ℕ) : ℝ)⁻¹)^(m-1)`. -/
def finiteFactor (m : ℕ) := (1+((m-1 : ℕ) : ℝ)⁻¹)^(m-1)

theorem finiteFactor_succ (k : ℕ) :
    finiteFactor (k+1) = (1+(k : ℝ)⁻¹)^k := by simp [finiteFactor]

theorem finiteFactor_pos (m : ℕ) : 0 < finiteFactor m := by unfold finiteFactor; positivity

theorem finiteFactor_formula {m : ℕ} (hm : 0 < m) :
    finiteFactor m = ((1 - (m : ℝ)⁻¹)^(m-1))⁻¹ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [finiteFactor_succ,Nat.succ_sub_one,Nat.cast_succ,← inv_pow]
  by_cases hk : k = 0
  · simp [hk]
  have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  congr 1
  apply eq_inv_of_mul_eq_one_left
  field_simp
  ring

theorem finiteFactor_le_exp (m : ℕ) : finiteFactor m ≤ Real.exp 1 := by
  let k := m-1
  change (1+(k : ℝ)⁻¹)^k ≤ Real.exp 1
  have h : 1+(k : ℝ)⁻¹ ≤ Real.exp ((k : ℝ)⁻¹) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) h k).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  by_cases hk : k = 0
  · simp [hk]
  exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk)).le

variable {ι : Type*} [Fintype ι] {C d b : ι → ℝ} {k : ℕ}

theorem product_le_mean_pow {f : ι → ℝ} {L : ℝ} (hL : 0 < L) (hf : ∀ i, 0 ≤ f i)
    (he : ∑ i, f i = Fintype.card ι * L) :
    (∏ i, f i) ≤ L ^ Fintype.card ι := by
  have h (i : ι) : f i ≤ L * Real.exp (f i/L-1) := by
    rw [mul_comm,← div_le_iff₀ hL]
    simpa only [sub_add_cancel] using Real.add_one_le_exp (f i/L-1)
  refine (prod_le_prod₀ (fun i _ => hf i) (fun i _ => h i)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,← Real.exp_sum]
  have hz : ∑ i, (f i / L - 1) = 0 := by
    simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,he,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_assoc,mul_inv_cancel₀ hL.ne',sub_self]
  rw [hz,Real.exp_zero,mul_one]

theorem finite_rescale (hk : Fintype.card ι = k + 1) (hC : ∀ i, 0 < C i)
    (hb : b ∈ cube ι) (d : ι → ℝ) :
    ∃ x ∈ cube ι, relaxed d C b ≤ finiteFactor (k+1) * (response d C x)^2 := by
  let s := cost C b
  have hs : 0 ≤ s := cost_nonneg hC b
  let D := (k : ℝ)+1+k*s
  have hD : 0 < D := by unfold D; positivity
  let u := √(((k : ℝ)+1)/D)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one hD).mpr (le_add_of_nonneg_right (by positivity)))
  have hu2 : u^2 = ((k : ℝ)+1)/D := Real.sq_sqrt (by positivity)
  let x := fun i => u * b i
  have hx : x ∈ cube ι := fun i =>
    ⟨mul_nonneg hu.le (hb i).1,(mul_le_of_le_one_left (hb i).1 hu1).trans (hb i).2⟩
  let L := u^2*(1+s)
  have hL : 0 < L := by unfold L; positivity
  have hmean : (∑ i, (1+C i*(x i)^2)) = Fintype.card ι * L := by
    have huD : u^2*D = (k : ℝ)+1 := (eq_div_iff hD.ne').mp hu2
    have hcost : (∑ i, C i*(x i)^2) = u^2 * s := by
      unfold s cost
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [show x i = _ from rfl,mul_pow,mul_left_comm]
    rw [sum_add_distrib,hcost,sum_const,card_univ,hk,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    unfold D at huD
    unfold L
    linarith only [huD]
  have hnorm : (normalizer C x)^2 ≤ L^(k+1) := by
    rw [normalizer_sq hC,← hk]
    exact product_le_mean_pow hL (fun i => add_nonneg zero_le_one
      (mul_nonneg (hC i).le (sq_nonneg _))) hmean
  have hpow : L^k ≤ finiteFactor (k+1) := by
    rw [finiteFactor_succ]
    by_cases hk0 : k = 0
    · simp [hk0]
    have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    refine pow_le_pow_left₀ hL.le ?_ _
    have hL' : L = 1+s/D := by
      unfold L
      rw [hu2]
      field_simp
      unfold D
      ring
    rw [hL',add_le_add_iff_left,← one_div,div_le_div_iff₀ hD hp]
    unfold D
    linarith only [hp]
  have hsig : signal d x = u * signal d b := by
    rw [signal,signal,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have he : relaxed d C b * L = (signal d x)^2 := by
    rw [hsig,mul_pow]
    change ((signal d b)^2/(1+s))*(u^2*(1+s)) = _
    field_simp
  refine ⟨x,hx,?_⟩
  rw [response,div_pow,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (normalizer_pos hC _))]
  have hr : 0 ≤ relaxed d C b := div_nonneg (sq_nonneg _) (add_nonneg zero_le_one hs)
  refine (mul_le_mul_of_nonneg_left hnorm hr).trans ?_
  rw [pow_succ,mul_left_comm,he]
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

theorem finite_bound [Nonempty ι] (hd : ∀ i, 0 ≤ d i) (hC : ∀ i, 0 < C i) :
    relaxedValue d C ≤ finiteFactor (Fintype.card ι) * (coherentValue d C)^2 := by
  obtain ⟨b,hb,he⟩ := (relaxed_greatest hC d).1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  obtain ⟨x,hx,h⟩ := finite_rescale hk hC hb d
  have hx0 : 0 ≤ response d C x := div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (hd i) (hx i).1) (normalizer_pos hC _).le
  rw [hk]
  exact he.symm.trans_le (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx0 ((coherent_greatest hC d).2 ⟨x,hx,rfl⟩) 2)
    (finiteFactor_pos _).le))

theorem finite_joint {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {v d : α → ℝ} (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i) :
    (coherentValue d (lossRatios v))^2 ≤ unrestricted v d ∧
    unrestricted v d ≤ relaxedValue d (lossRatios v) ∧
    relaxedValue d (lossRatios v) ≤ finiteFactor (Fintype.card α) *
      (coherentValue d (lossRatios v))^2 := by
  obtain ⟨h0,h1,_⟩ := joint_sandwich hv hd
  exact ⟨h0,h1,finite_bound hd fun i => noise_pos (hv i)⟩

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
