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

public import Papers.quantum_learning_and_measurement.StreamFisherProgram
public import Papers.quantum_learning_and_measurement.StreamSignalMix
public import Papers.quantum_learning_and_measurement.StreamProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compensating for different losses in the phase measurement

The design is frozen at X. The tensor derivative against the mixed
blocks then has the same multiplicative discount at every position.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {ι : Type} [Fintype ι]

lemma product_discount {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i ≤ 1 / 2) :
    (1-(∑ i, y i)/3)^3 ≤ ∏ i, 1/(1+y i) := by
  let Y := ∑ i, y i
  have h₁ : 0 ≤ 1-Y/3 := by unfold Y; linarith only [hs]
  have h₂ := pow_le_pow_left₀ h₁ (Real.one_sub_le_exp_neg (Y/3)) 3
  rw [← Real.exp_natCast_mul, show ((3:ℕ):ℝ) * -(Y/3) = -Y by norm_num; ring] at h₂
  apply h₂.trans
  rw [Real.exp_neg,← one_div,Finset.prod_div_distrib,Finset.prod_const_one]
  apply one_div_le_one_div_of_le (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg
    zero_lt_one (hy i))
  unfold Y
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hy i)) fun i _ =>
    by rw [add_comm]; exact Real.add_one_le_exp _

variable {n : ι → Type} [∀ i, Fintype (n i)]
  {X D Z F G : ∀ i, Mat (n i)}

/-- `discount` is given by `∏ i, 1/(1+(1-rp (X i) (Z i)))`. -/
def discount (X Z : ∀ i, Mat (n i)) : ℝ := ∏ i, 1/(1+(1-rp (X i) (Z i)))

/-- The compensated blocks depend only on the design and the nominal point. -/
def compensated (F X Z : ∀ i, Mat (n i)) : ∀ i, Mat (n i) :=
  fun i => signalMix (F i) (Z i) 1 (1-rp (X i) (Z i))

variable [∀ i, DecidableEq (n i)] {V : Spaces n}

lemma discount_score (hx : ∀ i, proc (V i) (X i)) (hz : Z ∈ phaseSet V X)
    (D : ∀ i, Mat (n i)) :
    phaseScore X D Z ^ 2 ≤ (discount X Z * listSlope D Z)^2 := by
  rw [phaseScore,mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (pow_nonneg (by linarith only [hz.2.2] : 0 ≤ 1-listLoss X Z/3) 3)
    (product_discount (fun i => (hz.1 i).loss_nonneg (hx i)) hz.2.2) 2

omit [Fintype ι] in
lemma zero_total_trace (hd : ∀ i, (D i).IsHermitian)
    (hr : ∀ i T, tester (V i) T → rp T (D i) = 0) (hf : ∀ i, tester (V i) (F i)) (i : ι) :
    (D i * F i).trace = 0 := by
  rw [trace_mul_comm,← Metrology.trace_real (hf i).1.isHermitian (hd i),hr i _ (hf i)]
  exact Complex.ofReal_zero

lemma compensated_data (hx : ∀ i, proc (V i) (X i)) (hd : ∀ i, (D i).IsHermitian)
    (hr : ∀ i T, tester (V i) T → rp T (D i) = 0) (hf : ∀ i, tester (V i) (F i))
    (hz : Z ∈ phaseSet V X) :
    (∀ i, cross (V i) (compensated F X Z i)) ∧
    (∀ i, (X i * compensated F X Z i).trace = ((1/(1+(1-rp (X i) (Z i))) : ℝ) : ℂ)) ∧
    (∀ i, (D i * compensated F X Z i).trace =
      (D i * Z i).trace * ((1/(1+(1-rp (X i) (Z i))) : ℝ) : ℂ)) := by
  have hy (i : ι) := (hz.1 i).loss_nonneg (hx i)
  have he (i : ι) : (X i * Z i).trace = 1-((1-rp (X i) (Z i) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [rp,hz.2.1 i]
  have h (i : ι) := signalMix_traces (hf i) (hx i) (hy i) zero_le_one (he i)
    (zero_total_trace hd hr hf i)
  refine ⟨fun i => signalMix_cross (hf i) (hz.1 i) zero_le_one le_rfl (hy i),?_,?_⟩
  · intro i
    simpa only [compensated,one_mul,Complex.ofReal_div,Complex.ofReal_one] using (h i).1
  intro i
  simpa only [compensated,one_mul,Complex.ofReal_div,Complex.ofReal_one,mul_one_div] using (h i).2

variable [DecidableEq ι]

omit [∀ i, DecidableEq (n i)] in
lemma discount_pair {a : ι → ℝ}
    (hx : ∀ i, (X i * G i).trace = (a i : ℂ))
    (hd : ∀ i, (D i * G i).trace = (D i * Z i).trace * (a i : ℂ)) :
    (tensor X * tensor G).trace = ((∏ i, a i : ℝ) : ℂ) ∧
    (tangent X D * tensor G).trace.im = (∏ i, a i) * listSlope D Z := by
  constructor
  · rw [tensor_pair,Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => hx i
  rw [trace_mul_comm,tangent,Matrix.mul_sum,trace_sum,Complex.im_sum,listSlope,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_slot_mul,trace_mul_comm (G i) (D i),hd i,mul_assoc]
  have he : (∏ j ∈ Finset.univ.erase i, (G j * X j).trace) =
      ∏ j ∈ Finset.univ.erase i, (a j : ℂ) :=
    Finset.prod_congr rfl fun j _ => (trace_mul_comm _ _).trans (hx j)
  rw [he,Finset.mul_prod_erase _ (fun j => (a j : ℂ)) (Finset.mem_univ i),
    ← Complex.ofReal_prod,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
        mul_comm]

/-- Both the reference trace and the exact derivative of its imaginary quadrature. -/
theorem compensated_pair (hx : ∀ i, proc (V i) (X i)) (hd : ∀ i, (D i).IsHermitian)
    (hr : ∀ i T, tester (V i) T → rp T (D i) = 0) (hf : ∀ i, tester (V i) (F i))
    (hz : Z ∈ phaseSet V X) :
    (∀ i, cross (V i) (compensated F X Z i)) ∧
    (tensor X * tensor (compensated F X Z)).trace = (discount X Z : ℂ) ∧
    (tangent X D * tensor (compensated F X Z)).trace.im = discount X Z * listSlope D Z := by
  obtain ⟨h,h₀,h₁⟩ := compensated_data hx hd hr hf hz
  exact ⟨h,discount_pair h₀ h₁⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
