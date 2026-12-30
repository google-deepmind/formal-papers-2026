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

public import Papers.quantum_learning_and_measurement.GuardedPhaseLens

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product rule for the protected coherence

A bound in every quadrature remains valid after multiplication by a
contraction. The derivative from one site pays the product of the
retained amplitudes at the other sites. Adding absolute responses
therefore gives the exact scalar objective, with a single choice of
strengths independent of the final measurement.
-/

open Finset Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `Controls` is given by `∀ w : ℂ, (w*u).re^2 ≤ L^2 * (‖w‖^2-(w*z).re^2)`. -/
def Controls (z u : ℂ) (L : ℝ) : Prop :=
  ∀ w : ℂ, (w*u).re^2 ≤ L^2 * (‖w‖^2-(w*z).re^2)

variable {z u t : ℂ} {L R : ℝ}

theorem times_contraction (h : Controls z u L) (ht : ‖t‖ ≤ R) (hr : R ≤ 1) :
    Controls (t*z) (t*u) (L*R) := by
  intro w
  have hr0 := (norm_nonneg t).trans ht
  rw [← mul_assoc,← mul_assoc w t z,mul_pow,mul_assoc (L^2)]
  refine (h (w*t)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [norm_mul,mul_pow]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht 2) (sq_nonneg ‖w‖)
  have h2 := mul_le_mul_of_nonneg_right (show R^2 ≤ 1 by nlinarith only [hr0,hr])
    (sq_nonneg (w*t*z).re)
  linarith only [h1,h2]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `productSlope` is given by `∑ i, (∏ j ∈ univ.erase i, z j) * u i`. -/
def productSlope (z u : ι → ℂ) := ∑ i, (∏ j ∈ univ.erase i, z j) * u i

theorem product_controls {z u : ι → ℂ} {a r : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hz : ∀ i, ‖z i‖ ≤ r i) (hr : ∀ i, r i ≤ 1)
    (h : ∀ i, Controls (z i) (u i) (a i * r i)) :
    Controls (∏ i, z i) (productSlope z u) ((∑ i, a i)*(∏ i, r i)) := by
  have hr0 (i : ι) : 0 ≤ r i := (norm_nonneg _).trans (hz i)
  have hprod (S : Finset ι) : ‖∏ j ∈ S, z j‖ ≤ ∏ j ∈ S, r j := by
    rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hz j
  have hle (S : Finset ι) : ∏ j ∈ S, r j ≤ 1 :=
    prod_le_one₀ (fun j _ => hr0 j) fun j _ => hr j
  intro w
  let V := ‖w‖^2 - (w*(∏ i, z i)).re^2
  have hv : 0 ≤ V := by
    apply sub_nonneg.mpr
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_) _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hprod _).trans (hle _))
  have hp : 0 ≤ ∏ i, r i := prod_nonneg fun i _ => hr0 i
  have hsum : |(w*productSlope z u).re| ≤ ((∑ i, a i)*(∏ i, r i))*√V := by
    rw [productSlope,mul_sum,Complex.re_sum,sum_mul,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (ha i) hp) (Real.sqrt_nonneg _))
    have hloc := times_contraction (h i) (hprod (univ.erase i)) (hle _) w
    rw [mul_assoc (a i),mul_prod_erase _ r (mem_univ i),
      prod_erase_mul _ z (mem_univ i)] at hloc
    rw [sq_abs,mul_pow _ (√V),Real.sq_sqrt hv]
    exact hloc
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum 2
  rwa [sq_abs,mul_pow _ (√V),Real.sq_sqrt hv] at hsq

variable {v d : ι → ℝ} {Z : ι → Mat Wire}

/-- `coherence` is given by `∏ i, multiplier (v i) (Z i)`. -/
def coherence (v : ι → ℝ) (Z : ι → Mat Wire) := ∏ i, multiplier (v i) (Z i)

/-- `slope` is given by `productSlope (fun i => multiplier (v i) (Z i)) (fun i => (velocities v d
i * Z i).trace)`. -/
def slope (v d : ι → ℝ) (Z : ι → Mat Wire) :=
  productSlope (fun i => multiplier (v i) (Z i)) (fun i => (velocities v d i * Z i).trace)

omit [DecidableEq ι] in
theorem coherence_le (hv : ∀ i, Valid (v i)) (hZ : ∀ i, cross channelSpace (Z i)) :
    ‖coherence v Z‖ ≤ 1 := by
  rw [coherence,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => multiplier_le (hv i) (hZ i)

/-- Every feasible list admits one physical comparison vector, common
to all measurements of the final control qubit. -/
theorem coherence_controls (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i)
    (hZ : ∀ i, cross channelSpace (Z i)) :
    ∃ b ∈ cube ι, Controls (coherence v Z) (slope v d Z) (response d (lossRatios v) b) := by
  choose b hb hret hlocal using fun i => local_strength (hv i) (hZ i)
  have he : response d (lossRatios v) b =
      (∑ i, d i*b i) * ∏ i, retained (v i) (b i) := response_product _ _ _
  refine ⟨b,hb,?_⟩
  rw [he]
  refine product_controls (fun i => mul_nonneg (hd i) (hb i).1) hret
    (fun i => retained_le_one (hv i) (b i)) ?_
  intro i w
  rw [velocities,derivative_eq,mul_left_comm w,Complex.re_ofReal_mul]
  have h := arbitrary_quadrature (hlocal i) w
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (d i))]

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
