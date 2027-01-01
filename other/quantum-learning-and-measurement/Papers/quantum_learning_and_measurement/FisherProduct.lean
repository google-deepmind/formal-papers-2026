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

public import Papers.quantum_learning_and_measurement.FisherMoments
public import Papers.quantum_learning_and_measurement.FisherSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent copies of an arbitrary finite-outcome experiment

The product record is a single unrestricted joint experiment. Its score
is the sum of the one-copy scores, including records of zero probability.
This gives exact additivity for normalized derivatives and an explicit
nonnegative correction for derivatives changing the total mass.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k Ω : Type*} {M : ℕ} {X D F : Mat n} {H : Ω → Mat n}

/-- The Cartesian product of the outcome records, retaining all labels. -/
def independent (M : ℕ) (H : Ω → Mat n) (y : Fin M → Ω) : Mat (Fin M → n) :=
  tensor fun i => H (y i)

theorem independent_psd (M : ℕ) (hH : ∀ y, (H y).PosSemidef) (y : Fin M → Ω) :
    (independent M H y).PosSemidef :=
  tensor_psd _ (fun _ => hH _)

theorem independent_total [Fintype Ω] (M : ℕ) (H : Ω → Mat n) :
    (∑ y, independent M H y) = copies M (∑ a, H a) := by
  ext x z
  simp only [independent, Matrix.sum_apply, tensor, of_apply, copies_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin M => Ω)
    (fun i a => H a (x i) (z i))).symm

variable [Fintype n]

lemma trace_slot_mul (i : Fin M) (Y : Fin M → Mat n) (X D : Mat n) :
    (tensor Y * slot i X D).trace = (Y i * D).trace *
      ∏ j ∈ Finset.univ.erase i, (Y j * X).trace := by
  rw [slot, tensor_mul, trace_tensor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem independent_weight (hx : X.PosSemidef) (hH : ∀ y, (H y).PosSemidef)
    (y : Fin M → Ω) : rp (independent M H y) (copies M X) =
      recordWeight (fun a => rp (H a) X) y := by
  apply Complex.ofReal_injective
  rw [trace_re_eq (independent_psd _ hH _) (copies_psd _ hx), independent,
    copies, tensor_mul, trace_tensor, recordWeight, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ => (trace_re_eq (hH _) hx).symm

lemma trace_real (hf : F.IsHermitian) (hd : D.IsHermitian) :
    (rp F D : ℂ) = (F * D).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← trace_adj hf D, hd.eq]

variable [Fintype k] {U W : Matrix n k ℂ}

/-- A null outcome has zero first derivative. -/
theorem null_outcome (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hf : F.PosSemidef) (hz : rp F X = 0) : rp F D = 0 := by
  have h := block_cauchy hf (gram_block U W)
  rw [← hX, hz, mul_zero] at h
  have hn : ‖(F * (W * Uᴴ)).trace‖ = 0 := by nlinarith [norm_nonneg (F * (W * Uᴴ)).trace]
  have he : U * Wᴴ = (W * Uᴴ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hD, he, rp_add, rp_conj hf.isHermitian, rp, norm_eq_zero.mp hn,
    Complex.zero_re, zero_add]

lemma outcome_score (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hf : F.PosSemidef) : rp F X * (rp F D / rp F X) = rp F D := by
  by_cases hz : rp F X = 0
  · rw [null_outcome hX hD hf hz, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ hz

/-- The entire first derivative of a probability factors as the original
record weight times the sum of its branch scores. -/
theorem independent_derivative (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) (y : Fin M → Ω) :
    rp (independent M H y) (tangent M X D) =
      recordWeight (fun a => rp (H a) X) y *
      recordScore (fun a => rp (H a) D / rp (H a) X) y := by
  have hx : X.PosSemidef := hX.symm ▸ posSemidef_self_mul_conjTranspose U
  have hd : D.IsHermitian := hD.symm ▸ gram_derivative_hermitian U W
  rw [tangent_slots, rp_sum, recordScore, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (∏ j ∈ Finset.univ.erase i, (H (y j) * X).trace) =
      ((∏ j ∈ Finset.univ.erase i, rp (H (y j)) X : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun _ _ => (trace_re_eq (hH _) hx).symm
  rw [rp, independent, trace_slot_mul, he, ← trace_real (hH _).isHermitian hd,
    ← Complex.ofReal_mul, Complex.ofReal_re, recordWeight,
    ← Finset.mul_prod_erase Finset.univ (fun j => rp (H (y j)) X) (Finset.mem_univ i),
    mul_right_comm, outcome_score hX hD (hH _)]

variable [Fintype Ω] [DecidableEq n] {V : Submodule ℝ (Mat n)}

omit [Fintype k] in
theorem independent_normalized (M : ℕ) (ht : tester V (∑ y, H y)) :
    normalized V (∑ y, independent M H y) := by
  rw [independent_total]
  exact ht.normalized M

/-- Exact information of independent records, retaining the total-mass
correction in case the supplied derivative is unnormalized. -/
theorem independent_information (hx : proc V X) (hX : X = U * Uᴴ)
    (hD : D = W * Uᴴ + U * Wᴴ) (hH : ∀ y, (H y).PosSemidef)
    (ht : tester V (∑ y, H y)) (M : ℕ) :
    fisher (independent M H) X D = M * oneFisher H X D +
      (M : ℝ) * (M - 1 : ℝ) * rp (∑ y, H y) D ^ 2 := by
  let p := fun a => rp (H a) X
  let s := fun a => rp (H a) D / rp (H a) X
  have hp : ∑ a, p a = 1 := by
    rw [← ht.rp_eq hx, rp_sum]
    exact Finset.sum_congr rfl fun _ _ => rp_comm _ _
  have hs (a : Ω) : p a * s a = rp (H a) D := outcome_score hX hD (hH _)
  have hm : ∑ a, p a * s a = rp (∑ y, H y) D := by
    rw [rp_comm, rp_sum]
    exact Finset.sum_congr rfl fun i _ => (hs i).trans (rp_comm _ _)
  have hv : ∑ a, p a * s a ^ 2 = oneFisher H X D := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← score_term, hs]
  have h := record_information p s hp M
  rw [hm, hv] at h
  rw [fisher]
  simp only [independent_derivative hX hD hH, independent_weight hx.1 hH]
  exact h

theorem independent_fisher (hx : proc V X) (hX : X = U * Uᴴ)
    (hD : D = W * Uᴴ + U * Wᴴ) (hH : ∀ y, (H y).PosSemidef)
    (ht : tester V (∑ y, H y)) (hz : rp (∑ y, H y) D = 0) (M : ℕ) :
    fisher (independent M H) X D = M * oneFisher H X D := by
  rw [independent_information hx hX hD hH ht, hz]
  ring


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
