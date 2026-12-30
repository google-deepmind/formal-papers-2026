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

public import Papers.quantum_learning_and_measurement.PhaseMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Squared amplitudes and finite record probabilities
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.Certification

/-- Abbreviation for `Matrix k Unit ℂ`. -/
abbrev Col (k : Type) := Matrix k Unit ℂ

variable {k r s : Type} [Fintype k] [Fintype r] [Fintype s]

/-- `pair` is given by `(aᴴ * b) () ()`. -/
def pair (a b : Col k) : ℂ := (aᴴ * b) () ()

/-- `weight` is given by `(pair a a).re`. -/
def weight (a : Col k) : ℝ := (pair a a).re

lemma pair_sum (a b : Col k) : pair a b = ∑ i, conj (a i ()) * b i () := by
  simp [pair,Matrix.mul_apply]

lemma weight_sum (a : Col k) : weight a = ∑ i, ‖a i ()‖^2 := by
  simp only [weight,pair_sum,Complex.re_sum,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma weight_nonneg (a : Col k) : 0 ≤ weight a := by
  rw [weight_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pair_self (a : Col k) : pair a a = (weight a : ℂ) := by
  simp only [weight_sum,pair_sum,Complex.ofReal_sum,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]

lemma pair_adj (a b : Col k) : conj (pair a b) = pair b a := by
  simp only [pair_sum,map_sum,map_mul,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma pair_act (A : Matrix r k ℂ) (a : Col k) (b : Col r) :
    pair (A * a) b = pair a (Aᴴ * b) := by rw [pair,pair,conjTranspose_mul,Matrix.mul_assoc]

lemma pair_add (a b c : Col k) : pair a (b+c) = pair a b + pair a c := by
  rw [pair,Matrix.mul_add,Matrix.add_apply]; rfl

lemma pair_scale (a b : Col k) (c : ℂ) : pair a (c • b) = c * pair a b := by
  rw [pair,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]; rfl

lemma pair_sub (a b c : Col k) : pair a (b-c) = pair a b - pair a c := by
  rw [pair,Matrix.mul_sub,Matrix.sub_apply]; rfl

lemma weight_sub (a b : Col k) :
    weight (a-b) = weight a + weight b - 2*(pair a b).re := by
  have h : pair (a-b) (a-b) = pair a a - pair a b - (pair b a - pair b b) := by
    simp only [pair_sum,Matrix.sub_apply,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [weight,h,← pair_adj a b,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.conj_re]
  unfold weight
  ring

lemma weight_zero : weight (0 : Col k) = 0 := by simp [weight_sum]

lemma pair_cauchy (a b : Col k) :
    ‖pair a b‖ ≤ Real.sqrt (weight a) * Real.sqrt (weight b) := by
  rw [pair_sum,weight_sum,weight_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma sqrt_weight_sub (a b : Col k) :
    (Real.sqrt (weight a) - Real.sqrt (weight b))^2 ≤ weight (a-b) := by
  rw [weight_sub,sub_sq,Real.sq_sqrt (weight_nonneg _),Real.sq_sqrt (weight_nonneg _)]
  linarith only [(Complex.re_le_norm _).trans (pair_cauchy a b)]

lemma weight_isometry [DecidableEq k] {V : Matrix r k ℂ} (hv : Vᴴ * V = 1) (a : Col k) :
    weight (V * a) = weight a := by
  rw [weight,pair_act,← Matrix.mul_assoc,hv,Matrix.one_mul]; rfl

lemma weight_adjoint_le [DecidableEq k] {V : Matrix r k ℂ} (hv : Vᴴ * V = 1) (b : Col r) :
    weight (Vᴴ * b) ≤ weight b := by
  have h := weight_nonneg (V * (Vᴴ * b) - b)
  rw [weight_sub,weight_isometry hv,pair_act] at h
  unfold weight at *
  linarith only [h]

variable {η : Type} [Fintype η]

lemma complete_weight [DecidableEq k] {R : η → Matrix r k ℂ}
    (hr : ∑ j, (R j)ᴴ * R j = 1) (a : Col k) :
    ∑ j, weight (R j * a) = weight a := by
  simp only [weight,pair_act,← Matrix.mul_assoc _ (R _) a]
  simp only [pair,← Complex.re_sum,
    ← Matrix.sum_apply,← Matrix.mul_sum,← Matrix.sum_mul,hr,Matrix.one_mul]


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
