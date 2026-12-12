module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2607_10119.Concentration
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite variance of independent fair component swaps

The moment identities in this file are used for the two concentration estimates in Section 5.
-/

namespace Papers.arxiv_2607_10119

public section

open Cslib.Probability.PMF
open scoped BigOperators

variable {Ω X K : Type*} [Fintype Ω] [Fintype X]

theorem expectation_const (μ : PMF Ω) (c : ℝ) :
    expectation μ (fun _ ↦ c) = c := by
  rw [expectation, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

theorem expectation_add (μ : PMF Ω) (f g : Ω → ℝ) :
    expectation μ (fun x ↦ f x + g x) = expectation μ f + expectation μ g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_mul_const (μ : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    expectation μ (fun x ↦ f x * c) = expectation μ f * c := by
  simp only [expectation, Finset.sum_mul, mul_assoc]

theorem expectation_div_const (μ : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    expectation μ (fun x ↦ f x / c) = expectation μ f / c := by
  simp only [expectation, ← mul_div_assoc, ← Finset.sum_div]

theorem expectation_mono (μ : PMF Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation μ f ≤ expectation μ g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem expectation_sum (μ : PMF Ω) (s : Finset K) (f : K → Ω → ℝ) :
    expectation μ (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, expectation μ (f j) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem expectation_map (μ : PMF Ω) (f : Ω → X) (g : X → ℝ) :
    expectation (μ.map f) g = expectation μ (fun x ↦ g (f x)) :=
  sum_map_mul μ f g

theorem expectation_bind (μ : PMF Ω) (κ : Ω → PMF X) (f : X → ℝ) :
    expectation (μ.bind κ) f = expectation μ (fun x ↦ expectation (κ x) f) :=
  sum_bind_mul μ κ f

theorem variance_map (μ : PMF Ω) (f : Ω → X) (g : X → ℝ) :
    variance (μ.map f) g = variance μ (fun x ↦ g (f x)) := by
  simp only [variance, expectation_map]

theorem variance_div_const (μ : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    variance μ (fun x ↦ f x / c) = variance μ f / c ^ 2 := by
  simp only [variance, div_pow, expectation_div_const, sub_div]

/-- The law of total variance for a finite mixture. -/
theorem variance_bind (μ : PMF Ω) (κ : Ω → PMF X) (f : X → ℝ) :
    variance (μ.bind κ) f =
      expectation μ (fun x ↦ variance (κ x) f) +
        variance μ (fun x ↦ expectation (κ x) f) := by
  simp only [variance, expectation_bind, expectation_sub]
  ring

theorem variance_add_const (μ : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    variance μ (fun x ↦ f x + c) = variance μ f := by
  simp only [variance, expectation_add, expectation_const]
  have ht : expectation μ (fun x ↦ (f x + c) ^ 2) =
      expectation μ (fun x ↦ f x ^ 2) + expectation μ f * (2 * c) + c ^ 2 := by
    calc
      _ = expectation μ (fun x ↦ f x ^ 2 + f x * (2 * c) + c ^ 2) := by
        congr 1
        funext x
        ring
      _ = _ := by
        simp only [expectation_add, expectation_mul_const, expectation_const]
  rw [ht]
  ring

private noncomputable def centeredBit (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

private theorem centeredBit_not (b : Bool) : centeredBit (!b) = -centeredBit b := by
  cases b <;> norm_num [centeredBit]

private theorem centeredBit_sq (b : Bool) : centeredBit b ^ 2 = 1 / 4 := by
  cases b <;> norm_num [centeredBit]

private noncomputable def flipChoice (i : K) : (K → Bool) ≃ (K → Bool) := by
  classical
  exact Equiv.piCongrRight (fun j ↦ if j = i then Equiv.boolNot else Equiv.refl Bool)

private theorem flipChoice_apply_self (i : K) (η : K → Bool) :
    flipChoice i η i = !η i := by
  classical
  simp [flipChoice, Equiv.piCongrRight]

private theorem flipChoice_apply_ne {i j : K} (h : j ≠ i) (η : K → Bool) :
    flipChoice i η j = η j := by
  classical
  simp [flipChoice, Equiv.piCongrRight, h]

variable [Fintype K]

private theorem expectation_uniform_flip (i : K) (f : (K → Bool) → ℝ)
    [DecidableEq K] :
    expectation (uniformOfFintype (K → Bool)) f =
      expectation (uniformOfFintype (K → Bool)) (fun η ↦ f (flipChoice i η)) := by
  have h := expectation_map_equiv (uniformOfFintype (K → Bool)) (flipChoice i) f
  rwa [uniformOfFintype_map_equiv] at h

private theorem expectation_uniform_centeredBit (i : K) [DecidableEq K] :
    expectation (uniformOfFintype (K → Bool)) (fun η ↦ centeredBit (η i)) = 0 := by
  have h := expectation_uniform_flip i (fun η ↦ centeredBit (η i))
  simp only [flipChoice_apply_self, centeredBit_not] at h
  have hn : expectation (uniformOfFintype (K → Bool)) (fun η ↦ -centeredBit (η i)) =
      -expectation (uniformOfFintype (K → Bool)) (fun η ↦ centeredBit (η i)) := by
    simp only [expectation, mul_neg, Finset.sum_neg_distrib]
  rw [hn] at h
  linarith

private theorem expectation_uniform_two_centeredBits {i j : K} (hij : i ≠ j)
    [DecidableEq K] :
    expectation (uniformOfFintype (K → Bool))
      (fun η ↦ centeredBit (η i) * centeredBit (η j)) = 0 := by
  have h := expectation_uniform_flip i (fun η ↦ centeredBit (η i) * centeredBit (η j))
  simp only [flipChoice_apply_self, flipChoice_apply_ne hij.symm, centeredBit_not, neg_mul] at h
  simp only [expectation, mul_neg, Finset.sum_neg_distrib] at h ⊢
  linarith

/-- An affine score of independent fair bits has variance one quarter of the squared
coefficients summed over its coordinates. -/
theorem variance_uniform_affine_bit_sum [DecidableEq K] (c : ℝ) (d : K → ℝ) :
    variance (uniformOfFintype (K → Bool))
      (fun η ↦ c + ∑ i, if η i then d i else 0) = (∑ i, d i ^ 2) / 4 := by
  let μ := uniformOfFintype (K → Bool)
  let g (i : K) (η : K → Bool) := centeredBit (η i) * d i
  have hi (η : K → Bool) (i : K) : (if η i then d i else 0) = g i η + d i / 2 := by
    cases h : η i <;> simp [g, centeredBit, h] <;> ring
  have hscore (η : K → Bool) :
      c + (∑ i, if η i then d i else 0) = (∑ i, g i η) + (c + ∑ i, d i / 2) := by
    simp only [hi, Finset.sum_add_distrib]
    ring
  simp only [hscore, variance_add_const]
  change variance μ (fun η ↦ ∑ i, g i η) = _
  have hmean : expectation μ (fun η ↦ ∑ i, g i η) = 0 := by
    simp only [expectation_sum, g, expectation_mul_const, μ, expectation_uniform_centeredBit,
      zero_mul, Finset.sum_const_zero]
  have hpair (i j : K) : expectation μ (fun η ↦ g i η * g j η) =
      if i = j then d i ^ 2 / 4 else 0 := by
    have hg (η : K → Bool) :
        g i η * g j η = (centeredBit (η i) * centeredBit (η j)) * (d i * d j) := by
      dsimp [g]
      ring
    simp only [hg, expectation_mul_const]
    by_cases h : i = j
    · subst j
      simp only [ite_true, ← pow_two, centeredBit_sq, expectation_const, one_div]
      ring
    · simp only [h, ite_false, μ, expectation_uniform_two_centeredBits h, zero_mul]
  simp only [variance, hmean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  have hsq (η : K → Bool) : (∑ i, g i η) ^ 2 = ∑ i, ∑ j, g i η * g j η := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [hsq, expectation_sum, hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_div]

end

end Papers.arxiv_2607_10119
