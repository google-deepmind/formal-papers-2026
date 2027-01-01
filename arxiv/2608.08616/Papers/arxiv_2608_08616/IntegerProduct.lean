/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Mathlib.Data.Nat.Bits
public import Papers.arxiv_2608_08616.ArithmeticRun

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Section 5.3: products with binary integer arithmetic

A signed integer occupies one sign bit and `Nat.size` magnitude bits. The charge for a
schoolbook multiplication is the number of pairs of digit positions, up to a constant
factor. The budget test precedes multiplication. We use the independence of the two
operands when taking the expectation, without any independence assumption between the
running time of either computation and its result.

This covers both the product in Algorithm 2 and the numerator of the final batch product.
The latter keeps a common denominator, so no rational reduction is needed.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616

/-- One sign bit, also allocated for zero, and the bits of the magnitude. -/
@[expose] def intWidth (x : ℤ) : ℕ := x.natAbs.size + 1

lemma intWidth_pos (x : ℤ) : 0 < intWidth x := Nat.succ_pos _

lemma intWidth_le (x : ℤ) : intWidth x ≤ x.natAbs + 1 :=
  Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) _

lemma intWidth_mul (x y : ℤ) : intWidth (x * y) ≤ intWidth x + intWidth y := by
  have hs : (x.natAbs * y.natAbs).size ≤ x.natAbs.size + y.natAbs.size := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  simp only [intWidth, Int.natAbs_mul]
  omega

lemma intWidth_neg (x : ℤ) : intWidth (-x) = intWidth x := by simp [intWidth]

/-- Expected storage for a returned signed integer. -/
@[expose] noncomputable def meanWidth (μ : CostedPMF ℤ) : ℝ≥0∞ :=
  costExp 0 0 μ (fun x => intWidth x)

/-- The unrestricted computation whose actual operands determine the price of the operation. -/
@[expose] noncomputable def digitOp (t : ℤ → ℤ → ℕ) (op : ℤ → ℤ → ℤ) (μ ν : CostedPMF ℤ) :
    CostedPMF ℤ :=
  costBind μ fun x => costBind ν fun y => addCost 0 (t x y) (costPure (op x y))

lemma work_digitOp (t : ℤ → ℤ → ℕ) (op : ℤ → ℤ → ℤ) (μ ν : CostedPMF ℤ) :
    work (digitOp t op μ ν) = work μ + work ν +
      costExp 0 0 μ (fun x => costExp 0 0 ν (fun y => t x y)) := by
  simp only [digitOp, work_bind, work_addCost, work_pure, add_zero]
  rw [costExp_add, costExp_zero_const, add_assoc]

lemma law_digitOp (t : ℤ → ℤ → ℕ) (op : ℤ → ℤ → ℤ) (μ ν : CostedPMF ℤ) (g : ℤ → ℝ≥0∞) :
    costExp 0 0 (digitOp t op μ ν) g =
      costExp 0 0 μ (fun x => costExp 0 0 ν (fun y => g (op x y))) := by
  simp only [digitOp, costExp_costBind, costExp_addCost, costExp_costPure, zero_mul, zero_add]

/-- The cost of multiplying two independent integers factors into their mean widths. -/
lemma work_digitMul (μ ν : CostedPMF ℤ) :
    work (digitOp (fun x y => intWidth x * intWidth y) (· * ·) μ ν) =
      work μ + work ν + meanWidth μ * meanWidth ν := by
  rw [work_digitOp]
  simp only [Nat.cast_mul, costExp_zero_mul_left]
  rw [mul_comm (meanWidth μ), meanWidth, meanWidth, ← costExp_zero_mul_left _ μ
    (fun x => intWidth x)]
  exact congrArg (_ + ·) (costExp_congr _ _ _ fun x => mul_comm _ _)

lemma meanWidth_digitMul (μ ν : CostedPMF ℤ) :
    meanWidth (digitOp (fun x y => intWidth x * intWidth y) (· * ·) μ ν) ≤
      meanWidth μ + meanWidth ν := by
  rw [meanWidth, law_digitOp]
  calc
    _ ≤ costExp 0 0 μ (fun x => costExp 0 0 ν (fun y => (intWidth x : ℝ≥0∞) + intWidth y)) :=
      costExp_mono _ _ _ fun x => costExp_mono _ _ _ fun y => by
        exact_mod_cast intWidth_mul x y
    _ = _ := by
      simp only [costExp_add, costExp_zero_const, meanWidth]

namespace Budgeted

/-- Compute both operands, then check the remaining budget and perform the operation. -/
@[expose] noncomputable def binary (t : ℤ → ℤ → ℕ) (op : ℤ → ℤ → ℤ) (M N : Budgeted ℤ) :
    Budgeted ℤ :=
  M.bind fun x => N.bind fun y => compute 0 (t x y) (fun _ => op x y)

lemma Implements.binary {M N : Budgeted ℤ} {μ ν : CostedPMF ℤ}
    (h : M.Implements μ) (k : N.Implements ν) (t : ℤ → ℤ → ℕ) (op : ℤ → ℤ → ℤ) :
    (Budgeted.binary t op M N).Implements (digitOp t op μ ν) :=
  h.bind fun _ => k.bind fun _ => compute_implements _ _ _

/-- The budgeted integer program realizes the real reference law and bounds both expected
work and expected output length in the unrestricted execution. -/
@[expose] def IntProfile (M : Budgeted ℤ) (f : ℤ → ℝ) (μ : CostedPMF ℝ) (T W : ℕ) : Prop :=
  ∃ ν, M.Implements ν ∧ QuerySimulation f ν μ ∧ work ν ≤ T ∧ meanWidth ν ≤ W

variable {M N : Budgeted ℤ} {μ ν : CostedPMF ℝ} {f g d : ℤ → ℝ} {T W S U : ℕ}

lemma IntProfile.priced (h : M.IntProfile f μ T W) : M.Priced f μ T := by
  obtain ⟨ρ, hi, hs, hw, _⟩ := h
  exact ⟨ρ, hi, hs, hw⟩

lemma IntProfile.mono (h : M.IntProfile f μ T W) (ht : T ≤ S) (hw : W ≤ U) :
    M.IntProfile f μ S U := by
  obtain ⟨ρ, hi, hs, ht', hw'⟩ := h
  exact ⟨ρ, hi, hs, ht'.trans (Nat.cast_le.mpr ht), hw'.trans (Nat.cast_le.mpr hw)⟩

lemma intProfile_ret (f : ℤ → ℝ) (x : ℤ) :
    (ret x).IntProfile f (costPure (f x)) 0 (intWidth x) :=
  ⟨_, ret_implements x, .pure f x, by rw [work_pure, Nat.cast_zero], by
    rw [meanWidth, costExp_costPure]⟩

/-- Multiply two signed integers, using the lengths of both actual operands. -/
@[expose] noncomputable def intMul (M N : Budgeted ℤ) : Budgeted ℤ :=
  binary (fun x y => intWidth x * intWidth y) (· * ·) M N

lemma IntProfile.mul (h : M.IntProfile f μ T W) (k : N.IntProfile g ν S U)
    (e : ∀ x y, d (x * y) = f x * g y) :
    (intMul M N).IntProfile d (costMul 1 μ ν) (T + S + W * U) (W + U) := by
  obtain ⟨ρ, hi, hs, ht, hw⟩ := h
  obtain ⟨η, ki, ks, kt, kw⟩ := k
  refine ⟨_, hi.binary ki _ _, ?_, ?_, ?_⟩
  · exact hs.bind fun x => ks.transform _ _ _ _ (e x)
  · rw [work_digitMul, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    exact add_le_add (add_le_add ht kt) (mul_le_mul' hw kw)
  · rw [Nat.cast_add]
    exact (meanWidth_digitMul _ _).trans (add_le_add hw kw)

/-- Product with no simplifications based on the values of later factors. -/
@[expose] noncomputable def intProduct : List (Budgeted ℤ) → Budgeted ℤ
  | [] => ret 1
  | M :: L => intMul M (intProduct L)

/-- Quadratic work in the total of the mean lengths, plus the cost of generating the
factors. The decoding may include one copy of a fixed denominator per factor. -/
theorem intProduct_profile {ι : Type*} (L : List ι) {A : ι → Budgeted ℤ} {B : ι → CostedPMF ℝ}
    (decode : ℕ → ℤ → ℝ) (h0 : decode 0 1 = 1)
    (hm : ∀ n x y, decode (n + 1) (x * y) = f x * decode n y)
    (h : ∀ a ∈ L, (A a).IntProfile f (B a) T W) :
    (intProduct (L.map A)).IntProfile (decode L.length) (costProdList 1 (L.map B))
      (L.length * T + (L.length * W + 2) ^ 2) (L.length * W + 2) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.length_nil, intProduct, costProdList, zero_mul, zero_add]
    rw [← h0]
    exact (intProfile_ret _ _).mono (Nat.zero_le _) le_rfl
  | cons x L ih =>
    simp only [List.map_cons, intProduct, List.length_cons, costProdList]
    refine ((h _ List.mem_cons_self).mul
      (ih fun y hy => h _ (List.mem_cons_of_mem x hy)) (hm L.length)).mono ?_ ?_
    · calc
        _ ≤ T + (L.length * T + (L.length * W + 2) ^ 2) + W * (L.length * W + 2) +
            (W * (L.length * W + 2) + W ^ 2) := Nat.le_add_right _ _
        _ = _ := by ring
    · rw [Nat.succ_mul]
      omega

theorem intProduct_cast {ι : Type*} (L : List ι) {A : ι → Budgeted ℤ} {B : ι → CostedPMF ℝ}
    (h : ∀ a ∈ L, (A a).IntProfile Int.cast (B a) T W) :
    (intProduct (L.map A)).IntProfile Int.cast (costProdList 1 (L.map B))
      (L.length * T + (L.length * W + 2) ^ 2) (L.length * W + 2) :=
  intProduct_profile L (fun _ => Int.cast) Int.cast_one (fun _ => Int.cast_mul) h

end Budgeted

end Papers.arxiv_2608_08616
