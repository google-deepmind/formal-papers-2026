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

public import Papers.quantum_learning_and_measurement.VectorRefresh

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A complete measurement instrument with only p output labels
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddGroup ι]
variable {S : Finset ι} {s r i : ι} {j : ℕ}

/-- Signal address of a physical memory level, under the retained label r. -/
def addr (S : Finset ι) (r : ι) : Option S → Option ι :=
  Option.map (fun t => t.val+r)

omit [Fintype ι] [DecidableEq ι] in
theorem addr_injective (S : Finset ι) (r : ι) : Function.Injective (addr S r) := by
  rintro (_|i) (_|j) h <;> simp_all [addr]

/-- `mask` in A complete measurement instrument with only p output labels. -/
def mask (S : Finset ι) (r : ι) : Option ι → ℝ
  | none => 1
  | some i => mark S r i

/-- `piLevel` in A complete measurement instrument with only p output labels. -/
def piLevel (S : Finset ι) (j : ℕ) (s : ι) : Option ι → ℝ
  | none => 1
  | some i => selected S j s i

/-- `coeff` is given by `Real.sqrt (draw S.card j s r)/Real.sqrt (piLevel S j s a)`. -/
def coeff (S : Finset ι) (j : ℕ) (s r : ι) (a : Option ι) :=
  Real.sqrt (draw S.card j s r)/Real.sqrt (piLevel S j s a)

/-- `compress` is given by `Matrix.of fun x y => if addr S r x = y then coeff S j s r y else 0`.
-/
def compress (S : Finset ι) (j : ℕ) (s r : ι) : Matrix (Option S) (Option ι) ℝ :=
  Matrix.of fun x y => if addr S r x = y then coeff S j s r y else 0

omit [Fintype ι] in
theorem addr_mask (S : Finset ι) (r : ι) (a : Option ι) :
    ∑ t : Option S, (if addr S r t = a then (1:ℝ) else 0) = mask S r a := by
  cases a with
  | none => simp [addr,mask]
  | some i =>
    simp only [Fintype.sum_option,addr,Option.map_none,Option.map_some,reduceCtorEq,↓reduceIte,
      Option.some.injEq,zero_add,mask,mark,← eq_sub_iff_add_eq]
    by_cases h : i-r ∈ S
    · let y : S := ⟨i-r,h⟩
      rw [Finset.sum_eq_single y]
      · simp [y,h]
      · intro b _ hb
        exact ite_eq_right (fun he => hb (Subtype.ext he))
      simp
    simp only [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun (he : x.val = i-r) => h (he ▸ x.property))

theorem compress_gram (S : Finset ι) (j : ℕ) (s r : ι) (a : Option ι) :
    ((compress S j s r)ᵀ * compress S j s r) a a =
      coeff S j s r a ^ 2 * mask S r a := by
  rw [Matrix.mul_apply,← addr_mask,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [transpose_apply,compress,of_apply]
  split <;> simp [sq]

theorem compress_off (S : Finset ι) (j : ℕ) (s r : ι)
    {a b : Option ι} (hab : a ≠ b) :
    ((compress S j s r)ᵀ * compress S j s r) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [transpose_apply,compress,of_apply]
  by_cases h : addr S r t = a
  · simp only [h,ite_eq_right hab,mul_zero]
  simp [h]

theorem pi_total (S : Finset ι) (j : ℕ) (s : ι) (a : Option ι) :
    ∑ r, draw S.card j s r * mask S r a = piLevel S j s a := by
  cases a with
  | none => simp [piLevel,mask,draw_sum]
  | some i => rfl

theorem pi_positive (hs : 0 < S.card) (j : ℕ) (s : ι) (a : Option ι) :
    0 < piLevel S j s a := by
  cases a with
  | none => exact zero_lt_one
  | some i => exact inclusion_pos hs j s i

theorem kraus_complete (hs : 0 < S.card) (j : ℕ) (s : ι) :
    (∑ r, (compress S j s r)ᵀ * compress S j s r) = 1 := by
  ext a b
  rw [Matrix.sum_apply,Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp only [ite_true,compress_gram,coeff,div_pow,
      Real.sq_sqrt (pi_positive hs j s a).le]
    simp_rw [fun r => Real.sq_sqrt (draw_pos S.card j s r).le,div_mul_eq_mul_div]
    rw [← Finset.sum_div,pi_total,div_self (pi_positive hs j s a).ne']
  rw [ite_eq_right hab]
  exact Finset.sum_eq_zero fun r _ => compress_off S j s r hab

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
