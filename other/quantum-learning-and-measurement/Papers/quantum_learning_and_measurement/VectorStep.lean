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

public import Papers.quantum_learning_and_measurement.VectorKraus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Action of the label instrument on the nominal state and its derivatives
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddGroup ι]
variable {S : Finset ι} {s r i : ι} {j : ℕ}

/-- Unit amplitude at the vacuum or in one signal mode. -/
def basis {α : Type} [DecidableEq α] (x : α) : α → ℝ :=
  fun y => if y = x then 1 else 0

/-- Re-expansion is the transpose of the coordinate restriction. -/
def expand (S : Finset ι) (r : ι) : Matrix (Option ι) (Option S) ℝ :=
  Matrix.of fun x y => basis (addr S r y) x

theorem expand_isometry (S : Finset ι) (s : ι) :
    (expand S s)ᵀ * expand S s = 1 := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,expand,Matrix.of_apply,basis,Matrix.one_apply]
  simp [(addr_injective S s).eq_iff,eq_comm (a:=b) (b:=a)]

theorem compress_apply (S : Finset ι) (j : ℕ) (s r : ι) (v : Option ι → ℝ) (t : Option S) :
    (compress S j s r *ᵥ v) t = coeff S j s r (addr S r t) * v (addr S r t) := by
  simp [Matrix.mulVec,dotProduct,compress,ite_mul]

theorem compress_zero (S : Finset ι) (j : ℕ) (s r : ι) :
    compress S j s r *ᵥ basis none = Real.sqrt (draw S.card j s r) • basis none := by
  ext t
  cases t <;> simp [compress_apply,coeff,piLevel,addr,basis]

/-- `tangent` is given by `fun t => level (Fintype.card ι) S.card j * basis (some i) (addr S r
t)`. -/
def tangent (S : Finset ι) (j : ℕ) (r i : ι) : Option S → ℝ :=
  fun t => level (Fintype.card ι) S.card j * basis (some i) (addr S r t)

theorem compress_refresh (hs : 0 < S.card) (j : ℕ) (s r i : ι) :
    compress S j s r *ᵥ (afterCall S j s i • basis (some i)) =
      Real.sqrt (draw S.card j s r) • tangent S (j+1) r i := by
  ext t
  rw [compress_apply]
  by_cases h : addr S r t = some i
  · simp only [tangent,Pi.smul_apply,smul_eq_mul,h,coeff,piLevel,basis,ite_true,mul_one]
    rw [← exact_refresh hs j s i]
    ring
  simp [tangent,basis,h]

omit [Fintype ι] in
theorem expand_zero (S : Finset ι) (s : ι) :
    expand S s *ᵥ basis none = basis none := by
  ext t
  simp [mulVec,dotProduct,basis,expand,addr]

theorem expand_tangent (S : Finset ι) (j : ℕ) (s i : ι) :
    expand S s *ᵥ tangent S j s i =
      (level (Fintype.card ι) S.card j * mark S s i) • basis (some i) := by
  ext a
  simp only [mulVec,dotProduct,expand,Matrix.of_apply,tangent,basis,
    Pi.smul_apply,smul_eq_mul]
  by_cases ha : a = some i
  · subst a
    have hm := addr_mask S s (some i)
    simp only [mask] at hm
    rw [← hm,Finset.mul_sum]
    simp only [ite_true,mul_one]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> rename_i h
    · simp [h]
    · simp [Ne.symm h]
  rw [ite_eq_right ha,mul_zero]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : a = addr S s t
  · subst a
    simp [ha]
  simp [h]

/-- The generator of the test family in coordinate i. -/
def generator (i : ι) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun a b => basis (some i) a * basis none b - basis none a * basis (some i) b

omit [Fintype ι] [AddGroup ι] in
theorem generator_skew (i : ι) : (generator i)ᵀ = - generator i := by
  ext a b
  simp only [Matrix.transpose_apply,generator,Matrix.of_apply,Matrix.neg_apply]
  ring

omit [AddGroup ι] in
theorem generator_vacuum (i : ι) : generator i *ᵥ basis none = basis (some i) := by
  ext a
  simp [mulVec,dotProduct,generator,basis]

/-- Evaluate the product rule through re-expansion, one call and the selected Kraus row. -/
theorem step_rule (hs : 0 < S.card) (j : ℕ) (s r i : ι) :
    compress S j s r *ᵥ (generator i *ᵥ (expand S s *ᵥ basis none) +
      expand S s *ᵥ tangent S j s i) =
      Real.sqrt (draw S.card j s r) • tangent S (j+1) r i := by
  rw [expand_zero,generator_vacuum,expand_tangent,← compress_refresh hs]
  unfold afterCall
  rw [add_smul,one_smul]

end Phase.VectorMemory



end

end Papers.quantum_learning_and_measurement
