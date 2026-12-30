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

public import Papers.quantum_learning_and_measurement.StreamTestDisk
public import Papers.quantum_learning_and_measurement.StreamSlots

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization and the physical endpoints

Independent normalization extends to a complex affine combination at
each site by replacing one site at a time. Finite products give explicit
outcome polynomials whose real endpoints are the acceptance probabilities.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase.Stream

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  {X Y : ∀ i, Mat (n i)}

lemma tensor_split (R : ∀ i, Mat (n i)) (t : ι) {A B : Mat (n t)} {a b : ℂ}
    (hr : R t = a • A + b • B) :
    tensor R = a • slot R t A + b • slot R t B := by
  rw [← slot_smul, ← slot_smul, ← slot_add, ← hr, slot, Function.update_eq_self]

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {T H K : Mat (∀ i, n i)} {κ : ℝ}

/-- Even the complex affine coefficients may vary independently. -/
theorem normalized.affine (ht : normalized V T) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) {a b : ι → ℂ} (hab : ∀ i, a i + b i = 1) :
    (T * tensor (fun i => a i • X i + b i • Y i)).trace = 1 := by
  have aux (s : Finset ι) (R : ∀ i, Mat (n i))
      (hs : ∀ i ∈ s, R i = a i • X i + b i • Y i)
      (hr : ∀ i ∉ s, proc (V i) (R i)) : (T * tensor R).trace = 1 := by
    induction s using Finset.induction_on generalizing R with
    | empty => exact ht R (fun i => hr i (Finset.notMem_empty i))
    | @insert t s hts ih =>
      have hu (A : Mat (n t)) (ha : proc (V t) A) : (T * Stream.slot R t A).trace = 1 := by
        apply ih
        · intro i hi
          rw [Function.update_of_ne (show i ≠ t from fun h => hts (h ▸ hi))]
          exact hs i (Finset.mem_insert_of_mem hi)
        · intro i hi
          by_cases he : i = t
          · subst i
            rwa [Function.update_self]
          · rw [Function.update_of_ne he]
            exact hr i (by simp [he,hi])
      rw [tensor_split R t (hs t (Finset.mem_insert_self t s)), mul_add, Matrix.mul_smul,
        Matrix.mul_smul, trace_add, trace_smul, trace_smul, hu _ (hx t), hu _ (hy t),
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
  exact aux Finset.univ _ (fun _ _ => rfl) (fun i hi => (hi (Finset.mem_univ i)).elim)

theorem normalized.line (ht : normalized V T) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (κ : ℝ) (w : ℂ) :
    (T * tensor (fun i => Phase.line (X i) (Y i) κ w)).trace = 1 :=
  ht.affine hx hy (a := fun _ => 1/2 - w/κ) (b := fun _ => 1/2 + w/κ) (fun _ => by ring)

open Polynomial in
/-- `binaryOutcome` is given by `∑ i, ∑ j, C (H i j) * ∏ t, ((C (1/2) - Polynomial.X * C (κ :
ℂ)⁻¹) * C (X₀ t (j t) (i t)) + (C (1/2) + Polynomial.X * C (κ : ℂ)⁻¹) * C (X₁ t (j t) (i t)))`. -/
def binaryOutcome (H : Mat (∀ i, n i)) (X₀ X₁ : ∀ i, Mat (n i)) (κ : ℝ) :
    Polynomial ℂ :=
  ∑ i, ∑ j, C (H i j) *
    ∏ t, ((C (1/2) - Polynomial.X * C (κ : ℂ)⁻¹) * C (X₀ t (j t) (i t)) +
           (C (1/2) + Polynomial.X * C (κ : ℂ)⁻¹) * C (X₁ t (j t) (i t)))

omit [∀ i, DecidableEq (n i)] in
theorem binaryOutcome_eval (H : Mat (∀ i, n i)) (X Y : ∀ i, Mat (n i)) (κ : ℝ) (w : ℂ) :
    (binaryOutcome H X Y κ).eval w = (H * tensor (fun i => line (X i) (Y i) κ w)).trace := by
  simp only [binaryOutcome, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensor_apply,
    line, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]

theorem joint.outcome_sum (ht : joint V H K) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (κ : ℝ) (w : ℂ) :
    (binaryOutcome H X Y κ).eval w + (binaryOutcome K X Y κ).eval w = 1 := by
  rw [binaryOutcome_eval, binaryOutcome_eval, ← trace_add, ← add_mul, ht.2.2.line hx hy]

theorem joint.endpoints (ht : joint V H K) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hk : 0 < κ) :
    (binaryOutcome H X Y κ).eval (-((κ : ℂ) / 2)) = (rp H (tensor X) : ℂ) ∧
    (binaryOutcome H X Y κ).eval ((κ : ℂ) / 2) = (rp H (tensor Y) : ℂ) := by
  constructor
  · simp only [binaryOutcome_eval, line_left hk]
    exact (trace_re_eq ht.1 (tensor_psd fun i => (hx i).1)).symm
  · simp only [binaryOutcome_eval, line_right hk]
    exact (trace_re_eq ht.1 (tensor_psd fun i => (hy i).1)).symm

theorem joint.advantage_le_one (ht : joint V H K) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) :
    |rp H (tensor Y) - rp H (tensor X)| ≤ 1 := by
  obtain ⟨ha,hb⟩ := ht.acceptance hx
  obtain ⟨hc,hd⟩ := ht.acceptance hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
