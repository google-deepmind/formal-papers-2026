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

public import Papers.quantum_learning_and_measurement.WordBinaryCommon
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Acceptance and rejection on a family of words

First allow arbitrary randomized processing of every observed record.
For two outcomes, normalization on a real segment is enough for a
polynomial identity valid throughout the complex plane.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

variable {ι Ω : Type} {n : ι → Type} [Fintype Ω] [∀ i, Fintype (n i)]
  [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)} {κ : ℝ}

/-- Acceptance probability after summing over words. -/
def accept (slots : Ω → Finset ι) (H : ∀ w, Bool → Mat (Row n (slots w)))
    (X : ∀ i, Mat (n i)) : ℝ :=
  ∑ w, rp (H w true) (Stream.tensor (onWord (slots w) X))

section Reduction

variable {R : Ω → Type} [∀ w, Fintype (R w)]
  {G : ∀ w, R w → Mat (Row n (slots w))} {p : ∀ w, R w → ℝ}

/-- `reduce` is given by `∑ y, (if b then p w y else 1 - p w y) • G w y`. -/
def reduce (slots : Ω → Finset ι) (G : ∀ w, R w → Mat (Row n (slots w)))
    (p : ∀ w, R w → ℝ) (w : Ω) (b : Bool) : Mat (Row n (slots w)) :=
  ∑ y, (if b then p w y else 1 - p w y) • G w y

theorem reduce_test (h : Test slots S G) (hp : ∀ w y, p w y ∈ Set.Icc (0 : ℝ) 1) :
    Test slots S (reduce slots G p) := by
  constructor
  · intro w b
    refine posSemidef_sum _ fun y _ => (h.positive w y).smul ?_
    split
    · exact (hp w y).1
    · exact sub_nonneg.mpr (hp w y).2
  · intro V hv
    refine Eq.trans ?_ (h.normalized V hv)
    refine Finset.sum_congr rfl fun w _ => ?_
    have he : reduce slots G p w true + reduce slots G p w false = ∑ y, G w y := by
      simp only [reduce, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib,
        ← add_smul, add_sub_cancel, one_smul]
    rw [Fintype.sum_bool, ← trace_add, ← Matrix.add_mul, he, Matrix.sum_mul, trace_sum]

omit [∀ i, DecidableEq (n i)] in
theorem reduced_accept (G : ∀ w, R w → Mat (Row n (slots w))) (p : ∀ w, R w → ℝ)
    (X : ∀ i, Mat (n i)) :
    accept slots (reduce slots G p) X =
      ∑ w, ∑ y, p w y * rp (G w y) (Stream.tensor (onWord (slots w) X)) := by
  simp only [accept, reduce, ↓reduceIte, rp, Matrix.sum_mul, trace_sum,
    Matrix.smul_mul, trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]

end Reduction

variable {H : ∀ w, Bool → Mat (Row n (slots w))}

theorem accept_mem (h : Test slots S H) (hx : ∀ i, proc (S i) (X i)) :
    accept slots H X ∈ Set.Icc (0 : ℝ) 1 := by
  have hn (b : Bool) : 0 ≤ ∑ w, rp (H w b) (Stream.tensor (onWord (slots w) X)) :=
    Finset.sum_nonneg fun w _ => rp_nonneg (h.positive w b)
      (Stream.tensor_psd fun i => (hx i).1)
  have he := congrArg Complex.re (h.normalized X hx)
  simp only [Fintype.sum_bool, Complex.re_sum, Complex.add_re, Finset.sum_add_distrib,
    Complex.one_re] at he
  exact ⟨hn true, (le_add_of_nonneg_right (hn false)).trans_eq he⟩

/-- `outcome` is given by `∑ w, Stream.binaryOutcome (H w b) (onWord (slots w) X) (onWord (slots
w) Y) κ`. -/
def outcome (slots : Ω → Finset ι) (H : ∀ w, Bool → Mat (Row n (slots w)))
    (X Y : ∀ i, Mat (n i)) (κ : ℝ) (b : Bool) : Polynomial ℂ :=
  ∑ w, Stream.binaryOutcome (H w b) (onWord (slots w) X) (onWord (slots w) Y) κ

omit [∀ i, DecidableEq (n i)] in
theorem outcome_eval (b : Bool) (z : ℂ) :
    (outcome slots H X Y κ b).eval z =
      ∑ w, (H w b * Stream.tensor (onWord (slots w) (fun i => line (X i) (Y i) κ z))).trace := by
  simp only [outcome, Polynomial.eval_finsetSum, Stream.binaryOutcome_eval, onWord]

private theorem line_proc {d : Type} [DecidableEq d] {V : Submodule ℝ (Mat d)}
    {U W : Mat d} (hu : proc V U) (hw : proc V W) (hk : 0 < κ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-(κ / 2)) (κ / 2)) :
    proc V (line U W κ (x : ℂ)) := by
  have h₀ : -(1/2) < x / κ := (lt_div_iff₀ hk).mpr (by linarith only [hx.1])
  have h₁ : x / κ < 1/2 := (div_lt_iff₀ hk).mpr (by linarith only [hx.2])
  have he : line U W κ (x : ℂ) = blend U W (1/2 + x/κ) := by
    rw [line, blend, ← Complex.coe_smul, ← Complex.coe_smul]
    push_cast
    ring_nf
  rw [he]
  exact hu.blend hw (by linarith only [h₀]) (by linarith only [h₁])

theorem outcome_sum (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) (hk : 0 < κ) :
    outcome slots H X Y κ true + outcome slots H X Y κ false = 1 := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi := (Set.Ioo_infinite (by linarith : -(κ / 2) < κ / 2)).image
    Complex.ofReal_injective.injOn
  apply hi.mono
  rintro _ ⟨x, hx', rfl⟩
  change Polynomial.eval _ _ = _
  rw [Polynomial.eval_add, outcome_eval, outcome_eval, Polynomial.eval_one,
    ← Finset.sum_add_distrib]
  simpa only [Fintype.sum_bool] using h.normalized (fun i => line (X i) (Y i) κ (x : ℂ))
    (fun i => line_proc (hx i) (hy i) hk hx')

theorem endpoints (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) (hk : 0 < κ) :
    (outcome slots H X Y κ true).eval (-((κ : ℂ) / 2)) = (accept slots H X : ℂ) ∧
    (outcome slots H X Y κ true).eval ((κ : ℂ) / 2) = (accept slots H Y : ℂ) := by
  constructor
  · simp only [outcome_eval, line_left hk, accept, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun w _ =>
      (trace_re_eq (h.positive w true) (Stream.tensor_psd fun i => (hx i).1)).symm
  · simp only [outcome_eval, line_right hk, accept, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun w _ =>
      (trace_re_eq (h.positive w true) (Stream.tensor_psd fun i => (hy i).1)).symm

variable [∀ i, Nonempty (n i)]

theorem outcome_disk (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (hk : 0 < κ) (hm : ∀ w, wordK S X Y (slots w) ≤ κ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(outcome slots H X Y κ true).eval z‖ + ‖(outcome slots H X Y κ false).eval z‖ ≤ √2 := by
  rw [outcome_eval, outcome_eval]
  apply le_trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  have hh := disk h hv hx hy hk hm hz.le
  simp only [Fintype.sum_bool, Finset.sum_add_distrib] at hh
  exact hh.trans Stream.exp_charge_le_sqrt_two


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
