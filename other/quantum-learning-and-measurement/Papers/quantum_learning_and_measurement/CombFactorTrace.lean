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

public import Papers.quantum_learning_and_measurement.CombFactorLegal
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace norm from duality with operator contractions

The entrywise comparison is dimension dependent. The tester estimate
below will depend only on the size of the ports.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- `Contraction` is given by `∀ v, ‖act X v‖ ≤ ‖v‖`. -/
def Contraction (X : Matrix B A ℂ) : Prop := ∀ v, ‖act X v‖ ≤ ‖v‖

theorem Contraction.mul {X : Matrix B A ℂ} {Y : Matrix C B ℂ}
    (hy : Contraction Y) (hx : Contraction X) : Contraction (Y * X) := by
  intro v
  rw [act_mul]
  exact (hy _).trans (hx v)

theorem Isometric.contracts [DecidableEq A] {X : Matrix B A ℂ}
    (h : Isometric X) : Contraction X := by
  intro v
  have he : ‖act X v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), act_isometric h, inner_self_eq_norm_sq]
  nlinarith only [he, norm_nonneg v]

theorem Contraction.entry {X : Matrix B A ℂ} (h : Contraction X)
    (i : B) (j : A) : ‖X i j‖ ≤ 1 := by
  classical
  rw [← act_basisKet X]
  exact (PiLp.norm_apply_le _ _).trans ((h _).trans (basisKet_norm _).le)

/-- `traceValues` is given by `{a | ∃ X : Matrix A A ℂ, Contraction X ∧ ‖trace (X*M)‖ = a}`. -/
def traceValues (M : Matrix A A ℂ) : Set ℝ :=
  {a | ∃ X : Matrix A A ℂ, Contraction X ∧ ‖trace (X*M)‖ = a}

/-- `traceNorm` is given by `sSup (traceValues M)`. -/
def traceNorm (M : Matrix A A ℂ) : ℝ := sSup (traceValues M)

variable [DecidableEq A]

omit [DecidableEq A] in
open scoped Classical in
theorem traceValues_nonempty (M : Matrix A A ℂ) : (traceValues M).Nonempty :=
  ⟨_,1, Isometric.contracts (by simp [Isometric]),rfl⟩

omit [DecidableEq A] in
theorem trace_product_bound (X M : Matrix A A ℂ) {a : ℝ} (hx : ∀ i j, ‖X i j‖ ≤ a) :
    ‖trace (X * M)‖ ≤ (Fintype.card A : ℝ)^2 * a * ‖M‖ := by
  rw [trace]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : A, ∑ _ : A, a * ‖M‖ := by
      refine sum_le_sum (fun i _ => ?_)
      rw [diag_apply, Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum (fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hx i j) ((Matrix.norm_le_iff (norm_nonneg M)).mp le_rfl j i) (norm_nonneg _)
        ((norm_nonneg _).trans (hx i j))
    _ = _ := by simp [sq, mul_assoc]

omit [DecidableEq A] in
theorem traceValues_bdd (M : Matrix A A ℂ) : BddAbove (traceValues M) := by
  classical
  refine ⟨(Fintype.card A : ℝ)^2 * 1 * ‖M‖, ?_⟩
  rintro _ ⟨X,h,rfl⟩
  exact trace_product_bound X M h.entry

omit [DecidableEq A] in
theorem traceNorm_le (M : Matrix A A ℂ) {a : ℝ}
    (h : ∀ X : Matrix A A ℂ, Contraction X → ‖trace (X*M)‖ ≤ a) : traceNorm M ≤ a := by
  classical
  refine csSup_le (traceValues_nonempty M) ?_
  rintro _ ⟨X,hx,rfl⟩
  exact h X hx

omit [DecidableEq A] in
open scoped Classical in
theorem Contraction.le_traceNorm {X : Matrix A A ℂ} (h : Contraction X) (M : Matrix A A ℂ) :
    ‖trace (X*M)‖ ≤ traceNorm M :=
  le_csSup (traceValues_bdd M) ⟨X,h,rfl⟩

omit [DecidableEq A] in
open scoped Classical in
theorem traceNorm_nonneg (M : Matrix A A ℂ) : 0 ≤ traceNorm M :=
  (norm_nonneg _).trans ((show Contraction (1 : Matrix A A ℂ) from
    Isometric.contracts (by simp [Isometric])).le_traceNorm M)

omit [DecidableEq A] in
theorem traceNorm_upper (M : Matrix A A ℂ) : traceNorm M ≤ (Fintype.card A : ℝ)^2 * ‖M‖ := by
  classical
  apply traceNorm_le
  intro X hx
  simpa only [mul_one] using trace_product_bound X M hx.entry

theorem single_contraction (i j : A) : Contraction (Matrix.single i j (1 : ℂ)) := by
  intro v
  change ‖WithLp.toLp 2 (_ *ᵥ v.ofLp)‖ ≤ _
  rw [Matrix.single_mulVec, one_mul]
  change ‖EuclideanSpace.single i (v j)‖ ≤ _
  rw [EuclideanSpace.single, PiLp.norm_single]
  exact PiLp.norm_apply_le _ _

omit [DecidableEq A] in
theorem traceNorm_lower (M : Matrix A A ℂ) : ‖M‖ ≤ traceNorm M := by
  classical
  apply (Matrix.norm_le_iff (traceNorm_nonneg M)).mpr
  intro i j
  simpa only [trace_single_mul, one_smul] using (single_contraction j i).le_traceNorm M

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
