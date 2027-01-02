/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ColumnDeletionInterlacing
public import Papers.arxiv_2612_50207.GaussianLinearForm
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! # Independence after deleting the signal coordinate

In the coordinates used in the strong-signal lemma of Appendix B, the retained X coordinates
have zero covariance with every Y coordinate. We apply the Gaussian independence criterion
to the full collection of entries and then center each view separately.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory

variable {p q n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
local notation "I" => Fin (p+1) ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I

private abbrev coord (a : I) : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) a

private theorem row_cross_covariance (Z : Ω → E) {μ : E} {S : Matrix I I ℝ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian μ S) P) (a b : I) :
    cov[fun ω ↦ Z ω a, fun ω ↦ Z ω b; P] = S a b := by
  have h := hZ.covariance_fun_comp (f := coord a) (g := coord b)
    (coord a).continuous.aemeasurable (coord b).continuous.aemeasurable
  exact h.trans (covariance_eval_multivariateGaussian hS a b)

/-- If the retained rows of the population cross-covariance vanish, the retained X vector
and the entire Y vector of a Gaussian observation are independent. -/
theorem gaussian_deleteXColumn_row_indepFun (Z : Ω → E) {μ : E} {S : Matrix I I ℝ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian μ S) P) (j : Fin (p+1))
    (hxy : ∀ a b, S.toBlocks₁₂ (j.succAbove a) b = 0) :
    IndepFun (fun ω (a : Fin p) ↦ Z ω (.inl (j.succAbove a)))
      (fun ω (b : Fin q) ↦ Z ω (.inr b)) P := by
  let L : E →L[ℝ] (Fin p → ℝ) × (Fin q → ℝ) :=
    (ContinuousLinearMap.pi fun a ↦ coord (.inl (j.succAbove a))).prod
      (ContinuousLinearMap.pi fun b ↦ coord (.inr b))
  have h := hZ.hasGaussianLaw.map_fun L
  exact HasGaussianLaw.indepFun_of_covariance_eval h fun a b ↦
    (row_cross_covariance Z hS hZ (.inl (j.succAbove a)) (.inr b)).trans (hxy a b)

/-- For independent Gaussian rows the two entire data matrices are independent after
deleting column j of X. The retained columns are the same as in the interlacing theorem. -/
theorem gaussian_deleteXColumn_data_indepFun
    (R : Fin n → Ω → E) {μ : E} {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P)
    (j : Fin (p+1)) (hxy : ∀ a b, S.toBlocks₁₂ (j.succAbove a) b = 0) :
    let e := keepAfterDeletingXColumn (q := q) j
    IndepFun (fun ω ↦ (rowData R ω).submatrix id (fun a ↦ e (.inl a)))
      (fun ω ↦ (rowData R ω).submatrix id Sum.inr) P := by
  intro e
  let entries (i : Fin n) (a : I) : (Fin n → E) →L[ℝ] ℝ :=
    (coord a).comp (ContinuousLinearMap.proj i)
  let L : (Fin n → E) →L[ℝ] ((Fin n × Fin p) → ℝ) × ((Fin n × Fin q) → ℝ) :=
    (ContinuousLinearMap.pi fun a ↦ entries a.1 (e (.inl a.2))).prod
      (ContinuousLinearMap.pi fun b ↦ entries b.1 (.inr b.2))
  have hG := (iIndepFun.hasGaussianLaw (fun i ↦ (hlaw i).hasGaussianLaw) hi).map_fun L
  have hcross (a : Fin n × Fin p) (b : Fin n × Fin q) :
      cov[fun ω ↦ R a.1 ω (e (.inl a.2)), fun ω ↦ R b.1 ω (.inr b.2); P] = 0 := by
    obtain ⟨i,a⟩ := a
    obtain ⟨k,b⟩ := b
    by_cases he : i = k
    · subst k
      exact (row_cross_covariance (R i) hS (hlaw i) _ _).trans (hxy a b)
    · let f := coord (e (.inl a))
      let g := coord (Sum.inr b : I)
      have hind := (hi.indepFun he).comp f.continuous.measurable g.continuous.measurable
      exact hind.covariance_eq_zero ((hlaw i).hasGaussianLaw.map f).memLp_two
        ((hlaw k).hasGaussianLaw.map g).memLp_two
  have hind := HasGaussianLaw.indepFun_of_covariance_eval hG hcross
  let unflatten {d : ℕ} (A : Fin n × Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
    fun i k ↦ A (i,k)
  have hm (d : ℕ) : Measurable (unflatten (d := d)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ measurable_pi_apply (i,k)
  exact hind.comp (hm p) (hm q)

/-- The reduced X and full Y matrices are independent for raw rows, subtraction of the
population mean, and sample centering. Each centering operation uses only its own view. -/
theorem gaussian_deleteXColumn_indepFun_both_centerings
    (R : Fin n → Ω → E) {μ : E} {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P)
    (j : Fin (p+1)) (hxy : ∀ a b, S.toBlocks₁₂ (j.succAbove a) b = 0) :
    let e := keepAfterDeletingXColumn (q := q) j
    let X := fun (A : Matrix (Fin n) I ℝ) ↦ A.submatrix id (fun a ↦ e (.inl a))
    let Y := fun (A : Matrix (Fin n) I ℝ) ↦ A.submatrix id Sum.inr
    let Z := rowData R
    let Z₀ := rowData (fun i ω ↦ R i ω - μ)
    let Zc := fun ω ↦ sampleCenter n * Z ω
    IndepFun (fun ω ↦ X (Z ω)) (fun ω ↦ Y (Z ω)) P ∧
      IndepFun (fun ω ↦ X (Z₀ ω)) (fun ω ↦ Y (Z₀ ω)) P ∧
      IndepFun (fun ω ↦ X (Zc ω)) (fun ω ↦ Y (Zc ω)) P := by
  intro e X Y Z Z₀ Zc
  have h := gaussian_deleteXColumn_data_indepFun R hS hi hlaw j hxy
  let shift {d : ℕ} (v : Fin d → ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
      Matrix (Fin n) (Fin d) ℝ := fun i a ↦ A i a - v a
  have hs {d : ℕ} (v : Fin d → ℝ) : Measurable (shift v) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro a
    change Measurable (fun A : Matrix (Fin n) (Fin d) ℝ ↦ A i a - v a)
    fun_prop
  have hc (d : ℕ) : Measurable (fun A : Matrix (Fin n) (Fin d) ℝ ↦ sampleCenter n * A) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro a
    simp only [Matrix.mul_apply]
    fun_prop
  exact ⟨h, h.comp (hs (fun a ↦ μ (e (.inl a)))) (hs (fun b ↦ μ (.inr b))),
    h.comp (hc p) (hc q)⟩

end Papers.arxiv_2612_50207
