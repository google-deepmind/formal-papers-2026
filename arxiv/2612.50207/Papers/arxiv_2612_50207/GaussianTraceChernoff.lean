/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-! # Two-sided Gaussian tails for observables with the same law -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- Transfer the true expectation and both Chernoff tails from a representation
of a real statistic on a second probability space. -/
theorem centered_tail_of_identDistrib_subgaussian {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {ν : Measure E}
    [IsProbabilityMeasure P] {F : Ω → ℝ} {G : E → ℝ} {v : ℝ≥0}
    (hd : IdentDistrib F G P ν)
    (hg : HasSubgaussianMGF (fun z ↦ G z - ∫ w, G w ∂ν) v ν) :
    Integrable F P ∧ ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |F ω - ∫ w, F w ∂P|} ≤ 2 * exp (-t^2 / (2*(v:ℝ))) := by
  let X := fun ω ↦ F ω - ∫ w, F w ∂P
  have hX : HasSubgaussianMGF X v P := by
    apply hg.congr_identDistrib
    dsimp only [X]
    rw [hd.integral_eq]
    exact hd.symm.comp (u := fun x : ℝ ↦ x - ∫ w, G w ∂ν) (by fun_prop)
  constructor
  · have hadd := hX.integrable.add (integrable_const (μ := P) (∫ w, F w ∂P))
    change Integrable (fun ω ↦ (F ω - ∫ w, F w ∂P) + ∫ w, F w ∂P) P at hadd
    simpa only [sub_add_cancel] using hadd
  intro t ht
  have cover : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    intro ω h
    change t ≤ |X ω| at h
    rw [abs_eq_max_neg] at h
    exact le_max_iff.mp h
  exact (measureReal_mono (μ := P) cover).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hX.measure_ge_le ht) (hX.neg.measure_ge_le ht)).trans_eq (by ring)))

/-- With data Lipschitz constant 6D/(√ℓ √n η²) and covariance norm at most M,
the Maurey–Pisier variance proxy gives this explicit Chernoff exponent. -/
theorem fittedTrace_gaussian_exponent {n : ℕ} {l D M η : ℝ} (hn : 0 < n) (hl : 0 < l)
    (hD : 0 < D) (hM : 0 < M) (hη : 0 < η) (t : ℝ) :
    let K := Real.toNNReal (6*D / (sqrt l * sqrt n * η^2)) * Real.toNNReal (sqrt M)
    let v := (Real.toNNReal (π/2))^2 * K^2
    (-t^2 / (2*(v:ℝ))) = -(l/(18*π^2*D^2*M)) * n * η^4 * t^2 := by
  intro K v
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simp only [v, K, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by positivity :
    0 ≤ π/2), Real.coe_toNNReal _ (by positivity : 0 ≤ 6*D/(sqrt l*sqrt n*η^2)),
    Real.coe_toNNReal _ (sqrt_nonneg M), mul_pow, div_pow, Real.sq_sqrt hM.le,
    Real.sq_sqrt hl.le, Real.sq_sqrt hn'.le]
  field_simp
  ring

end Papers.arxiv_2612_50207
