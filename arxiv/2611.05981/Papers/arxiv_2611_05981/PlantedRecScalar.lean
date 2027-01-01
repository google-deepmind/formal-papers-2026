module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PlantedRecSplit

/-!
# Separating the scalar part of a Poissonized update
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Finset

variable {ν : Measure BitProb} [IsFiniteMeasure ν] {f : Score} {C D : ℝ} {w : ℝ × ℝ}

theorem ref_series_sum {A : Type} (s : Finset A) {u : A → Score} (a : A → ℝ)
    {M : A → ℝ} (h : ∀ i, Good (u i) (M i)) (hw : Box w) :
    refOp ν (fun x ↦ ∑ i ∈ s, a i * u i x) w =
      ∑ i ∈ s, a i * refOp ν (u i) w := by
  have he (q : BitProb) :
      move (fun x ↦ ∑ i ∈ s, a i * u i x) w q =
      ∑ i ∈ s, a i * move (u i) w q := by
    simp only [move, ← sum_add_distrib, sum_div, ← mul_div_assoc, mul_add]
  have hi (i : A) : Integrable (fun q ↦ a i * move (u i) w q) ν :=
    (move_integrable (h i) hw ν).const_mul _
  rw [refOp, funext he, integral_finsetSum s (fun i _ ↦ hi i), mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, refOp, mul_left_comm]

/-- Coefficient in the Cauchy product with the scalar exponential. -/
@[expose] def combined (ν : Measure BitProb) (c : ℝ) (f : Score) (n : ℕ) (w : ℝ × ℝ) :=
  ∑ p ∈ antidiagonal n, c ^ p.1 / p.1.factorial * ((refOp ν)^[p.2] f w / p.2.factorial)

theorem combined_step (ν : Measure BitProb) [IsFiniteMeasure ν] (c : ℝ) (hf : Good f C)
    (hw : Box w) (n : ℕ) :
    ((n : ℝ) + 1) * combined ν c f (n + 1) w =
      c * combined ν c f n w + refOp ν (combined ν c f n) w := by
  rw [combined, SoftField.convolution_succ (fun i ↦ c ^ i / i.factorial)
    (fun j ↦ (refOp ν)^[j] f w / j.factorial)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [combined, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
  have he : combined ν c f n = fun x ↦
      ∑ p ∈ antidiagonal n, c ^ p.1 / p.1.factorial / p.2.factorial *
        (refOp ν)^[p.2] f x := by
    funext x
    refine sum_congr rfl fun _ _ ↦ ?_
    ring
  rw [he, ref_series_sum (antidiagonal n)
    (u := fun p ↦ (refOp ν)^[p.2] f) _ (fun p ↦ hf.ref_power ν p.2) hw]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Function.iterate_succ_apply', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem combined_power (σ : ProbabilityMeasure BitProb) (hD : 0 ≤ D) (hf : Good f C)
    (hk : Killed f) (n : ℕ) (hw : Box w) :
    let ν := interior (D / 4) σ
    let c := D - D * mean σ (fun q ↦ (q : ℝ)) - loss ν
    (fullOp D σ)^[n] f w / n.factorial = combined ν c f n w := by
  intro ν c
  induction n generalizing w with
  | zero => simp [combined]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    rw [combined_step ν c hf hw n, ← ih hw,
      ref_local ν hw (g := fun x ↦ ((n.factorial : ℝ)⁻¹ * (fullOp D σ)^[n] f x))
        (fun x hx ↦ by rw [← ih hx, div_eq_inv_mul]),
      ref_scale, Function.iterate_succ_apply', full_split hD σ (hf.full_power_good σ D n)
        (hk.full_power_killed σ D n) hw, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    change ((n : ℝ) + 1) *
      ((c * (fullOp D σ)^[n] f w + refOp ν ((fullOp D σ)^[n] f) w) / _) = _
    field_simp

theorem full_series (σ : ProbabilityMeasure BitProb) (hD : 0 ≤ D) (hf : Good f C)
    (hk : Killed f) (hw : Box w) :
    let ν := interior (D / 4) σ
    let c := D - D * mean σ (fun q ↦ (q : ℝ)) - loss ν
    series (fullOp D σ) f w = exp c * series (refOp ν) f w := by
  intro ν c
  have ha := exp_series c
  have hb := ref_summable ν hf hw
  rw [series, series, ← ha.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm hb.norm]
  exact tsum_congr fun n ↦ combined_power σ hD hf hk n hw

end

end

end Papers.arxiv_2611_05981.PlantedRec
