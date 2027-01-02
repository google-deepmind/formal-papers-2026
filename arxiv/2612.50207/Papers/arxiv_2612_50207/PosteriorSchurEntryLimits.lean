/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSchurForms
public import Papers.arxiv_2612_50207.PosteriorSchurGaussian
public import Papers.arxiv_2612_50207.PosteriorSchurLocalization
public import Papers.arxiv_2612_50207.PosteriorSchurTrace
public import Papers.arxiv_2612_50207.PosteriorSchurTraceSymmetry
public import Papers.arxiv_2612_50207.InformativeSchurLimit
import Mathlib.Tactic

/-! # The empirical posterior Schur complement at zero in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {p q m : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- The aspect ratio in the posterior includes the single restored signal coordinate. -/
noncomputable def posteriorAspect (d n : ℕ) : ℝ := ((d+1 : ℕ) : ℝ)/n

/-- The bulk inputs at zero in posterior coordinates. The shifted pencil is in ridge
units and the traces are in posterior units. Only the three distinct traces are required. -/
structure HasPosteriorSchurBulkLimits (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin (m n)) (K n) ℝ) (ρ θx θy : ℝ) : Prop where
  gap : ∃ b : ℝ, 0 < b ∧ Tendsto (fun n ↦ P n {ω | b • 1 ≤ bulkShiftedPencil n (W n ω)
    (oracleRidgePenalty (posteriorAspect (p n) n) ρ)
    (oracleRidgePenalty (posteriorAspect (q n) n) ρ) ρ}ᶜ) atTop (𝓝 0)
  trace : ∀ i j : Fin 2, i ≤ j → TendsToZeroInProbability P (fun n ω ↦
    (ρ/(1-ρ^2)) * (effectiveBlock n (oracleRidgePenalty (posteriorAspect (p n) n) ρ)
      (oracleRidgePenalty (posteriorAspect (q n) n) ρ) ρ i j (W n ω)).trace / n -
        oraclePosteriorTraceMatrix ρ θx θy i j)

private theorem aspect_limit {d : ℕ → ℕ} {g : ℝ}
    (hd : Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 g)) :
    Tendsto (fun n ↦ posteriorAspect (d n) n) atTop (𝓝 g) := by
  have h := hd.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  simpa only [posteriorAspect, Nat.cast_add, Nat.cast_one, add_div, add_zero] using h

private theorem affine_error {P : ∀ n, Measure (Ω n)} {X Z : ∀ n, Ω n → ℝ}
    {d : ℕ → ℝ} (a b : ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hX : TendsToZeroInProbability P X) (hZ : TendsToZeroInProbability P Z) :
    TendsToZeroInProbability P (fun n ω ↦ d n + a*X n ω + b*Z n ω) := by
  intro ε hε
  let v := ε/3
  have hv : 0 < v := by dsimp [v]; positivity
  have hpos (c : ℝ) : 0 < |c|+1 := by positivity
  have small (c z : ℝ) (h : |z| < v/(|c|+1)) : |c*z| < v := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith : |c| ≤ |c|+1) (abs_nonneg z)).trans_lt
      ((lt_div_iff₀' (hpos c)).mp h)
  have hsum := (hX _ (div_pos hv (hpos a))).add (hZ _ (div_pos hv (hpos b)))
  rw [zero_add] at hsum
  have hsmall := (Metric.tendsto_nhds.mp hd v hv)
  simp only [Real.dist_eq, sub_zero] at hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hsmall] with n hn
  refine (measure_mono (t := {ω | v/(|a|+1) ≤ |X n ω|} ∪ {ω | v/(|b|+1) ≤ |Z n ω|}) ?_).trans
    (measure_union_le _ _)
  intro ω hω
  change v/(|a|+1) ≤ |X n ω| ∨ v/(|b|+1) ≤ |Z n ω|
  by_contra! h
  have hx := small a (X n ω) h.1
  have hz := small b (Z n ω) h.2
  change ε ≤ |d n + a*X n ω + b*Z n ω| at hω
  have h₁ := abs_add_le (d n) (a*X n ω)
  have h₂ := abs_add_le (d n + a*X n ω) (b*Z n ω)
  dsimp [v] at hx hz hn
  linarith

/-- After restoring the two signal columns, all four entries of the actual sample
posterior Schur complement converge to the explicit matrix in Appendix A.1. -/
theorem PairedBulkRestoration.posterior_schur_entries_of_trace_limits
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {g k θx θy : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hΔ : 1-ρ^2*θx*θy ≠ 0)
    (c : Bool) (hbulk : HasPosteriorSchurBulkLimits P (B.noise c) ρ θx θy) (i j : Fin 2) :
    TendsToZeroInProbability P (fun n ω ↦ signalSchurComplement
      (sphericalPosteriorSignalBlocks n (p n) (q n) ρ
        (fun a ↦ WithLp.toLp 2 (T c n ω a)) (B.rotation n)) i j -
      oraclePlantedSchur g k (ρ^2) θx θy i j) := by
  let a := ρ/(1-ρ^2)
  let f := if i = j then 1 else ρ
  let x n := oracleRidgePenalty (posteriorAspect (p n) n) ρ
  let y n := oracleRidgePenalty (posteriorAspect (q n) n) ρ
  let tr n (ω : Ω n) := (effectiveBlock n (x n) (y n) ρ i j (B.noise c n ω)).trace
  let F := oraclePosteriorTraceMatrix ρ θx θy
  let S n (ω : Ω n) := signalSchurComplement (empiricalShiftedBlocks
    (T c n ω) (x n) (y n) ρ (B.rotation n) (order (p n) (q n))) i j
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have hr : 1-ρ^2 ≠ 0 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 ha)).ne'
  obtain ⟨b,hb,hgap⟩ := hbulk.gap
  obtain ⟨C,G,hG,hC,hgood⟩ := B.effective_blocks_on_bulk_gap hg hk hp hq c x y ρ hb hgap
  have hX := B.schur_centered_vanishes ha.le c x y (fun _ ↦ ρ) i j G hG
    (.of_forall fun n w hw ↦ hC n w hw i j) hgood
  have hZ := effectiveBlock_trace_limits_of_upper P (B.noise c) x y ρ a F
    (oraclePosteriorTraceMatrix_transpose ρ θx θy) hbulk.trace i j
  let d n := diagonal ![posteriorAspect (p n) n,posteriorAspect (q n) n] i j -
    diagonal ![g,k] i j
  have hd : Tendsto d atTop (𝓝 0) := by
    have hp' := (aspect_limit hp).sub (tendsto_const_nhds (x := g))
    have hq' := (aspect_limit hq).sub (tendsto_const_nhds (x := k))
    fin_cases i <;> fin_cases j
    · simpa [d] using hp'
    · simp [d]
    · simp [d]
    · simpa [d] using hq'
  have hc := affine_error a f hd hX hZ
  convert hc using 1
  funext n ω
  rw [sphericalPosteriorSchur_eq_scaled_shifted (T c n ω) (B.rotation n) hρ.ne' hr,
    oraclePlantedSchur_eq_trace_mean _ _ _ _ _ hρ.ne' hΔ i j]
  change a*S n ω - (diagonal ![g,k] i j + f*F i j) =
    d n + a*(S n ω - (signalPenalty ρ (x n) (y n) i j + f * tr n ω/n)) +
      f*(a*tr n ω/n - F i j)
  dsimp only [d]
  rw [← oracle_scaled_signalPenalty (posteriorAspect (p n) n) (posteriorAspect (q n) n)
    ρ hρ.ne' hr i j]
  change a*S n ω - _ = a*(signalPenalty ρ (x n) (y n) i j) - _ + _ + _
  ring

end Papers.arxiv_2612_50207.SphericalDesign
