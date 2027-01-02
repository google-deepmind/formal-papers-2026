/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OraclePenaltyResolvent
public import Papers.arxiv_2612_50207.OraclePenaltyTraceBounds
public import Papers.arxiv_2612_50207.PosteriorSchurEntryLimits
import Mathlib.Tactic

/-! # Transfer of the bulk limits to the finite-sample oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {p q : ℕ → ℕ}
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

theorem probability_transfer {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Ω n → ℝ} {G : ∀ n, Set (Ω n)} {d : ℕ → ℝ}
    (hG : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0))
    (hclose : ∀ᶠ n in atTop, ∀ ω ∈ G n, |Y n ω| ≤ d n + |X n ω|)
    (hX : TendsToZeroInProbability P X) : TendsToZeroInProbability P Y := by
  intro ε hε
  have h := hG.add (hX (ε/2) (half_pos hε))
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hclose, hd.eventually_lt_const (half_pos hε)] with n hn hsmall
  refine (measure_mono (t := (G n)ᶜ ∪ {ω | ε/2 ≤ |X n ω|}) ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hg : ω ∈ G n
  · right
    change ε/2 ≤ |X n ω|
    change ε ≤ |Y n ω| at hω
    linarith only [hω, hn ω hg, hsmall]
  · exact Or.inl hg

theorem finite_oracle_penalty_tendsto {d : ℕ → ℕ} {g : ℝ} (ρ : ℝ)
    (hd : Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 g)) :
    Tendsto (fun n ↦ oracleRidgePenalty (posteriorAspect (d n) n) ρ) atTop
      (𝓝 (oracleRidgePenalty g ρ)) := by
  have h := hd.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have h' : Tendsto (fun n ↦ posteriorAspect (d n) n) atTop (𝓝 g) := by
    simpa only [posteriorAspect, Nat.cast_add, Nat.cast_one, add_div, add_zero] using h
  exact (h'.mul_const _).div_const _

theorem penalty_displacement_tendsto {x y : ℝ} {xn yn : ℕ → ℝ} (t : ℝ)
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y)) :
    Tendsto (fun n ↦ t * max |xn n-x| |yn n-y|) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero, Real.norm_eq_abs, max_self, mul_zero] using
    (((hx.sub_const x).norm).max ((hy.sub_const y).norm)).const_mul t

theorem abs_transfer (s t f r : ℝ) (h : |s-t| ≤ r) : |s-f| ≤ r + |t-f| := by
  have H := dist_triangle s t f
  simp only [Real.dist_eq] at H
  exact H.trans (add_le_add h le_rfl)

theorem dist_transfer {E : Type*} [PseudoMetricSpace E] (s t f : E) (r : ℝ)
    (h : dist s t ≤ r) : |dist s f| ≤ r + |dist t f| := by
  simp only [abs_of_nonneg dist_nonneg]
  exact (dist_triangle s t f).trans (add_le_add h le_rfl)

/-- A fixed exterior margin and trace limits transfer to the penalties computed
from the full dimensions. The divisor is the original sample size for either
known means or sample centering. -/
theorem PairedBulkRestoration.finite_oracle_bulk_limits
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ g k X Y η : ℝ}
    (B : PairedBulkRestoration P T ρ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) (hη : 0 < η) :
    let x := oracleRidgePenalty g ρ
    let y := oracleRidgePenalty k ρ
    let a := ρ/(1-ρ^2)
    let xn n := oracleRidgePenalty (posteriorAspect (p n) n) ρ
    let yn n := oracleRidgePenalty (posteriorAspect (q n) n) ρ
    Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y ρ η (B.noise c n ω)}) atTop (𝓝 0) →
    TendsToZeroInProbability P (fun n ω ↦ dist (bulkResolventTraces n (B.noise c n ω) x y ρ)
      (a*(1-X),a*(1-Y))) →
    (∀ i j : Fin 2, TendsToZeroInProbability P (fun n ω ↦
      a*(effectiveBlock n x y ρ i j (B.noise c n ω)).trace/n - oraclePosteriorTraceMatrix ρ X Y i j)) →
    HasPosteriorSchurBulkLimits P (B.noise c) ρ X Y ∧
      TendsToZeroInProbability P (fun n ω ↦ dist
        (bulkResolventTraces n (B.noise c n ω) (xn n) (yn n) ρ) (a*(1-X),a*(1-Y))) := by
  intro x y a xn yn hgap hmarg heff
  have hden : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hx : 0 < x := div_pos (mul_pos hg hden) (sq_pos_of_pos hρ)
  have hy : 0 < y := div_pos (mul_pos hk hden) (sq_pos_of_pos hρ)
  let b := (min x y * η)/2
  have hb : 0 < b := half_pos (mul_pos (lt_min hx hy) hη)
  let d n := ρ * max |xn n - x| |yn n - y|
  let v n := (1/b)^2 * d n
  have hd : Tendsto d atTop (𝓝 0) := penalty_displacement_tendsto ρ
    (finite_oracle_penalty_tendsto ρ hp) (finite_oracle_penalty_tendsto ρ hq)
  have hv : Tendsto v atTop (𝓝 0) := by simpa only [mul_zero] using hd.const_mul ((1/b)^2)
  have hsmall := hd.eventually_lt_const hb
  let E n := {ω | BulkExterior n x y ρ η (B.noise c n ω)}
  have hres : ∀ᶠ n in atTop, ∀ ω ∈ E n,
      b • 1 ≤ bulkShiftedPencil n (B.noise c n ω) (xn n) (yn n) ρ ∧
      ‖(bulkShiftedPencil n (B.noise c n ω) (xn n) (yn n) ρ)⁻¹ -
        (bulkShiftedPencil n (B.noise c n ω) x y ρ)⁻¹‖ ≤ v n := by
    filter_upwards [hsmall] with n hn
    exact fun ω hw ↦ bulk_oracle_penalty_resolvent n (B.noise c n ω) hx hy hρ.le hη hw hn.le
  have hfloor : Tendsto (fun n ↦ P n {ω | b • 1 ≤
      bulkShiftedPencil n (B.noise c n ω) (xn n) (yn n) ρ}ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hres] with n hn
    exact measure_mono (fun ω hbad hw ↦ hbad (hn ω hw).1)
  obtain ⟨D, _, hD⟩ := B.endpoint_design_bound hg hk hp hq c
  let G n := E n ∩ {ω | (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ D}
  have hG : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0) := by
    have H := hgap.add hD
    rw [zero_add] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ ↦ zero_le)
    intro n
    change P n (G n)ᶜ ≤ _
    rw [show (G n)ᶜ = (E n)ᶜ ∪ {ω | (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ D}ᶜ from compl_inter _ _]
    exact measure_union_le _ _
  refine ⟨⟨⟨b,hb,hfloor⟩,?_⟩,?_⟩
  · intro i j _
    let C := |a| * ((|ρ|+1)^2 * D^2)
    have hCv : Tendsto (fun n ↦ C * v n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hv.const_mul C
    apply probability_transfer hG hCv _ (heff i j)
    filter_upwards [hres] with n hn
    intro ω hω
    let W := B.noise c n ω
    let F := oraclePosteriorTraceMatrix ρ X Y i j
    let s := (effectiveBlock n (xn n) (yn n) ρ i j W).trace
    let t := (effectiveBlock n x y ρ i j W).trace
    have hrows : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
    have he : |s/n-t/n| ≤ (|ρ|+1)^2 * D^2 * v n :=
      effectiveBlock_penalty_trace_le n W hrows hω.2 (hn ω hω.1).2 i j
    change |a*s/n-F| ≤ C * v n + |a*t/n-F|
    have H : |a*s/n - a*t/n| ≤ C * v n := by
      rw [mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by dsimp [C]; ring)
    exact abs_transfer (a*s/n) (a*t/n) F (C*v n) H
  · let A := g+k+1
    have hAv : Tendsto (fun n ↦ A * v n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hv.const_mul A
    apply probability_transfer (G := E) hgap hAv _ hmarg
    have hpg := hp.eventually_lt_const (show g < A by dsimp [A]; linarith)
    have hqk := hq.eventually_lt_const (show k < A by dsimp [A]; linarith)
    filter_upwards [hres,hpg,hqk] with n hn hn₁ hn₂
    intro ω hω
    exact dist_transfer _ (bulkResolventTraces n (B.noise c n ω) x y ρ) _ (A*v n)
      (bulkResolventTraces_penalty_dist_le n (B.noise c n ω) hn₁.le hn₂.le (hn ω hω).2)

/-- A fixed gap between the noise roots and the signal persists when the two
oracle penalties use the sample dimensions. The same reduced margin works
under either centering convention. -/
theorem PairedBulkRestoration.finite_oracle_root_margin
    {P : ∀ n, Measure (Ω n)} {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ g k η : ℝ}
    (B : PairedBulkRestoration P T ρ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) (hη : 0 < η) :
    let x := oracleRidgePenalty g ρ
    let y := oracleRidgePenalty k ρ
    let xn n := oracleRidgePenalty (posteriorAspect (p n) n) ρ
    let yn n := oracleRidgePenalty (posteriorAspect (q n) n) ρ
    Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y ρ η (B.noise c n ω)}) atTop (𝓝 0) →
    Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n (xn n) (yn n) ρ (min (η/2) (ρ/2))
      (B.noise c n ω)}) atTop (𝓝 0) := by
  intro x y xn yn hgap
  have hr : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hx : 0 < x := div_pos (mul_pos hg hr) (sq_pos_of_pos hρ)
  have hy : 0 < y := div_pos (mul_pos hk hr) (sq_pos_of_pos hρ)
  have hx' : Tendsto xn atTop (𝓝 x) := finite_oracle_penalty_tendsto ρ hp
  have hy' : Tendsto yn atTop (𝓝 y) := finite_oracle_penalty_tendsto ρ hq
  have hδ := (penalty_displacement_tendsto ρ hx' hy').eventually_lt_const
    (half_pos (mul_pos (lt_min hx hy) (half_pos hη)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδ, hx'.eventually_const_lt hx, hy'.eventually_const_lt hy] with n hn hxₙ hyₙ
  exact measure_mono (fun ω hbad hw ↦
    hbad (bulk_oracle_penalty_exterior n (B.noise c n ω) hx hy hxₙ hyₙ hρ hη hw hn.le))

end Papers.arxiv_2612_50207.SphericalDesign
