/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBulkTransformRows
public import Papers.arxiv_2612_50207.SchurWeightedFinite
public import Papers.arxiv_2612_50207.GaussianNoiseEdgeFromGOE
public import Papers.arxiv_2612_50207.OraclePenaltyTransfer
public import Papers.arxiv_2612_50207.GaussianNoiseEdgeRestoration
public import Papers.arxiv_2612_50207.SignalSchurNormLimit
import Mathlib.Tactic

/-! # Exterior transforms of the covariance-weighted Gaussian spectral measure -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "I[" p "," q "]" => Fin p ⊕ Fin q

/-- Positive-sign transform ∫(t−s)⁻¹ dμ(s), obtained by solving the finite Schur
identity for the weighted trace. Here t>1, so the coefficient matrix is invertible. -/
noncomputable def bulkCauchyLimit (g k x y t : ℝ) : Two :=
  let E := dysonCoefficient t
  let u := exteriorTracePair g k x y t
  E⁻¹ * (E-dysonTraceMatrix t u.1 u.2) * E⁻¹

private theorem transform_eq {r p q : ℕ} (n : ℕ) (W : Matrix (Fin r) (I[p,q]) ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 < t) :
    let E := dysonCoefficient t
    let F : Two := fun i j ↦ (effectiveBlock n x y t i j W).trace/n
    ridgeMatrixTraceTest n (bulkGram n W) x y (fun z ↦ (t-z)⁻¹) =
      E⁻¹ * (((r:ℝ)/n) • E-F) * E⁻¹ := by
  intro E F
  let G := ridgeMatrixTraceTest n (bulkGram n W) x y (fun z ↦ (t-z)⁻¹)
  have hdet : IsUnit E.det := by
    rw [isUnit_iff_ne_zero]
    have ht' : t^2 ≠ 1 := by nlinarith only [ht,sq_nonneg (t-1)]
    simpa [E,dysonCoefficient,det_fin_two,sq,sub_ne_zero] using ht'
  have hg := (bulkExterior_above_one n W hx hy ht).2
  have h := effectiveBlock_trace_eq_weighted_resolvent n W hx hy (t := t) (fun j ↦ by
    have he := hg j
    change selectedRidgeRoot x y j (bulkGram n W) + (t-1) ≤ t at he
    linarith)
  have hneg : ridgeMatrixTraceTest n (bulkGram n W) x y (fun z ↦ (z-t)⁻¹) = -G := by
    simp only [G,ridgeMatrixTraceTest,← Finset.sum_neg_distrib,← smul_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← neg_sub t, inv_neg, neg_smul, smul_neg]
  change F = ((r:ℝ)/n) • E + E * _ * E at h
  rw [hneg] at h
  have eqn : ((r:ℝ)/n) • E-F = E*G*E := by rw [h]; noncomm_ring
  rw [eqn, ← Matrix.mul_assoc E⁻¹ (E*G) E, ← Matrix.mul_assoc E⁻¹ E G,
    Matrix.nonsing_inv_mul E hdet,one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv E hdet,mul_one]

/-- Convergence of the normalized weighted Cauchy transform above one, along
convergent positive penalties, for raw and sample-centered Gaussian rows. -/
theorem canonicalBulk_transform_tendsto (p q : ℕ → ℕ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) (xn yn : ℕ → ℝ)
    (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y)) (c : Bool) (t : ℝ)
    (ht : 1 < t) :
    TendsToZeroInProbability (fun n ↦ canonicalBulkLaw n (p n) (q n)) (fun n d ↦
      ‖ridgeMatrixTraceTest n (canonicalBulkGram n (p n) (q n) c d) (xn n) (yn n)
        (fun z ↦ (t-z)⁻¹) - bulkCauchyLimit g k x y t‖) := by
  let W n := canonicalBulkRows n (p n) (q n) c
  let P n := canonicalBulkLaw n (p n) (q n)
  let F := dysonTraceMatrix t (exteriorTracePair g k x y t).1 (exteriorTracePair g k x y t).2
  let A (n : ℕ) (d : CanonicalBulkSample n (p n) (q n)) : Two := fun i j ↦
    (effectiveBlock n (xn n) (yn n) t i j (W n d)).trace/n
  have heff (i j : Fin 2) := gaussian_effectiveBlock_trace_tendsto P W
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn ↦ canonicalBulkRows_coordinates n (p n) (q n) c hn)
    hg hk hx hy ht hp hq (bulkRowCount_div_tendsto_one c) i j
  obtain ⟨D,_,hD⟩ := canonicalBulkRows_design_bound p q hg hk hp hq c
  let b := min x y * (t-1)/2
  let δ n := t * max |xn n-x| |yn n-y|
  have hb : 0 < b := half_pos (mul_pos (lt_min hx hy) (sub_pos.mpr ht))
  have hd : Tendsto δ atTop (𝓝 0) := penalty_displacement_tendsto t hxn hyn
  have hA : TendsToZeroInProbability P (fun n d ↦ ‖A n d-F‖) := by
    apply signalSchurNormLimit_of_entries
    intro i j
    have herr : Tendsto (fun n ↦ ((|t|+1)^2*D^2)*((1/b)^2*δ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hd.const_mul ((1/b)^2)).const_mul ((|t|+1)^2*D^2)
    apply probability_transfer hD herr _ (heff i j)
    filter_upwards [hd.eventually_lt_const hb] with n hn
    intro d hsize
    have hr : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
    have hres := (bulk_oracle_penalty_resolvent n (W n d) hx hy (by linarith : 0 ≤ t)
      (sub_pos.mpr ht) (bulkExterior_above_one n _ hx hy ht).2 hn.le).2
    exact abs_transfer _ _ (F i j) _ (effectiveBlock_penalty_trace_le n (W n d) hr hsize hres i j)
  let E := dysonCoefficient t
  let φ := fun z : ℝ × Two ↦ E⁻¹*(z.1 • E-z.2)*E⁻¹
  have hφ : ContinuousAt φ (1,F) := by dsimp only [φ]; fun_prop
  intro ε hε
  obtain ⟨δ₀,hδ,H⟩ := Metric.continuousAt_iff.mp hφ ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hA δ₀ hδ)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hxn.eventually_const_lt hx,hyn.eventually_const_lt hy,
    (Metric.tendsto_nhds.mp (bulkRowCount_div_tendsto_one c)) δ₀ hδ] with n hnx hny hn
  apply measure_mono
  intro d hd'
  by_contra h
  have hdist : dist (A n d) F < δ₀ := by
    change ¬δ₀ ≤ |‖A n d-F‖| at h
    simpa only [not_le,abs_of_nonneg (norm_nonneg _),dist_eq_norm] using h
  have hh := H (show dist (((bulkRowCount c n:ℝ)/n),A n d) (1,F) < δ₀ by
    rw [Prod.dist_eq,max_lt_iff]; exact ⟨hn,hdist⟩)
  change ε ≤ |‖ridgeMatrixTraceTest n _ _ _ _ - _‖| at hd'
  rw [abs_of_nonneg (norm_nonneg _),canonicalBulkGram_eq_rows,transform_eq n _ hnx hny ht] at hd'
  apply hd'.not_gt
  simpa only [φ,one_smul,dist_eq_norm,E,A,F,W,bulkCauchyLimit] using hh

/-- The sharp upper-edge estimate persists along any convergent positive penalty
sequence. Sample centering uses n−1 independent contrasts and the Gram divisor n. -/
theorem canonicalBulk_edge_upper (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) (xn yn : ℕ → ℝ)
    (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y)) (c : Bool)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ canonicalBulkLaw n (p n) (q n) {d | ∃ j,
      (candidateEdgeValues g k (x,y)).1+ε <
        selectedRidgeRoot (xn n) (yn n) j (canonicalBulkGram n (p n) (q n) c d)}) atTop (𝓝 0) := by
  let e := (candidateEdgeValues g k (x,y)).1
  let s := e+ε/2
  let t := e+ε
  let W n := canonicalBulkRows n (p n) (q n) c
  have he : 0 < e := (candidateEdgeValues_spec (p := (x,y)) hg hk hx hy).1.1
  have hs : 0 < s := add_pos he (half_pos hε)
  have ht : 0 < t := add_pos he hε
  have hstandard := ((hFSW.ambientTranslatedLimits hg hk).shiftedPencilMoments
    (x := x) (y := y) hg hk).upperEdge hg hk hx hy
  have hu : Tendsto (fun n ↦ standardGaussianRidgeNoiseTail (bulkRowCount c n) (p n) (q n) x y s)
      atTop (𝓝 0) := by
    cases c with
    | false => exact hstandard p q hp hq _ (half_pos hε)
    | true =>
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [bulkRowCount,ite_true,Bool.true_eq,Nat.add_one_sub_one] using
        hstandard (fun m ↦ p (m+1)) (fun m ↦ q (m+1)) (shifted_ratio hp) (shifted_ratio hq)
          _ (half_pos hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu (.of_forall fun _ ↦ zero_le) ?_
  have hη : 0 < t-s := by dsimp [t,s]; linarith
  have hd := (penalty_displacement_tendsto t hxn hyn).eventually_lt_const
    (half_pos (mul_pos (lt_min hx hy) (half_pos hη)))
  filter_upwards [eventually_ge_atTop (2:ℕ),hd,hxn.eventually_const_lt hx,hyn.eventually_const_lt hy]
    with n hn hdx hnx hny
  apply (measure_mono ?_).trans (noise_tail_of_law (n := n)
    (canonicalBulkRows_coordinates n (p n) (q n) c (by omega))
    (by cases c <;> simp [bulkRowCount] <;> omega) (by cases c <;> simp [bulkRowCount])
    hx hy hs.le)
  rintro d ⟨j,hj⟩ hgood
  have hgap : BulkExterior n x y t (t-s) (W n d) := by
    intro i
    have hi := hgood i
    change selectedRidgeRoot x y i (bulkGram n (W n d)) + 0 ≤ s at hi
    change selectedRidgeRoot x y i (bulkGram n (W n d)) + (t-s) ≤ t
    linarith
  have hg' := bulk_oracle_penalty_exterior n (W n d) hx hy hnx hny ht hη hgap hdx.le j
  change selectedRidgeRoot (xn n) (yn n) j (bulkGram n (W n d)) + min ((t-s)/2) (t/2) ≤ t at hg'
  rw [canonicalBulkGram_eq_rows] at hj
  change t < selectedRidgeRoot (xn n) (yn n) j (bulkGram n (W n d)) at hj
  linarith only [hj,hg',(lt_min (half_pos hη) (half_pos ht)).le]

end Papers.arxiv_2612_50207.SphericalDesign
