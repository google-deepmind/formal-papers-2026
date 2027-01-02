/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SpectralRidgeLevelOrder
public import Papers.arxiv_2612_50207.SpectralCriticalEdgeLower
public import Papers.arxiv_2612_50207.GaussianMovingPenaltyRoot
public import Papers.arxiv_2612_50207.FittedLeadingRootLimit
import Mathlib.Tactic

/-! # A positive lower bound for the leading spectral eigenvalue in Corollary C.5 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- For every positive level below the critical noise value, the full spectral
matrix has a leading eigenvalue above that level with probability tending to one,
simultaneously for known means and sample centering. Both use the original
divisor n. The correlation of the two population directions can be zero. -/
theorem gaussian_paired_spectralLeadingEigenvalue_lower_bound
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    (hprod : g*k < 1) :
    let κ := (g*k)^(1/4 : ℝ)
    let L₀ := (1-κ^2)/κ
    let gx := fun n : ℕ ↦ ((p n + 1 : ℕ) : ℝ)/n
    let gy := fun n : ℕ ↦ ((q n + 1 : ℕ) : ℝ)/n
    let a := fun n ↦ (gx n * gy n)^(1/4 : ℝ)
    let Z := fun c n ↦ ccaAnalysisRows (R n) (μ n) c
    let first := fun n : ℕ ↦ (⟨0, by simp⟩ : Fin (Fintype.card (J n)))
    let L := fun c n (ω : Ω n) ↦
      (spectralMatrix_isHermitian (Z c n ω) (a n)).eigenvalues₀ (first n)
    0 < L₀ ∧ ∀ b : ℝ, 0 < b → b < L₀ →
      Tendsto (fun n ↦ P n {ω | ∀ c : Bool, b < L c n ω}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P n {ω | ∃ c : Bool, L c n ω ≤ b}) atTop (𝓝 0) := by
  intro κ L₀ gx gy a Z first L
  have hκ : 0 < κ := Real.rpow_pos_of_pos (mul_pos hg hk) _
  have hκ₁ : κ < 1 := Real.rpow_lt_one (mul_pos hg hk).le hprod (by norm_num)
  have hκ₄ : (κ^2)^2 = g*k := by
    calc (κ^2)^2 = κ^4 := by ring
         _ = (g*k)^((1/4 : ℝ) * (4 : ℕ)) :=
           (Real.rpow_mul_natCast (mul_pos hg hk).le _ 4).symm
         _ = g*k := by norm_num
  have hκsq : κ^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hκ₁) (by linarith : 0 < 1 + κ)]
  refine ⟨div_pos (sub_pos.mpr hκsq) hκ, ?_⟩
  intro b hb hb₀
  let x := fun n ↦ gx n*b/a n
  let y := fun n ↦ gy n*b/a n
  let root := fun c n (ω : Ω n) ↦ selectedRidgeRoot (x n) (y n) (first n)
    (empiricalGram (Z c n ω))
  have ha : Tendsto a atTop (𝓝 κ) :=
    (Real.continuousAt_rpow_const (g*k) (1/4 : ℝ) (Or.inl (mul_pos hg hk).ne')).tendsto.comp
      (hp.mul hq)
  have hx : Tendsto x atTop (𝓝 (g*b/κ)) := (hp.mul_const b).div ha hκ.ne'
  have hy : Tendsto y atTop (𝓝 (k*b/κ)) := (hq.mul_const b).div ha hκ.ne'
  have hx₀ := div_pos (mul_pos hg hb) hκ
  have hy₀ := div_pos (mul_pos hk hb) hκ
  have hgap := (critical_lt_edge_of_level_lt hg hk hκ hκ₁ hκ₄ hb hb₀).trans_le
    (fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx₀ hy₀).1
  obtain ⟨hgood, hbad⟩ := gaussian_paired_full_root_above_moving_threshold
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq x y a hx₀ hy₀ hx hy ha hgap
  have order (n : ℕ) (hn : 0 < n) (c : Bool) (ω : Ω n) :
      b < L c n ω ↔ a n < root c n ω := by
    have hxpos : 0 < gx n := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr hn)
    have hypos : 0 < gy n := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr hn)
    exact spectralMatrix_gt_iff_ridgeRoot_gt (Z c n ω) hn (Nat.succ_pos _) (Nat.succ_pos _)
      (Real.rpow_pos_of_pos (mul_pos hxpos hypos) _) hb
  constructor
  · apply hgood.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply congrArg (P n)
    ext ω
    exact forall_congr' fun c ↦ (order n hn c ω).symm
  · apply hbad.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply congrArg (P n)
    ext ω
    exact exists_congr fun c ↦ by simpa only [not_lt] using not_congr (order n hn c ω).symm

end Papers.arxiv_2612_50207.SphericalDesign
