/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactSchurBranchIdentity
public import Papers.arxiv_2612_50207.SchurAboveFullRoot
public import Papers.arxiv_2612_50207.SchurIncrement
import Mathlib.Tactic

/-! # Lower bound on the limiting signal Schur complement near the bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Above the limiting full root, the Schur complement gains at least a constant
times the distance from that root in the square-root coordinate. The constant and
the spectral neighborhood are uniform on a compact set of positive penalties. -/
theorem compact_schur_lower_of_gap_lt {g k ρ : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hρ : |ρ| < 1)
    (hK : IsCompact K) (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ p ∈ K, ∀ δ ∈ Ioo 0 δ₀,
      let e := (candidateEdgeValues g k p).1
      let gap := fullRootLimit g k ρ p - e
      gap < δ → (c * (√δ - √gap)) • (1 : Two) ≤ outlierSignalSchur g k p.1 p.2 ρ (e+δ) := by
  obtain ⟨_,H,c,_,hH,hc,_,_,_,_,hder⟩ :=
    compact_exterior_schur_derivative hg hk (abs_nonneg ρ) hρ hK hp
  refine ⟨c,hc,H^2,sq_pos_of_pos hH,?_⟩
  intro p hpk δ hδ e gap hgap
  obtain ⟨hx,hy⟩ := hp hpk
  let s := fullRootLimit g k ρ p
  have hes : e ≤ s := Real.le_sqrt_of_sq_le
    (candidateEdge_sq_le_scalarSpectralSq hg hk hx hy (performanceCoordinate_spec (ρ := ρ) hg hk hx hy).1)
  have hgap₀ : 0 ≤ gap := sub_nonneg.mpr hes
  let r := √δ
  let r₀ := √gap
  let a := (r₀+r)/2
  have hr : r^2 = δ := Real.sq_sqrt hδ.1.le
  have hr₀ : r₀^2 = gap := Real.sq_sqrt hgap₀
  have hlt : r₀ < r := Real.sqrt_lt_sqrt hgap₀ hgap
  have h₀ : 0 ≤ r₀ := Real.sqrt_nonneg _
  have h₁ : r₀ < a := by dsimp only [a]; linarith only [hlt]
  have h₂ : a < r := by dsimp only [a]; linarith only [hlt]
  let F (h : ℝ) := exteriorSchurMatrix g k |ρ| p (e+h^2)
  have physical {h : ℝ} (hh : 0 < h) :
      F h = outlierSignalSchur g k p.1 p.2 |ρ| (e+h^2) :=
    exteriorSchurMatrix_eq_on_penalty_set |ρ| hg hk (fun _ hz ↦ hp hz) p hpk (h^2) (sq_pos_of_pos hh)
  have pos {h : ℝ} (hh : r₀ < h) : (F h).PosDef := by
    rw [physical (h₀.trans_lt hh)]
    apply outlierSignalSchur_posDef_of_fullRootLimit_lt hg hk hx hy
      (lt_add_of_pos_right e (sq_pos_of_pos (h₀.trans_lt hh)))
    rw [fullRootLimit_abs]
    have hdiff : gap < h^2 := hr₀ ▸ (sq_lt_sq' (by linarith only [h₀,hh]) hh)
    change s < e+h^2
    change s-e < h^2 at hdiff
    linarith only [hdiff]
  -- In the coordinate h = √(t−e), the factor 2h cancels the singular derivative.
  have slope (h : ℝ) (hh : h ∈ Icc a r) :
      DifferentiableAt ℝ F h ∧ (2*c) • (1 : Two) ≤ deriv F h := by
    have hpos := h₀.trans_lt (h₁.trans_le hh.1)
    have htop : h^2 < H^2 := by
      have hle := pow_le_pow_left₀ hpos.le hh.2 2
      exact (hle.trans_eq hr).trans_lt hδ.2
    obtain ⟨hd,_,hlow⟩ := hder p hpk (h^2) ⟨sq_pos_of_pos hpos,htop⟩
    have dt : HasDerivAt (fun z : ℝ ↦ e+z^2) (2*h) h := by
      simpa using (hasDerivAt_pow 2 h).const_add e
    have dF := hd.differentiableAt.hasDerivAt.scomp h dt
    change HasDerivAt F ((2*h) • deriv (exteriorSchurMatrix g k |ρ| p) (e+h^2)) h at dF
    refine ⟨dF.differentiableAt,?_⟩
    rw [dF.deriv]
    rw [Real.sqrt_sq hpos.le] at hlow
    have hscale := smul_le_smul_of_nonneg_left hlow (show 0 ≤ 2*h by positivity)
    rwa [smul_smul,show 2*h*(c/h) = 2*c by field_simp] at hscale
  have inc := schur_increment_lower_bound (F := F) h₂
    (fun h hh ↦ (slope h hh).1.continuousAt.continuousWithinAt)
    (pos h₁).isHermitian (pos hlt).isHermitian
    (fun t ht ↦ (slope t ⟨ht.1.le,ht.2.le⟩).1)
    (fun t ht ↦ (slope t ⟨ht.1.le,ht.2.le⟩).2)
  have lower := inc.trans (sub_le_self _ (pos h₁).posSemidef.nonneg)
  rw [show 2*c*(r-a) = c*(r-r₀) by dsimp only [a]; ring,
    physical (h₀.trans_lt hlt),hr] at lower
  exact outlierSignalSchur_lower_of_abs lower

/-- The weak-gap bound in Proposition A.2. For every fixed compact penalty set there
are common positive constants c and δ₀. The bound includes equality at the detection
threshold and equality in the condition on the gap. -/
theorem compact_weak_gap_schur_lower_bound {g k ρ : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hρ : |ρ| < 1)
    (hK : IsCompact K) (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ p ∈ K, ∀ δ ∈ Ioo 0 δ₀,
      let e := (candidateEdgeValues g k p).1
      fullRootLimit g k ρ p - e ≤ δ/2 →
      (c * √δ) • (1 : Two) ≤ outlierSignalSchur g k p.1 p.2 ρ (e+δ) := by
  obtain ⟨b,hb,δ₀,hδ₀,hl⟩ := compact_schur_lower_of_gap_lt hg hk hρ hK hp
  have hs : 1 < √(2 : ℝ) := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hcoef : 0 < 1 - 1/√(2 : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs)
  refine ⟨b*(1-1/√2),mul_pos hb hcoef,δ₀,hδ₀,?_⟩
  intro p hpk δ hδ e hgap
  apply le_trans _ (hl p hpk δ hδ (hgap.trans_lt (half_lt_self hδ.1)))
  apply smul_le_smul_of_nonneg_right _ (zero_le_one : (0 : Two) ≤ 1)
  calc
    b*(1-1/√2)*√δ = b*(√δ-√(δ/2)) := by rw [Real.sqrt_div hδ.1.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.sqrt_le_sqrt hgap) _) hb.le

end Papers.arxiv_2612_50207.SphericalDesign
