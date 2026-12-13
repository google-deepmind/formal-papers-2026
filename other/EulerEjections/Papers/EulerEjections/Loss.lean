/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   A sharp free-time criterion for Euler ejections (v1, December 2026).
   Ryan Duff, research direction. AI-assisted research, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1
   Source text licensed where applicable under CC BY 4.0, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: AI-generated Lean formalization and package adaptation.
   Adapted from flyryan/three-body-lean, aec71ef. See README.md for provenance.
   No endorsement implied.
-/

public import Papers.EulerEjections.Window

/-!
# Exact change under a transverse variation

Rationalizing the potential difference removes the amplitude singularity.
On the compact test interval the coefficient remains strictly above the test
threshold at all sufficiently small amplitudes.
-/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Papers.EulerEjections

/-- Separation after a perpendicular displacement. -/
@[expose] def hyp (z r u : ℝ) := Real.sqrt (r^2 + z^2*u^2)
/-- Twice the rationalized potential loss per squared displacement. -/
@[expose] def dropCoeff (z r u : ℝ) := 2*z^2 / (r*hyp z r u*(r+hyp z r u))

lemma hyp_pos (z u : ℝ) {r : ℝ} (hr : 0 < r) : 0 < hyp z r u :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma one_drop (z u c : ℝ) {r : ℝ} (hr : 0 < r) :
    c / hyp z r u = c / r - u^2/2 * (c * dropCoeff z r u) := by
  have hp := hyp_pos z u hr
  have hs : (hyp z r u)^2 = r^2 + z^2*u^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  unfold dropCoeff
  field_simp
  linear_combination -c * hs

lemma drop_cont {α : Type*} [TopologicalSpace α] {r u : α → ℝ} {x : α}
    (z : ℝ) (hr : ContinuousAt r x) (hu : ContinuousAt u x) (hp : 0 < r x) :
    ContinuousAt (fun t => dropCoeff z (r t) (u t)) x := by
  have h := hyp_pos z (u x) hp
  have hc : ContinuousAt (fun t => hyp z (r t) (u t)) x :=
    ((hr.pow 2).add (continuousAt_const.mul (hu.pow 2))).sqrt
  exact continuousAt_const.div ((hr.mul hc).mul (hr.add hc))
    (mul_pos (mul_pos hp h) (add_pos hp h)).ne'

namespace Euler
variable {ι : Type*} [Fintype ι] (D : Euler ι)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted sum of the exact pairwise loss coefficients. -/
@[expose] def loss (r u : ℝ) := ∑ i, D.c i * dropCoeff (D.z i) r u

lemma loss_cont {α : Type*} [TopologicalSpace α] {r u : α → ℝ} {x : α}
    (hr : ContinuousAt r x) (hu : ContinuousAt u x) (hp : 0 < r x) :
    ContinuousAt (fun t => D.loss (r t) (u t)) x := by
  have H (i : ι) : ContinuousAt (fun t => D.c i * dropCoeff (D.z i) (r t) (u t)) x :=
    continuousAt_const.mul (drop_cont _ hr hu hp)
  unfold loss
  fun_prop

lemma loss_zero {r : ℝ} (hr : 0 < r) : D.loss r 0 = D.L/r^3 := by
  rw [loss, L, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dropCoeff, hyp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, Real.sqrt_sq hr.le]
  field_simp
  ring

variable {e n : E}

lemma orth_dist (r u z : ℝ) (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    ‖r • e + z • u • n‖ = hyp z r u := by
  rw [← Real.sqrt_sq (norm_nonneg _), sq_dist, real_inner_smul_left, real_inner_smul_right,
      hen, norm_smul, norm_smul, he, hn, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
      mul_one, sq_abs, sq_abs]
  simp [hyp]

lemma transverse_regular {r : ℝ} (u : ℝ) (hr : 0 < r) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) : D.Regular (r • e) (u • n) := by
  intro i
  rw [orth_dist _ _ _ he hn hen]
  exact hyp_pos _ _ hr

lemma transverse_drop {r : ℝ} (u : ℝ) (hr : 0 < r) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    D.V (r • e) (u • n) = D.U/r - u^2/2 * D.loss r u := by
  rw [V, U, loss, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [orth_dist _ _ _ he hn hen]
  exact one_drop _ _ _ hr

lemma cost_drop {r : ℝ} (u v w h : ℝ) (hr : 0 < r) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    D.cost h (r • e) (u • n) (v • e) (w • n) =
      D.cost h (r • e) 0 (v • e) 0 + (w^2 - D.loss r u * u^2)/2 := by
  rw [cost, cost, D.transverse_drop u hr he hn hen, D.V_axis]
  simp only [norm_smul, he, hn, Real.norm_eq_abs, mul_one, sq_abs, abs_of_pos hr, norm_zero]
  ring

variable {a b m h T : ℝ} {r v : ℝ → ℝ}

lemma uniform_loss (H : Ray D.U h T r v) (W : Test a b m) (hbt : b < T)
    (hgap : ∀ t ∈ Icc a b, m / t ^ 2 < D.L / (r t) ^ 3) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc a b, m/t^2 < D.loss (r t) (d*W.f t) := by
  have hi (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo 0 T :=
    ⟨W.left.trans_le ht.1, ht.2.trans_lt hbt⟩
  let f (p : ℝ × ℝ) := D.loss (r p.2) (p.1*W.f p.2) - m/p.2^2
  have hc (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt f (0,t) := by
    have hr : ContinuousAt (fun p : ℝ × ℝ => r p.2) (0,t) :=
      (H.vel t (hi t ht)).continuousAt.comp continuousAt_snd
    have hw : ContinuousAt (fun p : ℝ × ℝ => p.1 * W.f p.2) (0,t) :=
      continuousAt_fst.mul ((W.first t ht).continuousAt.comp continuousAt_snd)
    exact (D.loss_cont hr hw (H.pos t (hi t ht))).sub
      (continuousAt_const.div (continuousAt_snd.pow 2) (pow_ne_zero 2 (hi t ht).1.ne'))
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < f (0,t) := by
    simp only [f, zero_mul, D.loss_zero (H.pos t (hi t ht))]
    exact sub_pos.mpr (hgap t ht)
  obtain ⟨d,hd,hq⟩ := uniform_strict hc hp
  exact ⟨d,hd,fun t ht => sub_pos.mp (hq t ht)⟩

end Euler
end Papers.EulerEjections
