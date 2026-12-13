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

public import Papers.EulerEjections.Loss
public import Papers.EulerEjections.Parabolic

/-! # Sharpness by an actual finite-action competitor of identical duration -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Papers.EulerEjections

lemma perturb_integral {A B f : ℝ → ℝ} {a b T : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < T) (hi : IntervalIntegrable A volume 0 T)
    (hc : ContinuousOn f (Icc a b)) (hn : (∫ t in a..b, f t) < 0)
    (he : ∀ t, B t = A t + (Ioc a b).indicator f t) :
    IntervalIntegrable B volume 0 T ∧ (∫ t in (0:ℝ)..T, B t) < (∫ t in (0:ℝ)..T, A t) := by
  have hT := ha.trans (hab.trans hb)
  have hsub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha.le hb.le
  have hI : Integrable ((Ioc a b).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (hc.intervalIntegrable_of_Icc hab.le).1
  have hii := hI.intervalIntegrable (a := (0:ℝ)) (b := T)
  rw [funext he]
  refine ⟨hi.add hii, ?_⟩
  rw [intervalIntegral.integral_add hi hii, add_lt_iff_neg_left,
      intervalIntegral.integral_of_le hT.le, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right hsub, ← intervalIntegral.integral_of_le hab.le]
  exact hn

namespace Euler
variable {ι : Type*} [Fintype ι] (D : Euler ι)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b m h T : ℝ} {r v : ℝ → ℝ} {e n : E}

/-- Perturbed path using a compactly supported transverse test. -/
@[expose] def bend (r v : ℝ → ℝ) (e n : E) (W : Test a b m) (d : ℝ) : Path E :=
  ⟨fun t => r t • e, fun t => (d * W.F t) • n, fun t => v t • e,
   fun t => (d * W.G t) • n⟩

lemma cheaper (H : Ray D.U h T r v) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0)
    (W : Test a b m) (hbt : b < T)
    (hgap : ∀ t ∈ Icc a b, m / t ^ 2 < D.L / (r t) ^ 3) :
    ∃ P : Path E, D.Finite h T P ∧ P.x 0 = r 0 • e ∧ P.y 0 = 0 ∧
      P.x T = r T • e ∧ P.y T = 0 ∧ D.action h T P < D.action h T (axis r v e) := by
  obtain ⟨d,hd,hq⟩ := D.uniform_loss H W hbt hgap
  let q (t : ℝ) := D.loss (r t) (d * W.f t)
  let f (t : ℝ) := d^2/2 * (W.g t^2 - q t * W.f t^2)
  have hi (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo 0 T :=
    ⟨W.left.trans_le ht.1,ht.2.trans_lt hbt⟩
  have hqc : ContinuousOn q (Icc a b) := by
    intro t ht
    exact (D.loss_cont (H.vel t (hi t ht)).continuousAt
      (continuousAt_const.mul (W.first t ht).continuousAt)
      (H.pos t (hi t ht))).continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) :=
    continuousOn_const.mul ((W.gcont.pow 2).sub (hqc.mul (W.fcont.pow 2)))
  have hfn : (∫ t in a..b, f t) < 0 := by
    unfold f
    rw [intervalIntegral.integral_const_mul]
    exact mul_neg_of_pos_of_neg (by positivity) (W.negative hqc hq)
  have hden (t : ℝ) : D.density h (bend r v e n W d) t =
      D.density h (axis r v e) t + (Ioc a b).indicator f t := by
    by_cases ht : t ∈ Ioc a b
    · have hp := H.pos t (hi t ⟨ht.1.le,ht.2⟩)
      simp only [density, bend, axis, Test.F, Test.G, indicator_of_mem ht, f, q]
      rw [D.cost_drop _ _ _ _ hp he hn hen]
      ring
    · simp [density, bend, axis, Test.F, Test.G, indicator_of_notMem ht]
  have hbase := (D.axis_attains H he).1
  obtain ⟨hint,hlt⟩ := perturb_integral W.left W.span hbt hbase.integ hfc hfn hden
  refine ⟨bend r v e n W d, ⟨H.time,hbase.xac,?_,?_,hint⟩,rfl,?_,rfl,?_,hlt⟩
  · exact ((W.ac T).const_mul d).smul (ac_constant n 0 T)
  · filter_upwards [ae_interior 0 T, ae_restrict_of_ae W.ae_deriv] with t ht hder
    exact ⟨(H.vel t ht).smul_const e, (hder.const_mul d).smul_const n,
           D.transverse_regular _ (H.pos t ht) he hn hen⟩
  · have hnot : (0:ℝ) ∉ Ioc a b := fun ht => W.left.not_ge ht.1.le
    simp [bend, Test.F, indicator_of_notMem hnot]
  · have hnot : T ∉ Ioc a b := fun ht => hbt.not_ge ht.2
    simp [bend, Test.F, indicator_of_notMem hnot]

theorem destabilize [Nonempty ι] (hbad : ¬D.Good)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0)
    (H : Ray D.U h T r v) (h0 : r 0 = 0) :
    ∃ P : Path E, D.Finite h T P ∧ P.x 0 = r 0 • e ∧ P.y 0 = 0 ∧
      P.x T = r T • e ∧ P.y T = 0 ∧ D.action h T P < D.action h T (axis r v e) := by
  obtain ⟨k,hk,hkl⟩ := beyond D.U_pos (lt_of_not_ge hbad)
  obtain ⟨b,hb,hgap⟩ := H.strong_window h0 hkl
  obtain ⟨a,⟨W⟩⟩ := test_exists hb.1 hk
  exact D.cheaper H he hn hen W hb.2
    (fun t ht => hgap t ⟨W.left.trans_le ht.1,ht.2⟩)

/-- The Euler free-time criterion is an equivalence. -/
theorem minimizes_iff [Nonempty ι] (hh : 0 ≤ h)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0)
    (H : Ray D.U h T r v) (h0 : r 0 = 0) :
    D.Minimizes h T (axis r v e) ↔ 8*D.L ≤ 9*D.U := by
  refine ⟨fun hm => ?_, fun hg => D.minimizes hg hh he H⟩
  by_contra hbad
  obtain ⟨P,hP,hx,hy,hx',hy',hlt⟩ := D.destabilize hbad he hn hen H h0
  exact hlt.not_ge (hm.2 T P hP hx hy hx' hy')

/-- Explicit parabolic orbit. No trajectory existence assumption. -/
theorem parabolic_iff [Nonempty ι] (ht : 0 < T)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    D.Minimizes 0 T (axis (radius D.U) (speed D.U) e) ↔ 8*D.L ≤ 9*D.U :=
  D.minimizes_iff le_rfl he hn hen (parabolic D.U_pos ht) (radius_zero _)

theorem symmetric_iff {g : ℝ} (hm : 0 < m) (hg : 0 < g) (ht : 0 < T)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    let F := symmetric m g hm hg
    F.Minimizes 0 T (axis (radius F.U) (speed F.U) e) ↔ 55/4 ≤ m :=
  ((symmetric m g hm hg).parabolic_iff ht he hn hen).trans (symmetric_threshold hm hg)

end Euler
end Papers.EulerEjections
