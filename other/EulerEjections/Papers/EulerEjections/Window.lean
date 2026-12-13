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

public import Papers.EulerEjections.Hardy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Locating a destabilizing test

Apply the mean value theorem to r √r between 0 and t. This avoids derivatives
at the collision. Uniform positivity under a small perturbation follows from
compactness on a closed subinterval of the open orbit.
-/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Papers.EulerEjections

lemma uniform_strict {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (hc : ∀ t ∈ Icc a b, ContinuousAt f (0, t))
    (hp : ∀ t ∈ Icc a b, 0 < f (0, t)) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc a b, 0 < f (d,t) := by
  let S := {p : ℝ × ℝ | 0 < f p}
  have hi : {(0 : ℝ)} ×ˢ (Icc a b) ⊆ interior S := by
    rintro ⟨x,t⟩ ⟨(rfl : x = 0),ht⟩
    apply mem_interior_iff_mem_nhds.mpr
    exact (hc t ht).tendsto.eventually (lt_mem_nhds (hp t ht))
  obtain ⟨u,v,hu,_,h0,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hi
  obtain ⟨δ,hδ,hδu⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton 0)))
  obtain ⟨d,hd,hdδ⟩ := exists_between hδ
  have hdu : d ∈ u := hδu (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hdδ)
  exact ⟨d,hd,fun t ht => interior_subset (hsub (show (d,t) ∈ u ×ˢ v from ⟨hdu,hv ht⟩))⟩

lemma beyond {U L : ℝ} (hu : 0 < U) (hl : 9 * U < 8 * L) :
    ∃ k : ℝ, 0 < k ∧ mu k * (9/2) * U < L := by
  let d := (8*L - 9*U)/(72*U)
  have hd : 0 < d := div_pos (sub_pos.mpr hl) (by positivity)
  refine ⟨Real.sqrt d, Real.sqrt_pos.mpr hd, ?_⟩
  rw [mu, Real.sq_sqrt hd.le]
  unfold d
  field_simp
  linarith

namespace Ray
variable {U h T : ℝ} {r v : ℝ → ℝ} (H : Ray U h T r v)
include H

lemma expansion (h0 : r 0 = 0) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ c ∈ Ioo 0 t, r t ^ 3 = (9/2) * (U + h * r c) * t^2 := by
  let f (u : ℝ) := r u * Real.sqrt (r u)
  let g (u : ℝ) := (3/2)*v u * Real.sqrt (r u)
  have hc : ContinuousOn f (Icc 0 t) :=
    (H.cont.mul H.cont.sqrt).mono (Icc_subset_Icc_right ht.2.le)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt f (g u) u := by
    have hup : u ∈ Ioo 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    have hp := H.pos u hup
    have hs := Real.sqrt_pos.mpr hp
    have hv := H.vel u hup
    convert! hv.mul (hv.sqrt hp.ne') using 1
    unfold g
    field_simp
    nlinarith only [congrArg (fun x => v u * x) (Real.sq_sqrt hp.le)]
  obtain ⟨c,hc',hx⟩ := exists_hasDerivAt_eq_slope f g ht.1 hc hd
  refine ⟨c,hc',?_⟩
  have hcT : c ∈ Ioo 0 T := ⟨hc'.1,hc'.2.trans ht.2⟩
  have hr := H.pos c hcT
  have hrt := H.pos t ht
  simp only [g, f, h0, zero_mul, sub_zero] at hx
  have eq := congrArg (fun x => x^2) ((eq_div_iff ht.1.ne').mp hx)
  rw [mul_pow, mul_pow, mul_pow, H.energy c hcT, Real.sq_sqrt hr.le, mul_pow,
      Real.sq_sqrt hrt.le] at eq
  field_simp at eq
  linarith

lemma strong_window {L m : ℝ} (h0 : r 0 = 0) (hl : m * (9 / 2) * U < L) :
    ∃ b ∈ Ioo 0 T, ∀ t ∈ Ioc 0 b, m/t^2 < L/(r t)^3 := by
  have hc := H.cont 0 (left_mem_Icc.mpr H.time.le)
  have hlim : Tendsto (fun x => m*(9/2)*(U+h*r x)) (𝓝[Icc 0 T] 0) (𝓝 (m*(9/2)*U)) := by
    simpa only [h0, mul_zero, add_zero] using
      (hc.tendsto.const_mul h).const_add U |>.const_mul (m*(9/2))
  have hev := hlim.eventually (gt_mem_nhds hl)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hδ H.time)
  refine ⟨b, ⟨hb, hb'.trans_le (min_le_right _ _)⟩, ?_⟩
  intro t ht
  have htT : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans_lt (hb'.trans_le (min_le_right _ _))⟩
  obtain ⟨c,hc',heq⟩ := H.expansion h0 htT
  have hcd := hc'.2.trans_le ht.2 |>.trans (hb'.trans_le (min_le_left _ _))
  have hlt : m*(9/2)*(U+h*r c) < L :=
    hsub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hc'.1] using hcd,
      hc'.1.le, (hc'.2.trans htT.2).le⟩
  rw [div_lt_div_iff₀ (sq_pos_of_pos ht.1) (pow_pos (H.pos t htT) 3), heq]
  linarith only [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos ht.1)]

end Ray
end Papers.EulerEjections
