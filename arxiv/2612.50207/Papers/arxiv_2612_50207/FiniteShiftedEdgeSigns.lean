/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteConditionalEdge
public import Papers.arxiv_2612_50207.SchurEdgeRegularAt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Signed increments of the finite shifted edge about its zero -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- Common lower and upper slope bounds near the conditional edge control both
signed increments, with the same constants and for every displacement in the interval. -/
theorem finiteShiftedEdge_signed_sandwich {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {x r b B : ℝ} (hx : 0 < x) (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j)
    (hreg : ∀ t : ℝ, |t - finiteConditionalEdge p x h| ≤ r → SchurEdgeRegularAt p x h b B t)
    {d : ℝ} (hd : 0 < d) (hdr : d ≤ r) :
    let e := finiteConditionalEdge p x h
    (b*d ≤ finiteShiftedEdge p x h (e+d) ∧ finiteShiftedEdge p x h (e+d) ≤ B*d) ∧
      (b*d ≤ -finiteShiftedEdge p x h (e-d) ∧ -finiteShiftedEdge p x h (e-d) ≤ B*d) := by
  intro e
  let L := finiteShiftedEdge p x h
  have h₀ : |e-e| ≤ r := by simpa only [sub_self, abs_zero] using hd.le.trans hdr
  have hcenter := (hreg e h₀).1
  have hH := Real.sqrt_pos.mp (hcenter.1.trans hcenter.2)
  have he : L e = 0 := (finiteConditionalEdge_spec hn hp x hx h hh hH).2.1
  have hdiff {t : ℝ} (ht : |t-e| ≤ r) : DifferentiableAt ℝ L t :=
    (finiteShiftedEdge_hasDerivAt hn hp x h (hreg t ht).1.1 (hreg t ht).1.2).differentiableAt
  have inc {a c : ℝ} (hac : a < c) (ha : e-r ≤ a) (hc : c ≤ e+r) :
      b*(c-a) ≤ L c - L a ∧ L c - L a ≤ B*(c-a) := by
    have hnear {t : ℝ} (ht : t ∈ Icc a c) : |t-e| ≤ r := by
      obtain ⟨h₁,h₂⟩ := ht
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope L hac
      (fun s hs ↦ (hdiff (hnear hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hdiff (hnear ⟨hs.1.le,hs.2.le⟩)).differentiableWithinAt)
    have hb : deriv L t ∈ Icc b B := (hreg t (hnear ⟨ht.1.le,ht.2.le⟩)).2.2.2.2.1
    rw [hs] at hb
    exact ⟨(le_div_iff₀ (sub_pos.mpr hac)).mp hb.1, (div_le_iff₀ (sub_pos.mpr hac)).mp hb.2⟩
  have hright := inc (a := e) (c := e+d) (by linarith) (by linarith) (by linarith)
  have hleft := inc (a := e-d) (c := e) (by linarith) (by linarith) (by linarith)
  simpa only [he, add_sub_cancel_left, sub_sub_cancel, sub_zero, zero_sub] using And.intro hright hleft

end Papers.arxiv_2612_50207
