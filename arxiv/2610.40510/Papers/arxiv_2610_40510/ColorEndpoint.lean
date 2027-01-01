module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorScale
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sufficient Poisson degree for coloring

Use a vanishing correction of order `1 / log q`. A second-order estimate on
`log (q/(q-1))` obtains the required cancellation in the edge contribution.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Filter Set Real
open scoped Topology

variable {q : ℕ}

lemma log_two_le : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma twice_log_le {x : ℝ} (hx : 1 ≤ x) : 2 * log x ≤ x - x⁻¹ := by
  let A : ℝ → ℝ := fun u => u - u⁻¹ - 2 * log u
  have hd (u : ℝ) (hu : u ∈ Ici 1) : HasDerivAt A ((1 - u⁻¹) ^ 2) u := by
    have hu0 : u ≠ 0 := (zero_lt_one.trans_le (mem_Ici.mp hu)).ne'
    convert ((hasDerivAt_id' u).fun_sub (hasDerivAt_inv hu0)).fun_sub
      ((Real.hasDerivAt_log hu0).const_mul 2) using 1
    field_simp
    ring
  have hm : MonotoneOn A (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact sq_nonneg _
  have h : 0 ≤ A x := by simpa [A] using hm (mem_Ici.mpr le_rfl) hx hx
  exact sub_nonneg.mp h

private lemma leading (h : Large q) :
    ((2 * (q : ℝ) - 1) * L q / 2) * log (c q) ≤ L q + L q / (4 * q * (q - 1)) := by
  have hd := q_sub_pos h.two
  have hq := h.qpos
  have hl := h.pos
  have ht : 0 ≤ (2 * (q : ℝ) - 1) * L q / 2 := by
    exact div_nonneg (mul_nonneg (by linarith) hl.le) (by norm_num)
  have hb : log (c q) ≤ (c q - (c q)⁻¹) / 2 := by
    linarith [twice_log_le (c_bounds h.two).1]
  refine (mul_le_mul_of_nonneg_left hb ht).trans_eq ?_
  rw [c, inv_div]
  field_simp
  ring

/-- The correction in the sufficient degree goes to zero. -/
@[expose] noncomputable def correction (q : ℕ) : ℝ := -(1000 / L q)

lemma correction_limit : Tendsto correction atTop (𝓝 0) := by
  have h : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold correction
  simpa only [neg_zero] using (tendsto_const_nhds (x := (1000 : ℝ)) |>.div_atTop h).neg

/-- Endpoint of the range proved by the entropy bound. -/
@[expose] noncomputable def endpoint (q : ℕ) : ℝ :=
  (2 * (q : ℝ) - 1) * L q - 2 * log 2 + correction q

private lemma endpoint_gap (h : Large q) :
    endpoint q / 2 * log (c q) + (log 2 + 100 / L q) / q ≤ L q := by
  have hd := q_sub_pos h.two
  have hq := h.qpos
  have hl := h.pos
  have hb : 1 / (q : ℝ) ≤ log (c q) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (c_pos h.two)
    rw [c_inv h.two] at h1
    linarith
  have h1 : 0 ≤ log 2 + 500 / L q := add_nonneg log_two_pos.le (by positivity)
  have h2 : L q / (4 * q * (q - 1)) ≤ 400 / L q / q := by
    field_simp
    linarith [h.pow_le (n := 2) (by decide), q_ge_two h.two]
  have h3 := mul_le_mul_of_nonneg_left hb h1
  have h4 := leading h
  unfold endpoint correction
  simp only [div_eq_mul_inv] at h2 h3 h4 ⊢
  linarith only [h2, h3, h4]

lemma endpoint_regime (h : Large q) : ∃ t, Regime q t ∧ rate q t = endpoint q := by
  let t := endpoint q / (2 * ((q : ℝ) - 1))
  have hd : 0 < 2 * ((q : ℝ) - 1) := mul_pos zero_lt_two (q_sub_pos h.two)
  have he : rate q t = endpoint q := mul_div_cancel₀ _ hd.ne'
  have hc : -1 ≤ correction q := by
    have hx : 1000 / L q ≤ 1 := by rw [div_le_iff₀ h.pos]; linarith [h.big]
    exact neg_le_neg hx
  have hc' : correction q ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) h.pos.le)
  refine ⟨t, ⟨h, ?_, ?_, ?_⟩, he⟩
  · unfold t
    rw [le_div_iff₀ hd, endpoint]
    linarith [log_two_le, h.big]
  · unfold t
    rw [div_le_iff₀ hd, endpoint]
    linarith [mul_le_mul_of_nonneg_right (q_ge_two h.two) h.pos.le, log_two_pos, h.pos]
  · have h1 := endpoint_gap h
    rw [← he, rate] at h1
    rw [H]
    linarith only [h1]

end Papers.arxiv_2610_40510.ColorEntropy
