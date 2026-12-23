module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SquarePrecision
public import Papers.arxiv_2611_05981.SoftFieldThreshold

/-!
# Prediction from the revealed boundary at all depths
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary

variable {d K : ℕ} {L : ℝ}

/-- The square-root test whose integral recovers half the soft mass. -/
@[expose] def affinity : Form :=
  ⟨1, 0, 0, 1, zero_le_one, le_rfl, le_rfl, zero_le_one⟩

theorem affinity_exact (U : Law) : 2 * affinity.eval U = U.total := by
  rw [Form.eval_field, Law.pair]
  simp [Form.field, affinity, Form.value, Form.geom, Form.line, ← exp_add, Law.total]

theorem affinity_bound {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    min p (1 - p) ≤ affinity.test p := by
  simp only [Form.test, affinity, Form.value, Form.geom, Form.line, one_mul, zero_mul, add_zero,
    zero_add, mul_zero, sqrt_zero, sub_zero]
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_right _ _) (min_le_left _ _)
    (le_min hp.1 (sub_nonneg.mpr hp.2)) (sub_nonneg.mpr hp.2)

theorem Precision.boundary_upper (h : Precision d L K)
    (hb : d * L * (exp (-L) + 4 * eta d) ≤ exp (-gammaStar)) (t r : ℕ) :
    let X := Ordinary.boundary h.width h.window.rate K t r
    Upper X.law X.post (d * L) (fields gammaStar r) := by
  induction r with
  | zero =>
    intro X R
    change d * L * (reveal (free h.width h.window.rate K t)).test (fun _ b ↦ R.test b) ≤
      R.eval frozen
    simp [reveal_test, R.at_zero, R.at_one, E_const, R.eval_frozen]
  | succ r ih =>
    exact h.upper _ ((h.window.boundary_envelope h.width K t r).trans (by norm_num))
      (fields_regular _ _) ih hb

/-- Lemma 6.7 on the finite trees, uniformly over the free depth below the boundary. -/
theorem Precision.prediction (h : Precision d L K)
    (hb : d * L * (exp (-L) + 4 * eta d) ≤ exp (-gammaStar)) (t r : ℕ) :
    (2 * (d * L)) * (Ordinary.boundary h.width h.window.rate K t r).test
      (fun _ b ↦ min b (1 - b)) ≤ 1 := by
  let X := Ordinary.boundary h.width h.window.rate K t r
  have hx : X.test (fun _ b ↦ min b (1 - b)) ≤ E X.law (fun a ↦ affinity.test (X.post a)) :=
    E_mono fun a _ ↦ affinity_bound (X.unit a)
  have hl := h.span.1
  rw [mul_assoc]
  calc
    _ ≤ 2 * affinity.eval (fields gammaStar r) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ d * L by positivity)).trans
        (h.boundary_upper hb t r affinity)
    _ ≤ _ := by rw [affinity_exact]; exact M_le_one le_rfl r

theorem prior_floor (X : Signal) (hX : X.envelope ≤ 4) :
    1 / 4 ≤ X.test (fun a _ ↦ min a (1 - a)) := by
  have hi (a : X.Sample) : 8 - 16 * min (X.prior a) (1 - X.prior a) ≤ G (X.prior a) := by
    let p := min (X.prior a) (1 - X.prior a)
    have hp : 0 < p := lt_min (X.interior a).1 (sub_pos.mpr (X.interior a).2)
    change 8 - 16 * p ≤ p⁻¹
    rw [← one_div, le_div_iff₀ hp]
    linarith only [sq_nonneg (4 * p - 1)]
  have hh := (E_mono (p := X.law) (fun a _ ↦ hi a)).trans hX
  rw [E_sub, E_const, E_mul] at hh
  unfold Signal.test
  linarith only [hh]

theorem prediction_gap (X : Signal) (hX : X.envelope ≤ 4) :
    1 / 4 - X.test (fun _ b ↦ min b (1 - b)) ≤ X.test (fun a b ↦ |b - a|) := by
  have hh := prior_floor X hX
  apply le_trans (sub_le_sub_right hh _)
  unfold Signal.test
  rw [← E_sub]
  refine E_mono fun x _ ↦ ?_
  have hp := abs_le.mp (le_refl |X.post x - X.prior x|)
  rw [sub_le_iff_le_add, add_min]
  exact le_min (by linarith [min_le_left (X.prior x) (1 - X.prior x)])
    (by linarith [min_le_right (X.prior x) (1 - X.prior x)])

end

end

end Papers.arxiv_2611_05981.Square
