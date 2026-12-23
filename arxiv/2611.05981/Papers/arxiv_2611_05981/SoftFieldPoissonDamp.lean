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

public import Papers.arxiv_2611_05981.SoftFieldSigned
public import Papers.arxiv_2611_05981.SoftFieldComparison
import Mathlib.Tactic.Linarith

/-!
# A Poisson dispersion bound for the updated field
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {A : Type} {p y : A → ℝ} {t β : ℝ} {L : Law}

private theorem exp_power (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / n.factorial) (exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

/-- Average both independent signed clouds, including the case of zero rate. -/
theorem poisson_damp_le (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1 / 6) (hd : (10 / 3) * dispersion p y t ≤ 2 * ∑' i, p i) :
    (10 / 3) * applyShifts (weight p) (shift y)
      (applyShifts (weight p) (shift (-y)) (damp t)) 0 ≤
      (7 / 3) + exp (-(10 / 3) * dispersion p y t) := by
  let R := 2 * ∑' i, p i
  let D := R - (10 / 3) * dispersion p y t
  have h₁ := (joint_series hp hs hp hs (damp_test ht hu).probe y (-y) 0).mul_left (10 / 3)
  have h₂ := ((exp_power R).mul_left (7 / 3)).add (exp_power D)
  have h (n : ℕ) : (10 / 3) * joint p y p (-y) (damp t) n 0 ≤
      (7 / 3) * (R ^ n / n.factorial) + D ^ n / n.factorial := by
    have he := joint_damp_le hp hs y ht hu hd n 0
    have hz : damp t 0 = 1 := by simp [damp]
    rw [hz] at he
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < n.factorial)
    rw [add_mul, mul_assoc (7 / 3 : ℝ), div_mul_cancel₀ _ (by positivity),
      div_mul_cancel₀ _ (by positivity)]
    unfold D R
    linarith only [he]
  have he := h₁.summable.tsum_le_tsum h h₂.summable
  rw [h₁.tsum_eq, h₂.tsum_eq, ← mul_assoc (exp _) (exp _), ← exp_add,
    ← two_mul, show exp D = exp R * exp (-(10 / 3) * dispersion p y t) by
      rw [← exp_add]; unfold D; ring_nf] at he
  apply le_of_mul_le_mul_left _ (exp_pos R)
  unfold R at *
  linarith only [he]

theorem Regular.pair_damp (hl : Regular L) (hb : 0 ≤ β) (ht : 0 ≤ t) (hu : t ≤ 1 / 6) :
    (update β L).pair (damp t) = β * exp L.h *
      applyShifts (weight L.intensity) (shift L.jump)
        (applyShifts (weight L.intensity) (shift (-L.jump)) (damp t)) 0 := by
  refine (hl.pair_update hb (damp_test ht hu)).trans ?_
  have hn (i : Cloud L.Sample) : shift (-L.jump) i = -shift L.jump i := by
    simp only [shift, Pi.neg_apply, Finset.sum_neg_distrib]
  have h (x : ℝ) :
      L.lift (fun z ↦ damp t (-z)) (-x) =
        exp (L.h / 2) * applyShifts (weight L.intensity) (shift (-L.jump)) (damp t) x := by
    simp only [Law.lift, applyShifts, hn, neg_add, neg_neg]
  simp only [h]
  rw [Law.lift, shifts_scale]
  rw [show exp L.h = exp (L.h / 2) * exp (L.h / 2) by rw [← exp_add, add_halves]]
  ring

end

end

end Papers.arxiv_2611_05981.SoftField
