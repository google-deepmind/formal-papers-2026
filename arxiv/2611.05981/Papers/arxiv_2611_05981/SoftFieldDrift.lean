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

public import Papers.arxiv_2611_05981.SoftFieldApproach
public import Papers.arxiv_2611_05981.SoftFieldTune
import Mathlib.Tactic.Linarith

/-!
# A quadratic lower bound on successive log-mass increments
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {L : Law} {t β u γ : ℝ}

/-- Dispersion growth gives a mass increment by testing with the
complementary damping function. -/
theorem Regular.mass_increment (h : Regular L) (hb : 0 ≤ β) (ho : Precedes L (update β L))
    (ht : 0 ≤ t) (hu : t ≤ 1 / 6)
    (hd : (10 / 3) * dispersion L.intensity L.jump t ≤ 2 * ∑' i, L.intensity i) :
    let D := (10 / 3) * dispersion L.intensity L.jump t
    (update β L).total * (1 - exp (-D)) - D ≤ (10 / 3) * ((update β L).total - L.total) := by
  have ha := ho _ (damp_test ht hu)
  rw [h.pair_damp hb ht hu] at ha
  have hc := mul_le_mul_of_nonneg_left (poisson_damp_le h.p_nonneg h.p_finite L.jump ht hu hd)
    (mul_nonneg hb (exp_pos L.h).le)
  have he := h.spread_le t
  have hm : L.pair (spread t) = L.total - L.pair (damp t) := by
    simp only [Law.pair, Law.total, spread, mul_sub, mul_one,
      h.finite.tsum_sub ((damp_test ht hu).weighted_sum h.nonneg h.finite L.value)]
  rw [hm] at he
  dsimp only
  rw [update_mass h, ← neg_mul]
  linarith only [ha, hc, he]

/-- Fixed positive cutoff for the near-critical log-mass increments. -/
@[expose] def driftCap := min (1 / 10) (exp (-1) * spreadFloor)

theorem driftCap_pos : 0 < driftCap :=
  lt_min (by norm_num) (mul_pos (exp_pos _) spreadFloor_pos)

theorem driftCap_le : driftCap ≤ 1 / 10 := min_le_left _ _

private theorem scalar_increment (hu : 0 ≤ u) :
    (10 / 3) * (3 * u ^ 2 * (1 - u) / 20) ≤ 1 - exp (-u) - u * exp (-u) := by
  have ha := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hu) (exp_pos (-u)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at ha
  have hh : 1 - u ≤ exp (-u) := by linarith only [add_one_le_exp (-u)]
  linarith only [ha, mul_le_mul_of_nonneg_left hh (sq_nonneg u)]

theorem Regular.drift (h : Regular L) (hb : 0 ≤ β) (ho : Precedes L (update β L))
    (hl : exp (-1) ≤ L.total) (hu : 0 ≤ u) (hc : u ≤ driftCap)
    (hm : exp u ≤ (update β L).total) :
    (update β L).total * (3 * u ^ 2 * (1 - u) / 20) ≤ (update β L).total - L.total := by
  have hu' : u ≤ L.total * spreadFloor :=
    (hc.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right hl spreadFloor_pos.le)
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := h.choose_scale (x := u / (10 / 3)) (by positivity)
    (by linarith only [hu, hu'])
  have he' : (10 / 3) * dispersion L.intensity L.jump t = u := by rw [he]; ring
  have hle : u ≤ L.total :=
    hu'.trans (mul_le_of_le_one_right ((exp_pos _).le.trans hl) (spread_lt _ _).le)
  have hd : (10 / 3) * dispersion L.intensity L.jump t ≤ 2 * ∑' i, L.intensity i := by
    linarith only [he', hu, hle, h.rate_ge]
  have ha := h.mass_increment hb ho ht ht' hd
  dsimp only at ha
  rw [he'] at ha
  have h1 := mul_le_mul_of_nonneg_right hm (exp_pos (-u)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h1
  have h₂ := mul_le_mul_of_nonneg_left (scalar_increment hu) ((exp_pos _).le.trans hm)
  linarith only [h₂, ha, mul_le_mul_of_nonneg_left h1 hu]

/-- In this version of the drift argument the threshold is on the
logarithm of the next mass. The increment is indexed by its right endpoint. -/
theorem log_mass_drift_cubic (hγ : γ ≤ 1) (r : ℕ) (hu : 0 ≤ u) (hc : u ≤ driftCap)
    (hm : u ≤ H γ (r + 1) - γ) :
    3 * u ^ 2 * (1 - u) / 20 ≤ H γ (r + 1) - H γ r := by
  have hl : exp (-1) ≤ M γ (r + 1) := by
    rw [M_step, exp_le_exp]
    linarith only [H_nonneg γ r, hγ]
  have hm' : exp u ≤ M γ (r + 2) := by rw [M_step, exp_le_exp]; exact hm
  have hstep : M γ (r + 2) * (3 * u ^ 2 * (1 - u) / 20) ≤ M γ (r + 2) - M γ (r + 1) := by
    have ho := fields_depth γ (Nat.le_succ (r + 1))
    have hs : fields γ (r + 2) = update (exp (-γ)) (fields γ (r + 1)) := by rw [fields]
    rw [hs] at ho
    change (fields γ (r + 2)).total * _ ≤ (fields γ (r + 2)).total - _
    rw [hs]
    exact (fields_regular γ (r + 1)).drift (exp_pos _).le ho hl hu hc hm'
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (H γ r - H γ (r + 1)))
    (M_pos γ (r + 1)).le
  have hid : M γ (r + 2) * exp (H γ r - H γ (r + 1)) = M γ (r + 1) := by
    rw [M_step, M_step, ← exp_add]
    congr 1
    ring
  apply le_of_mul_le_mul_left _ (M_pos γ (r + 1))
  linarith only [he, hid, hstep]

theorem log_mass_drift_sharp (hγ : γ ≤ 1) (r : ℕ) (hu : 0 ≤ u) (hc : u ≤ driftCap)
    (hm : u ≤ H γ (r + 1) - γ) :
    u ^ 2 * (1 - u) / 8 ≤ H γ (r + 1) - H γ r := by
  have hp : 0 ≤ 1 - u := by linarith only [hc, driftCap_le]
  linarith only [log_mass_drift_cubic hγ r hu hc hm, mul_nonneg (sq_nonneg u) hp]

theorem log_mass_drift (hγ : γ ≤ 1) (r : ℕ) (hu : 0 ≤ u) (hc : u ≤ driftCap)
    (hm : u ≤ H γ (r + 1) - γ) :
    u ^ 2 / 9 ≤ H γ (r + 1) - H γ r := by
  have he := mul_le_mul_of_nonneg_left (hc.trans driftCap_le) (sq_nonneg u)
  linarith only [he, sq_nonneg u, log_mass_drift_cubic hγ r hu hc hm]

end

end

end Papers.arxiv_2611_05981.SoftField
