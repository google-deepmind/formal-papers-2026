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

public import Papers.arxiv_2611_05981.CavityRatio

/-!
# Controlling the contribution from atypically small pinned fibers
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {n d N M : ℕ} {a L v : ℝ} {q : Fin n → ℝ}

/-- Hypotheses on the deleted formula and its reference probabilities. -/
structure Base (hn : 0 < n) (q : Fin n → ℝ) (a L : ℝ)
    (p : CoreLaw.Dist (Assignment n)) : Prop where
  interior : ∀ i, Inside a (q i)
  spread : E (uniformIdx hn) (fun i ↦ G (q i)) ≤ 4
  atom : ∀ y, p.wt y ≤ exp (-(n / (2 * L)))

/-- The total upper bound on the probability of observing a small fiber. -/
@[expose] def rare (n M : ℕ) (L : ℝ) := (2 : ℝ) ^ M * exp (-(n / (4 * L)))

variable {hn : 0 < n} {p : CoreLaw.Dist (Assignment n)}

theorem Base.pin (h : Base hn q a L p) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hL : 0 < L) (hd : 2 ≤ d) (N : ℕ) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6))
    (hV : v ≤ 1 / (64 * L ^ 2)) {u : ℕ} (hu : u ≤ M) (J : Fin u → Fin n) :
    E p (fun x ↦ meanGap hn q d N (Pinning.pin p (project J) x)) ≤
      coeff d v N * E p (fun x ↦ discrepancy hn q (Pinning.pin p (project J) x)) +
        2 / a ^ N * rare n M L := by
  classical
  let bad := fun x ↦ (imageLaw p (project J)).wt (project J x) < exp (-(n / (4 * L)))
  have hh : p.pr bad ≤ rare n M L := by
    refine (rare_fibers p (project J) (exp_pos (-(n / (4 * L)))).le).trans ?_
    rw [rare, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hu) (exp_pos _).le
  have ht : 0 ≤ 2 / a ^ N := div_nonneg (by norm_num) (pow_nonneg ha.1.le _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh ht))
  rw [← E_indicator, ← E_mul, ← E_mul, ← E_add]
  refine E_mono fun x hx ↦ ?_
  by_cases he : bad x
  · rw [ite_eq_left he, mul_one]
    have h₁ := coeff_nonneg d N (show v ≤ 1 / 2 by linarith only [hv.2])
    have h₂ := (discrepancy_mem hn (fun i ↦ (h.interior i).unit ha.1)
      (Pinning.pin p (project J) x)).1
    refine le_add_of_nonneg_of_le (mul_nonneg h₁ h₂) ?_
    exact E_le fun I _ ↦ E_le fun s _ ↦
      (gapRatio_mem (by omega) ha h.interior _ I s).2
  rw [ite_eq_right he, mul_zero, add_zero]
  exact meanGap_le hn hd N (fun i ↦ (h.interior i).interior ha.1) h.spread hv _
    (hV.trans (pin_variance hn hx hL h.atom (le_of_not_gt he)))

theorem Base.mean (h : Base hn q a L p) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hL : 0 < L) (hd : 2 ≤ d) (N : ℕ) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6))
    (hV : v ≤ 1 / (64 * L ^ 2)) (hM : 0 < M) :
    pinned hn hM p (meanGap hn q d N) ≤
      coeff d v N * pinned hn hM p (discrepancy hn q) + 2 / a ^ N * rare n M L := by
  have he {A : Type} [Fintype A] (μ : CoreLaw.Dist A) (f : A → ℝ) (b c : ℝ) :
      b * E μ f + c = E μ (fun x ↦ b * f x + c) := by rw [E_add, E_const, E_mul]
  rw [pinned, pinned, he]
  refine E_mono fun u _ ↦ ?_
  rw [afterPin, afterPin, he]
  exact E_mono fun J _ ↦ h.pin ha hL hd N hv hV u.isLt.le J

end

end

end Papers.arxiv_2611_05981.Ordinary
