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

public import Papers.arxiv_2611_05981.OrdinarySignal

/-!
# The ordinary update preserves the prior and contracts conditional information
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A : Type} {d N : ℕ} {p q : A → ℝ} {v : ℝ}

theorem root_weight (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Row A d) :
    F p x * root p x = weight true (array p x) (labels x) :=
  weight_eq (labels x) (fun _ _ ↦ hp _) true

theorem root_mem (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Row A d) :
    root p x ∈ Set.Icc (0 : ℝ) 1 := posterior_bounds _ (fun _ _ ↦ hp _)

theorem root_open (h₁ : 0 < d) (hp : ∀ a, p a ∈ Set.Ioo (0 : ℝ) 1) (x : Fin N → Row A d) :
    root p x ∈ Set.Ioo (0 : ℝ) 1 := posterior_mem h₁ _ _ (fun _ _ ↦ hp _)

theorem tilt_same (X : Signal) (h₁ : 0 < d) (N : ℕ) :
    Same (tilt X h₁ N) (root X.prior) (root X.post) (root X.prior) := by
  intro φ
  rw [prior_tilt X h₁ N (fun r ↦ φ r * r), E_tilt]
  let f := fun x : Fin N → Row ℝ d ↦ φ (root id x) / F id x
  apply Eq.trans _ (Eq.trans (X.same.weight d N true f) _)
  · refine E_congr fun x _ ↦ ?_
    dsimp only
    rw [← root_weight X.unit x]
    change _ = φ (root X.prior x) / F X.prior x * _
    ring
  refine E_congr fun x _ ↦ ?_
  dsimp only
  rw [← root_weight X.closed x]
  change φ (root X.prior x) / F X.prior x * _ = _
  rw [← mul_assoc, div_mul_cancel₀ _ (F_pos h₁ X.interior x).ne']

/-- The ordinary pair update of Definition 6.3 at fixed degree. -/
@[expose] def step (X : Signal) (h₁ : 0 < d) (N : ℕ) : Signal where
  Sample := Fin N → Row X.Sample d
  law := tilt X h₁ N
  prior := root X.prior
  post := root X.post
  interior := root_open h₁ X.interior
  unit := root_mem X.unit
  same := tilt_same X h₁ N

/-- Mean squared Hellinger distance between the two observations. -/
@[expose] def Signal.info (X : Signal) := E X.law fun x ↦ hd (X.post x) (X.prior x)

/-- Expected posterior bit variance. -/
@[expose] def Signal.variance (X : Signal) := E X.law fun x ↦ X.post x * (1 - X.post x)

/-- Mean of the inverse bias envelope. -/
@[expose] def Signal.envelope (X : Signal) := E X.law fun x ↦ G (X.prior x)

theorem weighted_gap (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Row A d) :
    F p x * hd (root p x) (root q x) ≤ 2 * weightGap (array p x) (array q x) (labels x) := by
  refine (normalize_bit (F_nonneg hp x) (F_nonneg hq x) (root_mem hp x) (root_mem hq x)).trans_eq ?_
  unfold F root weightGap
  simp only [weight_eq (labels x) (show ∀ j i, array p x j i ∈ Set.Icc (0 : ℝ) 1
    from fun _ _ ↦ hp _), weight_eq (labels x)
      (show ∀ j i, array q x j i ∈ Set.Icc (0 : ℝ) 1 from fun _ _ ↦ hq _)]

theorem step_info (X : Signal) (h₂ : 2 ≤ d) (N : ℕ) (hG : X.envelope ≤ 4)
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6)) (hV : v ≤ X.variance) :
    (step X (by omega : 0 < d) N).info ≤ 2 * coeff d v N * X.info := by
  rw [Signal.info, step, E_tilt, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (fixed_degree h₂ N X.unit X.interior hG hv hV) (by norm_num))
  rw [← E_mul]
  refine E_mono fun x _ ↦ ?_
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (weighted_gap X.unit X.closed x)
    (F_nonneg X.closed x)

end

end

end Papers.arxiv_2611_05981.Ordinary
