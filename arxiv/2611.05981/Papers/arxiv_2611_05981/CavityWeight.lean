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

public import Papers.arxiv_2611_05981.CavityRows
public import Papers.arxiv_2611_05981.PinDisintegration
public import Papers.arxiv_2611_05981.HellingerTransfer

/-!
# The finite reference inequality of Lemma 6.9
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A Y : Type} [Fintype A] [Fintype Y] {n d N : ℕ}
  {q : Fin N → Fin d → ℝ} {z : ℝ}

/-- Child probabilities grouped by incident clause. -/
@[expose] def children (p : CoreLaw.Dist (Assignment n)) (I : Fin (N * d) → Fin n) :=
  rows N d ℝ (marg p ∘ I)

/-- Distance from conditional independence on the child tuple. -/
@[expose] def defect (I : Fin (N * d) → Fin n) (p : CoreLaw.Dist (Assignment n)) :=
  tv (jointLaw p (bit ∘ I)) (independent p (bit ∘ I))

/-- Unnormalized cost of replacing child marginals by a reference array. -/
@[expose] def weightGap (p q : Fin N → Fin d → ℝ) (s : Fin N → Signs d) :=
  ∑ b, gap (weight b p s) (weight b q s)

theorem children_mem (p : CoreLaw.Dist (Assignment n)) (I : Fin (N * d) → Fin n)
    (j : Fin N) (i : Fin d) : children p I j i ∈ Set.Icc (0 : ℝ) 1 := marg_mem _ _

theorem weightGap_nonneg (p q : Fin N → Fin d → ℝ) (s : Fin N → Signs d) :
    0 ≤ weightGap p q s := sum_nonneg fun _ _ ↦ gap_nonneg _ _

theorem accept_difference (p : CoreLaw.Dist (Assignment n)) (I : Fin (N * d) → Fin n)
    (s : Fin N → Signs d) (b : Bool) :
    |p.pr (fun x ↦ accepts s b (project I x)) - weight b (children p I) s| ≤ defect I p := by
  have ht := pr_sub (jointLaw p (bit ∘ I)) (independent p (bit ∘ I)) (accepts s b)
  rw [jointLaw, image_pr, independent, pr_accepts] at ht
  exact ht

/-- Cavity count identity at each pin value and root value. Here `z` is the ratio of the
two solution counts and `J` and `K` observe the same pins in the two coordinate systems. -/
@[expose] def Cavity (u : CoreLaw.Dist A) (v : CoreLaw.Dist (Assignment n))
    (z : ℝ) (X : A → Bool) (J : A → Y) (K : Assignment n → Y)
    (I : Fin (N * d) → Fin n) (s : Fin N → Signs d) : Prop :=
  ∀ a b, z * u.pr (fun x ↦ J x = a ∧ X x = b) =
    v.pr (fun x ↦ K x = a ∧ accepts s b (project I x))

theorem finite_transfer {u : CoreLaw.Dist A} {v : CoreLaw.Dist (Assignment n)}
    {X : A → Bool} {J : A → Y} {K : Assignment n → Y}
    {I : Fin (N * d) → Fin n} {s : Fin N → Signs d}
    (hc : Cavity u v z X J K I s) (hz : 0 ≤ z) (hq : ∀ j i, q j i ∈ Set.Icc (0 : ℝ) 1) :
    normalizer q s * E u (fun x ↦ hd (prob (pin u J x) X) (posterior q s)) ≤
      8 * E v (fun x ↦ 2 * defect I (pin v K x) +
        weightGap (children (pin v K x) I) q s) := by
  let r := fun a b ↦ (pinAt v K a).pr (fun x ↦ accepts s b (project I x))
  let w := fun a b ↦ weight b (children (pinAt v K a) I) s
  have h := transfer (imageLaw u J) (imageLaw v K) (fun a ↦ prob_mem (pinAt u J a) X)
    (fun _ ↦ posterior_bounds s hq) hz
    (show 0 ≤ normalizer q s from add_nonneg (weight_mem _ _ _ hq).1 (weight_mem _ _ _ hq).1)
    r w (fun _ b ↦ weight b q s)
    (fun a b ↦ (weight_mem b _ _ (children_mem _ _)).1)
    (fun a b ↦ by rw [pin_joint, hc a b, ← pin_product])
    (fun _ b ↦ weight_eq s hq b)
  rw [E_image, E_image] at h
  refine h.trans (mul_le_mul_of_nonneg_left (E_mono fun x _ ↦ ?_) (by norm_num))
  rw [sum_add_distrib]
  refine add_le_add_left ?_ _
  apply le_trans (sum_le_sum fun b _ ↦ accept_difference (pin v K x) I s b)
  simp

end

end

end Papers.arxiv_2611_05981.Ordinary
