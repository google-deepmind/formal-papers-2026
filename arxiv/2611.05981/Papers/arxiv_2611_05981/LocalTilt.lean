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

public import Papers.arxiv_2611_05981.LocalTreeStep
public import Papers.arxiv_2611_05981.LocalOmitted

/-!
# Only the prior determines the mean cost of damping the update
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l b d N : ℕ} {δ a C : ℝ}

/-- Omitted mass under the posterior tilt, before taking expectations. -/
@[expose] def weightedLoss (δ : ℝ) (l : ℕ) (s : Fin N → Signs d) :
    Test (l + N * d) := fun p q ↦ total l s q / total l s p * loss δ l s p q

theorem pull_diff {f : Test (l + 1)} (hf : ∀ p q, |f p q| ≤ C)
    (hδ : 0 < δ) (s : Fin N → Signs d) (p q : Law (l + N * d)) :
    |pull l s f p q - cut δ l s f p q| ≤ C * weightedLoss δ l s p q := by
  have he := sub_nonneg.mpr (retain_mem hδ (total l s p)).2
  have ht := div_nonneg (total_mem l s q).1 (total_mem l s p).1
  rw [cut, ← one_sub_mul, pull, abs_mul, abs_mul, abs_of_nonneg he,
    abs_of_nonneg ht, weightedLoss, loss]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hf _ _) ht) he).trans_eq (by ring)

theorem trailing_weighted (hd : 0 < d) (Y : Signal) (P Q : Law l) (N : ℕ) (δ : ℝ) :
    E (iid (literals d) N) (fun s ↦ trailing Y l (N * d) (weightedLoss δ l s) P Q) =
      E (iid (literals d) N) (fun s ↦ trailing Y l (N * d) (loss δ l s) P Q) := by
  let g := fun (x : Fin N → Fin d → Y.Sample) (s : Fin N → Signs d) ↦
    1 - retain δ (normalizer (fun j i ↦ Y.prior (x j i)) s)
  let w := fun (x : Fin N → Fin d → Y.Sample) (s : Fin N → Signs d) ↦
    normalizer (fun j i ↦ Y.post (x j i)) s / normalizer (fun j i ↦ Y.prior (x j i)) s *
      g x s
  have he : E (iid (row Y.law d) N) (fun x ↦ w (values x) (labels x)) =
      E (iid (row Y.law d) N) (fun x ↦ g (values x) (labels x)) :=
    Y.same.reweight Y.interior hd N fun x ↦ 1 - retain δ (normalizer (values x) (labels x))
  rw [E_star_flat Y.law w, E_star_flat Y.law g] at he
  unfold trailing
  rw [E_comm (iid (literals d) N), E_comm (iid (literals d) N)]
  apply Eq.trans _ (Eq.trans he _)
  · refine E_congr fun x _ ↦ E_congr fun s _ ↦ ?_
    rw [weightedLoss, loss, total_followed P (u := Y.prior ∘ x) (fun _ ↦ Y.closed _),
      total_followed Q (u := Y.post ∘ x) (fun _ ↦ Y.unit _)]
    rfl
  refine E_congr fun x _ ↦ E_congr fun s _ ↦ ?_
  rw [loss, total_followed P (u := Y.prior ∘ x) (fun _ ↦ Y.closed _)]
  rfl

theorem tuple_weighted (hd : 0 < d) (X Y : Signal) (hb : b ≤ l) (N : ℕ) (δ : ℝ) :
    E (iid (literals d) N) (fun s ↦ tuple X Y b (weightedLoss δ l s)) =
      E (iid (literals d) N) (fun s ↦ tuple X Y b (loss δ l s)) := by
  simp only [tuple_append X Y hb (a := N * d)]
  rw [← tuple_E, ← tuple_E]
  exact congrArg (tuple X Y b)
    (funext fun p ↦ funext fun q ↦ trailing_weighted hd Y p q N δ)

theorem tuple_cut (hd : 0 < d) (X Y : Signal) (hY : Y.envelope ≤ 4) (hb : b ≤ l)
    (N : ℕ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) {f : Test (l + 1)}
    (hf : ∀ p q, |f p q| ≤ C) (hC : 0 ≤ C) :
    |tuple X Y b (leading (step Y hd N) f) -
      E (iid (literals d) N) (fun s ↦ tuple X Y b (cut (threshold a N) l s f))| ≤
        C * (a * (↑(N * d) * 4)) := by
  rw [tuple_step X Y hb, ← E_sub]
  have hh := E_le (p := iid (literals d) N) fun s _ ↦ tuple_loss X Y hY hb hd ha s
  rw [← tuple_weighted hd X Y hb] at hh
  refine (abs_E _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh hC))
  rw [← E_mul]
  refine E_mono fun s _ ↦ ?_
  unfold tuple
  rw [← E_sub, ← E_mul]
  refine (abs_E _ _).trans (E_mono fun _ _ ↦ ?_)
  rw [← E_sub, ← E_mul]
  exact (abs_E _ _).trans (E_mono fun _ _ ↦ pull_diff hf (threshold_pos ha.1 _) s _ _)

end

end

end Papers.arxiv_2611_05981.LocalLaw
