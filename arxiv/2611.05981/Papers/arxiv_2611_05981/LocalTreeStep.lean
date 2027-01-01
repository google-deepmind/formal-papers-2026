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

public import Papers.arxiv_2611_05981.LocalTuple

/-!
# Tree recursion under successive replacement of a single root by its children
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l b d N K : ℕ} {D C : ℝ}

theorem tuple_E {A : Type} [Fintype A] (X Y : Signal) (b : ℕ)
    (μ : CoreLaw.Dist A) (f : A → Test l) :
    tuple X Y b (fun p q ↦ E μ fun a ↦ f a p q) = E μ (fun a ↦ tuple X Y b (f a)) := by
  unfold tuple
  rw [E_comm μ]
  exact E_congr fun _ _ ↦ E_comm _ _ _

theorem tuple_advance (X Y Z : Signal) (b : ℕ) (hd : 0 < d)
    (hD : 0 ≤ D) (K : ℕ) (f : Test (l + 1)) :
    tuple X Y b (leading (advance Z hd hD K) f) =
      avg hD K (fun j ↦ tuple X Y b (leading (step Z hd j) f)) := by
  refine Eq.trans ?_ (tuple_E X Y b (cutoff hD K) (fun i ↦ leading (step Z hd (deg i)) f))
  exact congrArg (tuple X Y b) (funext fun p ↦ funext fun q ↦
    advance_test Z hd hD K (fun u v ↦ f (withHead u p) (withHead v q)))

theorem leading_abs (X : Signal) {f : Test (l + 1)} (h : ∀ p q, |f p q| ≤ C)
    (p q : Law l) : |leading X f p q| ≤ C :=
  (abs_E _ _).trans (E_le fun _ _ ↦ h _ _)

theorem leading_step (Y : Signal) (hd : 0 < d) (N : ℕ) (f : Test (l + 1)) (P Q : Law l) :
    leading (step Y hd N) f P Q =
      E (iid (literals d) N) (fun s ↦ trailing Y l (N * d) (pull l s f) P Q) := by
  let g := fun (x : Fin N → Fin d → Y.Sample) (s : Fin N → Signs d) ↦
    let p := fun j i ↦ Y.prior (x j i)
    let q := fun j i ↦ Y.post (x j i)
    normalizer q s / normalizer p s *
      f (withHead (posterior p s) P) (withHead (posterior q s) Q)
  change E (tilt Y hd N) (fun x ↦
    f (withHead (root Y.prior x) P) (withHead (root Y.post x) Q)) = _
  rw [E_tilt]
  refine (E_star_flat Y.law g).trans ?_
  unfold trailing
  rw [E_comm (iid (literals d) N)]
  exact E_congr fun x _ ↦ E_congr fun s _ ↦
    (pull_followed P Q f (u := Y.prior ∘ x) (v := Y.post ∘ x)
      (fun _ ↦ Y.interior _) (fun _ ↦ Y.unit _) hd s).symm

theorem tuple_step (X Y : Signal) (hb : b ≤ l) (hd : 0 < d) (N : ℕ) (f : Test (l + 1)) :
    tuple X Y b (leading (step Y hd N) f) =
      E (iid (literals d) N) (fun s ↦ tuple X Y b (pull l s f)) := by
  refine Eq.trans ?_ (E_congr fun s _ ↦ (tuple_append X Y hb (pull l s f)).symm)
  rw [← tuple_E]
  exact congrArg (tuple X Y b) (funext fun p ↦ funext fun q ↦ leading_step Y hd N f p q)

theorem tuple_succ (Y : Signal) (b : ℕ) (hd : 0 < d)
    (hD : 0 ≤ D) (K : ℕ) (f : Test (l + 1)) :
    let X := advance Y hd hD K
    tuple X Y (b + 1) f =
      avg hD K (fun j ↦ tuple X Y b (leading (step Y hd j) f)) := by
  intro X
  rw [tuple_cons]
  exact tuple_advance _ _ _ _ _ _ _ _

end

end

end Papers.arxiv_2611_05981.LocalLaw
