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

public import Papers.arxiv_2611_05981.CavityRare

/-!
# Removing a prescribed vertex from a random tuple of pins
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A B : Type} [Fintype A] [Fintype B] {n l : ℕ} {b c : ℝ}

omit [Fintype A] [Fintype B] in
theorem map_cons (g : B → A) (z : B) (x : Fin l → B) :
    g ∘ Fin.cons z x = Fin.cons (g z) (g ∘ x) := by
  funext j
  cases j using Fin.cases <;> simp

theorem iid_replace (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B) (g : B → A)
    (h : ∀ f : A → ℝ, (∀ a, f a ∈ Set.Icc (0 : ℝ) b) → E μ f ≤ E ν (f ∘ g) + c)
    (f : (Fin l → A) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) b) :
    E (iid μ l) f ≤ E (iid ν l) (fun y ↦ f (g ∘ y)) + l * c := by
  induction l with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact le_of_eq ((E_congr (g := fun _ ↦ f Fin.elim0)
      (fun _ _ ↦ congrArg f (Subsingleton.elim _ _))).trans ((E_const _ _).trans
        ((E_const _ _).symm.trans (E_congr fun _ _ ↦ congrArg f (Subsingleton.elim _ _)))))
  | succ l ih =>
    rw [E_iid_cons, E_iid_cons, E_pair, E_pair, Nat.cast_succ]
    have hi := h (fun a ↦ E (iid μ l) fun x ↦ f (Fin.cons a x))
      (fun _ ↦ ⟨E_nonneg fun _ _ ↦ (hf _).1, E_le fun _ _ ↦ (hf _).2⟩)
    refine hi.trans ?_
    simp only [map_cons]
    rw [show ((l : ℝ) + 1) * c = l * c + c by ring, ← add_assoc]
    apply add_le_add_left
    rw [← E_const ν ((l : ℝ) * c), ← E_add]
    exact E_mono fun _ _ ↦ ih _ (fun _ ↦ hf _)

theorem E_skip (hn : 0 < n) (v : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    E (uniformIdx (Nat.succ_pos n)) f =
      (f v + n * E (uniformIdx hn) (f ∘ v.succAbove)) / (n + 1) := by
  simp only [E, uniformIdx, ← mul_sum, Nat.cast_succ, Function.comp_apply]
  rw [Fin.sum_univ_succAbove f v, ← mul_assoc, mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0),
    one_mul, div_eq_inv_mul]

theorem sites_skip (hn : 0 < n) (v : Fin (n + 1))
    (f : (Fin l → Fin (n + 1)) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) b) :
    E (sites (Nat.succ_pos n) l) f ≤
      E (sites hn l) (fun I ↦ f (v.succAbove ∘ I)) + l * (b / (n + 1)) := by
  apply iid_replace _ _ _ _ f hf
  intro F hF
  rw [E_skip hn v, add_div]
  exact add_le_add (div_le_div_of_nonneg_right (hF v).2 (by positivity)) (by
    rw [div_le_iff₀ (by positivity)]
    linarith only [E_nonneg (p := uniformIdx hn) (f := F ∘ v.succAbove)
      (fun _ _ ↦ (hF _).1)]) |>.trans_eq (add_comm _ _)

end

end

end Papers.arxiv_2611_05981.Ordinary
