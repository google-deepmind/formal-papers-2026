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

public import Papers.arxiv_2611_05981.GraphRegion

/-!
# One and two sampled sites in an ordered star
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A : Type} [Fintype A] {l n d N : ℕ}

theorem iid_at (μ : CoreLaw.Dist A) (i : Fin l) (f : A → ℝ) :
    E (iid μ l) (fun I ↦ f (I i)) = E μ f :=
  E_draw_at (fun _ ↦ μ) i f

theorem iid_two (μ : CoreLaw.Dist A) {i j : Fin l} (hij : i ≠ j) (f : A → A → ℝ) :
    E (iid μ l) (fun I ↦ f (I i) (I j)) = E μ (fun a ↦ E μ (f a)) := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    rw [E_iid_cons, E_pair]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · next j =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact E_congr fun _ _ ↦ iid_at _ j _
    · next i =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [E_comm μ μ f]
      exact E_congr fun a _ ↦ iid_at μ i (fun b ↦ f b a)
    · next i j =>
      have he := ih (show i ≠ j from fun h ↦ hij (congrArg Fin.succ h))
      simp only [Fin.cons_succ, he, E_const]

/-- Sum of site charges over a sampled tuple. -/
@[expose] def singleCost (f : A → ℝ) (I : Fin l → A) := ∑ i, f (I i)

/-- Sum over distinct positions. Colliding labels still count. -/
@[expose] def pairCost (g : A → A → ℝ) (I : Fin l → A) :=
  ∑ i, ∑ j, if i = j then 0 else g (I i) (I j)

theorem singleCost_eq (μ : CoreLaw.Dist A) (f : A → ℝ) (l : ℕ) :
    E (iid μ l) (singleCost f) = l * E μ f := by
  unfold singleCost
  rw [E_sum _ _ (fun j (I : Fin l → A) ↦ f (I j))]
  simp only [iid_at, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem pairCost_le (μ : CoreLaw.Dist A) (g : A → A → ℝ) (hg : ∀ i j, 0 ≤ g i j) (l : ℕ) :
    E (iid μ l) (pairCost g) ≤ l * (l * E μ (fun a ↦ E μ (g a))) := by
  unfold pairCost
  have he (c : ℝ) : (l : ℝ) * c = ∑ _ : Fin l, c := by simp
  rw [E_sum _ _ (fun i (I : Fin l → A) ↦
    ∑ j, if i = j then 0 else g (I i) (I j)), he]
  refine sum_le_sum fun i _ ↦ ?_
  rw [E_sum _ _ (fun j (I : Fin l → A) ↦ if i = j then 0 else g (I i) (I j)), he]
  refine sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · simp only [ite_eq_left hij, E_const]
    exact E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ hg _ _
  simp only [ite_eq_right hij]
  exact (iid_two μ hij g).le

omit [Fintype A] in
theorem pairCost_pos {g : A → A → ℝ} (hg : ∀ i j, 0 ≤ g i j) (I : Fin l → A) :
    0 ≤ pairCost g I :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg le_rfl (hg _ _)

omit [Fintype A] in
theorem pairCost_at {g : A → A → ℝ} (hg : ∀ i j, 0 ≤ g i j) (I : Fin l → A)
    {i j : Fin l} (hij : i ≠ j) : g (I i) (I j) ≤ pairCost g I := by
  unfold pairCost
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦
    ite_nonneg le_rfl (hg _ _)) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ ite_nonneg le_rfl (hg _ _)) (mem_univ j))
  rw [ite_eq_right hij]

theorem partners_le (hn : 0 < n) (h : d ≤ n)
    (f : (Fin N → Ordered n d) → ℝ) (g : (Fin (N * d) → Fin n) → ℝ)
    (hg : ∀ I, 0 ≤ g I) (hf : ∀ x, f x ≤ g (partners x)) :
    E (iid (ordered h) N) f ≤ ratio n d N * E (sites hn (N * d)) g := by
  simpa only [E_const] using ordered_le hn h f (fun I _ ↦ g I) (fun _ _ ↦ hg _) hf

end

end

end Papers.arxiv_2611_05981.GraphLaw
