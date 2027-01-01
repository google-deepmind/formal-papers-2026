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

public import Papers.arxiv_2611_05981.SoftFieldSplit

/-!
# Product probabilities of finite observations
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

/-- Distribution of a finite observation of a row of the forcing formula. -/
structure Dist (A : Type) [Fintype A] where
  /-- Probability at each outcome. -/
  wt : A → ℝ
  /-- Nonnegativity of the point probabilities. -/
  pos : ∀ a, 0 ≤ wt a
  /-- Normalization. -/
  total : ∑ a, wt a = 1

variable {A B : Type} [Fintype A] {p : Dist A} {P Q : A → Prop}

open scoped Classical in
/-- Probability of a predicate. -/
@[expose] def Dist.pr (p : Dist A) (P : A → Prop) := ∑ a with P a, p.wt a

theorem Dist.nonneg (p : Dist A) (P : A → Prop) : 0 ≤ p.pr P := sum_nonneg fun a _ ↦ p.pos a

theorem Dist.le_one (p : Dist A) (P : A → Prop) : p.pr P ≤ 1 :=
  (sum_le_univ_sum_of_nonneg p.pos).trans_eq p.total

theorem Dist.all (p : Dist A) : p.pr (fun _ ↦ True) = 1 := by simp [pr, p.total]

theorem Dist.zero (h : ∀ a, ¬P a) (p : Dist A) : p.pr P = 0 := by simp [pr, h]

open scoped Classical in
theorem Dist.mono (p : Dist A) (h : ∀ a, P a → Q a) : p.pr P ≤ p.pr Q :=
  sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩) fun a _ _ ↦ p.pos a

theorem Dist.congr (p : Dist A) (h : ∀ a, P a ↔ Q a) : p.pr P = p.pr Q :=
  congrArg p.pr (funext fun a ↦ propext (h a))

theorem Dist.split (p : Dist A) (P Q : A → Prop) :
    p.pr P = p.pr (fun a ↦ P a ∧ Q a) + p.pr (fun a ↦ P a ∧ ¬Q a) := by
  classical
  unfold pr
  simp only [sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ by by_cases h : Q a <;> simp [h]

theorem Dist.union (p : Dist A) (P Q : A → Prop) :
    p.pr (fun a ↦ P a ∨ Q a) ≤ p.pr P + p.pr Q := by
  rw [p.split _ P]
  exact add_le_add (p.mono fun _ h ↦ h.2) (p.mono fun _ h ↦ h.1.resolve_left h.2)

theorem Dist.cover (p : Dist A) (s : Finset B) (f : B → A → Prop)
    (h : ∀ a, P a → ∃ i ∈ s, f i a) : p.pr P ≤ ∑ i ∈ s, p.pr (f i) := by
  classical
  unfold pr
  simp only [sum_filter]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun a _ ↦ ?_
  split
  next ha =>
    obtain ⟨i, hi, he⟩ := h a ha
    refine le_trans ?_ (single_le_sum (f := fun j ↦ if f j a then p.wt a else 0)
      (fun _ _ ↦ ite_nonneg (p.pos a) le_rfl) hi)
    simp [he]
  · exact sum_nonneg fun _ _ ↦ ite_nonneg (p.pos a) le_rfl

theorem Dist.partition [Fintype B] (p : Dist A) (P : A → Prop) (f : A → B) :
    p.pr P = ∑ i, p.pr (fun a ↦ P a ∧ f a = i) := by
  classical
  unfold pr
  simp only [sum_filter, ite_and]
  rw [sum_comm (s := univ (α := B))]
  simp

variable {n : ℕ}

/-- Independent draws at the variables. -/
@[expose] def draw (p : Fin n → Dist A) : Dist (Fin n → A) where
  wt r := ∏ i, (p i).wt (r i)
  pos _ := prod_nonneg fun i _ ↦ (p i).pos _
  total := by rw [← Fintype.prod_sum (fun i ↦ (p i).wt)]; simp [Dist.total]

end

end

end Papers.arxiv_2611_05981.CoreLaw
