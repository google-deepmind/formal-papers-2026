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

public import Papers.arxiv_2611_05981.CoreProduct

/-!
# Independent tests inside a specified set
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

variable {A : Type} [Fintype A] {n : ℕ} {U V : Finset (Fin n)} {p : Fin n → Dist A}

/-- Insert fresh rows precisely on the selected set. -/
@[expose] def splice (U : Finset (Fin n)) (r t : Fin n → A) : Fin n → A :=
  fun i ↦ if i ∈ U then t i else r i

/-- A pair of independent samples with the specified coordinates interchanged. -/
@[expose] def swapRows (U : Finset (Fin n)) : Equiv.Perm ((Fin n → A) × (Fin n → A)) :=
  let f := fun z : (Fin n → A) × (Fin n → A) ↦ (splice U z.1 z.2, splice U z.2 z.1)
  have h : Function.Involutive f := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ U <;> simp [f, splice, hi]
  ⟨f, f, h, h⟩

theorem splice_wt (p : Fin n → Dist A) (U : Finset (Fin n)) (r t : Fin n → A) :
    (draw p).wt (splice U r t) * (draw p).wt (splice U t r) =
      (draw p).wt r * (draw p).wt t := by
  simp only [draw, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ U <;> simp [splice, hi, mul_comm]

/-- Changing rows in U does not change the event. -/
@[expose] def Outside (U : Finset (Fin n)) (Q : (Fin n → A) → Prop) :=
  ∀ r t, (∀ i ∉ U, r i = t i) → (Q r ↔ Q t)

theorem independent (p : Fin n → Dist A) {P Q : (Fin n → A) → Prop} (h : Outside U Q)
    (g : ∀ r t, (∀ i ∈ U, r i = t i) → (P r ↔ P t)) :
    (draw p).pr (fun r ↦ Q r ∧ P r) = (draw p).pr Q * (draw p).pr P := by
  classical
  let z := draw p
  let f := fun a : (Fin n → A) × (Fin n → A) ↦
    if Q a.1 ∧ P a.1 then z.wt a.1 * z.wt a.2 else 0
  have he := (Equiv.sum_comp (swapRows U) f).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  have hq (r t) := h (splice U r t) r fun i hi ↦ ite_eq_right hi
  have hp (r t) := g (splice U r t) t fun i hi ↦ ite_eq_left hi
  have hs (r t : Fin n → A) : swapRows U (r, t) = (splice U r t, splice U t r) := rfl
  simp only [f, hs, z, splice_wt, hq, hp, ite_and] at he
  simp only [Dist.pr, sum_filter, ite_and]
  rw [sum_mul]
  simp only [ite_mul, zero_mul]
  simp [← mul_sum, Dist.total] at he
  simpa only [mul_sum, mul_ite, mul_zero] using he

theorem expect_prod (p : Fin n → Dist A) (U : Finset (Fin n)) (f : Fin n → A → ℝ) :
    ∑ r, (draw p).wt r * ∏ i ∈ U, f i (r i) =
      ∏ i ∈ U, ∑ a, (p i).wt a * f i a := by
  let g := fun i a ↦ (p i).wt a * if i ∈ U then f i a else 1
  have he (r : Fin n → A) : (draw p).wt r * ∏ i ∈ U, f i (r i) = ∏ i, g i (r i) := by
    simp only [g, prod_mul_distrib, ← prod_filter, draw]
    simp
  rw [sum_congr rfl (fun r _ ↦ he r), ← Fintype.prod_sum g]
  refine (prod_subset (s₁ := U) (subset_univ _) ?_).symm.trans (prod_congr rfl ?_)
  · intro i _ hi
    simp [g, hi, Dist.total]
  · intro i hi
    simp [g, hi]

theorem tests (p : Fin n → Dist A) (U : Finset (Fin n)) (f : Fin n → A → Prop) :
    (draw p).pr (fun r ↦ ∀ i ∈ U, f i (r i)) = ∏ i ∈ U, (p i).pr (f i) := by
  classical
  simpa only [Dist.pr, prod_boole, sum_filter, mul_ite, mul_one, mul_zero] using
    expect_prod p U (fun i a ↦ if f i a then 1 else 0)

theorem factor (p : Fin n → Dist A) {Q : (Fin n → A) → Prop} (h : Outside U Q)
    (f : Fin n → A → Prop) (hv : V ⊆ U) :
    (draw p).pr (fun r ↦ Q r ∧ ∀ i ∈ V, f i (r i)) =
      (draw p).pr Q * ∏ i ∈ V, (p i).pr (f i) := by
  rw [← tests]
  exact independent p h fun r t he ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦
    by rw [he i (hv hi)]

end

end

end Papers.arxiv_2611_05981.CoreLaw
