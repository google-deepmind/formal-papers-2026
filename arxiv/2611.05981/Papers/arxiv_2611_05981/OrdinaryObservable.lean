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

public import Papers.arxiv_2611_05981.OrdinaryProduct

/-!
# Equal expectations against all tests of the observed data
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A B C T : Type} [Fintype A] [Fintype C] {μ : CoreLaw.Dist A}
  {J : A → B} {f g : A → ℝ} {l : ℕ}

/-- Equal conditional means given an observation, expressed using finite test functions. -/
@[expose] def Same (μ : CoreLaw.Dist A) (J : A → B) (f g : A → ℝ) : Prop :=
  ∀ h : B → ℝ, E μ (fun x ↦ h (J x) * f x) = E μ (fun x ↦ h (J x) * g x)

theorem Same.refl (μ : CoreLaw.Dist A) (J : A → B) (f : A → ℝ) : Same μ J f f :=
  fun _ ↦ rfl

theorem Same.mean (h : Same μ J f g) : E μ f = E μ g := by
  simpa using h (fun _ ↦ 1)

theorem Same.add {r s : A → ℝ} (h : Same μ J f g) (hr : Same μ J r s) :
    Same μ J (fun a ↦ f a + r a) (fun a ↦ g a + s a) := by
  intro φ
  simp only [mul_add, E_add, h φ, hr φ]

theorem Same.compl (h : Same μ J f g) :
    Same μ J (fun a ↦ 1 - f a) (fun a ↦ 1 - g a) := by
  intro φ
  simp only [mul_sub, E_sub, h φ]

theorem Same.sign (h : Same μ J f g) (b : Bool) :
    Same μ J (fun a ↦ signed (f a) b) (fun a ↦ signed (g a) b) := by
  cases b
  · exact h.compl
  exact h

theorem Same.pair {ν : CoreLaw.Dist C} {I : C → T} {r s : C → ℝ} (h : Same μ J f g)
    (hr : Same ν I r s) :
    Same (Ordinary.pair μ ν) (fun z ↦ (J z.1, I z.2))
      (fun z ↦ f z.1 * r z.2) (fun z ↦ g z.1 * s z.2) := by
  intro φ
  rw [E_pair, E_pair]
  calc
    _ = E μ (fun a ↦ E ν (fun c ↦ φ (J a, I c) * (f a * s c))) := by
      refine E_congr fun a _ ↦ ?_
      simpa only [mul_assoc] using hr (fun y ↦ φ (J a, y) * f a)
    _ = _ := by
      rw [E_comm μ, E_comm μ]
      refine E_congr fun c _ ↦ ?_
      simpa only [mul_assoc, mul_comm (s c)] using h (fun y ↦ φ (y, I c) * s c)

theorem E_iid_cons (μ : CoreLaw.Dist A) (f : (Fin (l + 1) → A) → ℝ) :
    E (iid μ (l + 1)) f =
      E (pair μ (iid μ l)) (fun z ↦ f (Fin.cons z.1 z.2)) := by
  rw [E, ← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ A))]
  simp only [E, iid, CoreLaw.draw, pair, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

theorem Same.iid (h : Same μ J f g) (l : ℕ) :
    Same (Pinning.iid μ l) (fun x ↦ J ∘ x)
      (fun x ↦ ∏ i, f (x i)) (fun x ↦ ∏ i, g (x i)) := by
  induction l with
  | zero => intro φ; simp
  | succ l ih =>
    intro φ
    rw [E_iid_cons, E_iid_cons]
    have he (z : A × (Fin l → A)) : J ∘ Fin.cons z.1 z.2 = Fin.cons (J z.1) (J ∘ z.2) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact h.pair ih (fun z ↦ φ (Fin.cons z.1 z.2))

end

end

end Papers.arxiv_2611_05981.Ordinary
