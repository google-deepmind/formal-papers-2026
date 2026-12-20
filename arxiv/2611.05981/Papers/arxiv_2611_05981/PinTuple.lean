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

public import Papers.arxiv_2611_05981.PinMean
public import Papers.arxiv_2611_05981.Basic

/-!
# Independent samples of variable indices, with replacement
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A : Type} [Fintype A] {n j l : ℕ}

/-- Independent samples from a common finite law. -/
@[expose] def iid (p : CoreLaw.Dist A) (l : ℕ) := draw (fun _ : Fin l ↦ p)

theorem E_iid_append (p : CoreLaw.Dist A) (f : (Fin (j + l) → A) → ℝ) :
    E (iid p (j + l)) f =
      E (iid p j) (fun x ↦ E (iid p l) (fun y ↦ f (Fin.append x y))) := by
  rw [E, ← Equiv.sum_comp (Fin.appendEquiv j l), Fintype.sum_prod_type]
  simp only [E, iid, draw, mul_sum, ← mul_assoc]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  change (∏ i, p.wt (Fin.append x y i)) * f (Fin.append x y) = _
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem E_draw_product (p : Fin l → CoreLaw.Dist A) (f : Fin l → A → ℝ) :
    E (draw p) (fun x ↦ ∏ i, f i (x i)) = ∏ i, E (p i) (f i) := by
  simp only [E, draw, ← prod_mul_distrib, Fintype.prod_sum]

theorem E_draw_at (p : Fin l → CoreLaw.Dist A) (a : Fin l) (f : A → ℝ) :
    E (draw p) (fun x ↦ f (x a)) = E (p a) f := by
  let g := fun i x ↦ if i = a then f x else (1 : ℝ)
  have he (i : Fin l) : E (p i) (g i) = if i = a then E (p i) f else 1 := by
    by_cases hi : i = a <;> simp [hi, g, E_const]
  simpa only [he, show ∀ x : Fin l → A, (∏ i, g i (x i)) = f (x a) from
    fun x ↦ by simp [g], prod_ite_eq', mem_univ, ↓reduceIte] using E_draw_product p g

/-- Uniform coordinate in a nonempty set. -/
@[expose] def uniformIdx (hn : 0 < n) : CoreLaw.Dist (Fin n) where
  wt _ := (n : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [mul_inv_cancel₀ (show (n : ℝ) ≠ 0 by positivity)]

/-- Random tuple of variable indices. -/
@[expose] def sites (hn : 0 < n) (l : ℕ) := iid (uniformIdx hn) l

/-- Values of the ordered coordinates in a tuple. -/
@[expose] def project (I : Fin l → Fin n) (x : Assignment n) := fun i ↦ x (I i)

/-- Observation of a single coordinate. -/
@[expose] def bit (i : Fin n) (x : Assignment n) := x i

theorem project_append (J : Fin j → Fin n) (I : Fin l → Fin n) (x y : Assignment n) :
    project (Fin.append J I) y = project (Fin.append J I) x ↔
      (project J y, project I y) = (project J x, project I x) := by
  rw [Prod.mk.injEq]
  constructor
  · intro he
    exact ⟨funext fun i ↦ by simpa [project] using congrFun he (i.castAdd l),
      funext fun i ↦ by simpa [project] using congrFun he (i.natAdd j)⟩
  rintro ⟨hj, hi⟩
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simpa [project] using congrFun hj a
  · simpa [project] using congrFun hi a

end

end

end Papers.arxiv_2611_05981.Pinning
