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
import Mathlib.Algebra.BigOperators.Field

/-!
# Conditioning on the value of a finite observation
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

open scoped Classical in
/-- Conditional law given `J = b`, using the original law on null fibers. -/
@[expose] def pinAt (p : CoreLaw.Dist A) (J : A → B) (b : B) : CoreLaw.Dist A :=
  if h : 0 < (imageLaw p J).wt b then
    { wt := fun y ↦ if J y = b then p.wt y / (imageLaw p J).wt b else 0
      pos := fun y ↦ ite_nonneg (div_nonneg (p.pos y) h.le) le_rfl
      total := by
        rw [← sum_filter, ← sum_div]
        exact div_self h.ne' }
  else p

/-- Posterior after revealing the observation on the sampled point. -/
@[expose] def pin (p : CoreLaw.Dist A) (J : A → B) (x : A) := pinAt p J (J x)

theorem pin_eq (p : CoreLaw.Dist A) {J : A → B} {x y : A} (he : J x = J y) :
    pin p J x = pin p J y := by simp only [pin, he]

open scoped Classical in
theorem pin_wt {p : CoreLaw.Dist A} (J : A → B) {x : A} (hx : 0 < p.wt x) (y : A) :
    (pin p J x).wt y = if J y = J x then p.wt y / (imageLaw p J).wt (J x) else 0 := by
  rw [pin, pinAt, dite_eq_left (image_pos J hx)]

theorem pin_support {p : CoreLaw.Dist A} {J : A → B} {x y : A}
    (hx : 0 < p.wt x) (hy : 0 < (pin p J x).wt y) : J y = J x ∧ 0 < p.wt y := by
  rw [pin_wt J hx] at hy
  split at hy
  next he => exact ⟨he, by simpa only [zero_mul] using (lt_div_iff₀ (image_pos J hx)).mp hy⟩
  · exact absurd hy (lt_irrefl _)

theorem balance (p : CoreLaw.Dist A) (J : A → B) (x y : A) :
    p.wt x * (pin p J x).wt y = p.wt y * (pin p J y).wt x := by
  rcases (p.pos x).eq_or_lt with hx|hx
  · rcases (p.pos y).eq_or_lt with hy|hy
    · simp [← hx, ← hy]
    · simp [pin_wt J hy, ← hx]
  rcases (p.pos y).eq_or_lt with hy|hy
  · simp [pin_wt J hx, ← hy]
  rw [pin_wt J hx, pin_wt J hy]
  by_cases he : J y = J x
  · simp only [he, ↓reduceIte]
    ring
  · simp [he, Ne.symm he]

theorem unpin (p : CoreLaw.Dist A) (J : A → B) (f : A → ℝ) :
    E p (fun x ↦ E (pin p J x) f) = E p f := by
  simp only [E, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [balance p J _ y, ← sum_mul, ← mul_sum, CoreLaw.Dist.total, mul_one]

theorem conditional_wt {p : CoreLaw.Dist A} (J : A → B) (I : A → C)
    {x : A} (hx : 0 < p.wt x) :
    (imageLaw (pin p J x) I).wt (I x) =
      (imageLaw p (fun y ↦ (J y, I y))).wt (J x, I x) / (imageLaw p J).wt (J x) := by
  classical
  change (pin p J x).pr _ = p.pr _ / _
  simp only [CoreLaw.Dist.pr, sum_filter, pin_wt J hx, Prod.mk.injEq, sum_div]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases he : J y = J x <;> by_cases hi : I y = I x <;> simp [he, hi]

end

end

end Papers.arxiv_2611_05981.Pinning
