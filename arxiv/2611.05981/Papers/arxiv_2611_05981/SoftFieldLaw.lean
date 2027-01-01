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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Countable measures in the soft-field iteration
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- A finite-depth field may use different outcomes for the same field value.
This represents the sum of the corresponding weighted point masses. -/
structure Law where
  /-- All histories at the current depth. -/
  Sample : Type
  [countable : Countable Sample]
  /-- Weight of this history, without normalization. -/
  mass : Sample → ℝ
  /-- Log-likelihood field. -/
  value : Sample → ℝ

attribute [instance] Law.countable

/-- Total weighted mass in Section 4. -/
@[expose] def Law.total (L : Law) := ∑' i, L.mass i

/-- Finiteness of both exponential moments ensures integrability of cosh.
Symmetry is witnessed by an explicit weight-preserving permutation. -/
structure Regular (L : Law) : Prop where
  nonneg : ∀ i, 0 ≤ L.mass i
  finite : Summable L.mass
  plus : Summable (fun i ↦ L.mass i * exp (L.value i))
  minus : Summable (fun i ↦ L.mass i * exp (-L.value i))
  symm : ∃ e : L.Sample ≃ L.Sample,
    (∀ i, L.mass (e i) = L.mass i) ∧ (∀ i, L.value (e i) = -L.value i)

variable {L : Law}

theorem Regular.cosh (h : Regular L) : Summable (fun i ↦ L.mass i * Real.cosh (L.value i)) := by
  simpa only [cosh_eq, ← mul_div_assoc, mul_add] using (h.plus.add h.minus).div_const 2

/-- The frozen boundary gives zero soft mass. -/
@[expose] def frozen : Law := ⟨Unit, fun _ ↦ 0, fun _ ↦ 0⟩

theorem frozen_regular : Regular frozen := by
  refine ⟨fun _ ↦ le_rfl, ?_, ?_, ?_, ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ neg_zero.symm⟩⟩
  all_goals simp [frozen]

theorem frozen_zero : frozen.total = 0 := by simp [Law.total, frozen]

variable {A : Type}

private theorem product_summable {f g : A → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable (fun x : A × A ↦ f x.1 * g x.2) :=
  summable_mul_of_summable_norm hf.norm hg.norm

/-- Multiply the law of the difference of two iid fields by a scale factor. -/
@[expose] def difference [Countable A] (p y : A → ℝ) (c : ℝ) : Law :=
  ⟨A × A, fun x ↦ c * (p x.1 * p x.2), fun x ↦ y x.1 - y x.2⟩

variable [Countable A] {p y : A → ℝ} {c : ℝ}

theorem difference_total (hp : HasSum p 1) (y : A → ℝ) (c : ℝ) :
    (difference p y c).total = c := by
  have ht := (hp.mul hp (product_summable hp.summable hp.summable)).mul_left c
  simpa only [mul_one, Law.total, difference] using ht.tsum_eq

theorem difference_regular (hp : HasSum p 1) (hn : ∀ i, 0 ≤ p i) (hc : 0 ≤ c)
    (h₁ : Summable (fun i ↦ p i * exp (y i))) (h₂ : Summable (fun i ↦ p i * exp (-y i))) :
    Regular (difference p y c) := by
  refine ⟨fun i ↦ mul_nonneg hc (mul_nonneg (hn i.1) (hn i.2)),
    (product_summable hp.summable hp.summable).mul_left c, ?_, ?_, ?_⟩
  · refine ((product_summable h₁ h₂).mul_left c).congr ?_
    intro i
    simp only [difference, sub_eq_add_neg, exp_add]
    ring
  · refine ((product_summable h₂ h₁).mul_left c).congr ?_
    intro i
    simp only [difference, neg_sub]
    rw [sub_eq_add_neg, exp_add]
    ring
  · exact ⟨Equiv.prodComm A A, fun i ↦ congrArg (c * ·) (mul_comm _ _),
      fun _ ↦ (neg_sub _ _).symm⟩

end

end

end Papers.arxiv_2611_05981.SoftField
