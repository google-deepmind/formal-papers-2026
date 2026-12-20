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

public import Papers.arxiv_2611_05981.SoftFieldJoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Superposition of marked Poisson clouds
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {A B C M : Type} {p : A → ℝ} {q : B → ℝ} {c : C → ℝ}
  {y : A → M} {z : B → M} {u : C → M} {f : M → ℝ}

theorem Probe.one : Probe (fun _ : M ↦ 1) :=
  ⟨fun _ ↦ zero_le_one, 1, fun _ ↦ le_rfl⟩

theorem Probe.comp {N : Type} (hf : Probe f) (g : N → M) : Probe (fun x ↦ f (g x)) := by
  obtain ⟨K, hk⟩ := hf.bound
  exact ⟨fun _ ↦ hf.nonneg _, K, fun _ ↦ hk _⟩

/-- The two constituent intensity measures sum to the third under
the indicated mark maps. Mark spaces may carry an integer size. -/
@[expose] def Split (c : C → ℝ) (u : C → M) (p : A → ℝ) (y : A → M)
    (q : B → ℝ) (z : B → M) : Prop :=
  ∀ f : M → ℝ, Probe f →
    ∑' i, c i * f (u i) = (∑' i, p i * f (y i)) + ∑' i, q i * f (z i)

theorem Split.mass (h : Split c u p y q z) :
    ∑' i, c i = (∑' i, p i) + ∑' i, q i := by
  simpa only [mul_one] using h _ Probe.one

variable [AddCommMonoid M]

theorem Split.coefficient (h : Split c u p y q z) (hc : ∀ i, 0 ≤ c i) (ht : Summable c)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hq : ∀ i, 0 ≤ q i) (hr : Summable q)
    (hf : Probe f) (n : ℕ) :
    coeff c u f n = joint p y q z f n := by
  induction n with
  | zero => exact funext fun t ↦ by rw [coeff_zero, joint_zero]
  | succ n ih =>
    funext t
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    rw [coeff_succ hf hc ht, joint_succ hp hs hq hr hf, ← ih]
    exact h _ ((hf.coeff_test hc ht u n).comp (fun x ↦ t + x))

/-- Split a marked Poisson sum into two independent clouds. This holds
at zero intensity and allows arbitrarily many histories with the same mark. -/
theorem Split.cloud (h : Split c u p y q z) (hc : ∀ i, 0 ≤ c i) (ht : Summable c)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hq : ∀ i, 0 ≤ q i) (hr : Summable q)
    (hf : Probe f) (t : M) : applyShifts (weight c) (shift u) f t =
      applyShifts (weight p) (shift y) (applyShifts (weight q) (shift z) f) t := by
  have hg := (coeff_series hf hc ht u t).unique
    ((joint_series hp hs hq hr hf y z t).congr_fun (fun n ↦
      congrFun (h.coefficient hc ht hp hs hq hr hf n) t))
  rw [h.mass, add_comm, exp_add, mul_assoc] at hg
  exact mul_left_cancel₀ (exp_pos _).ne' (mul_left_cancel₀ (exp_pos _).ne' hg)

theorem zero_shift_cloud (a : ℝ) (ha : 0 ≤ a) (f : M → ℝ) (t : M) :
    applyShifts (weight (fun _ : Unit ↦ a)) (shift (fun _ ↦ (0 : M))) f t = f t := by
  have h := weight_total (p := fun _ : Unit ↦ a) (fun _ ↦ ha) (hasSum_fintype _).summable
  simp only [applyShifts, shift, Finset.sum_const_zero, add_zero, tsum_mul_right, h.tsum_eq,
    one_mul]

theorem split_clouds (hc : ∀ i, 0 ≤ c i) (ht : Summable c)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hq : ∀ i, 0 ≤ q i) (hr : Summable q)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ f : M → ℝ, Probe f → ∑' i, c i * f (u i) =
      b * f 0 + (∑' i, p i * f (y i)) + ∑' i, q i * f (z i))
    (hf : Probe f) :
    ∑' x, weight c x * f (shift u x) =
      ∑' x : Cloud A × Cloud B, weight p x.1 * weight q x.2 *
        f (shift y x.1 + shift z x.2) := by
  let r := Sum.elim p q
  let v := Sum.elim y z
  have h₁ : Split r v p y q z := by
    intro g hg
    exact Summable.tsum_sum (f := fun i ↦ r i * g (v i))
      (hg.weighted_sum hp hs y) (hg.weighted_sum hq hr z)
  have h₂ : Split c u (fun _ : Unit ↦ b) (fun _ ↦ 0) r v := by
    intro g hg
    rw [h g hg, h₁ g hg, add_assoc]
    simp
  have h₃ : ∀ i, 0 ≤ r i := fun i ↦ by
    cases i with
    | inl i => exact hp i
    | inr i => exact hq i
  have h₄ : Summable r := Summable.sum r hs hr
  have he := h₂.cloud hc ht (fun _ ↦ hb) (hasSum_fintype _).summable h₃ h₄ hf 0
  rw [zero_shift_cloud b hb, h₁.cloud h₃ h₄ hp hs hq hr hf] at he
  have ht' := hf.weighted_sum (p := fun x : Cloud A × Cloud B ↦ weight p x.1 * weight q x.2)
    (fun x ↦ mul_nonneg (weight_nonneg hp _) (weight_nonneg hq _))
    (summable_mul_of_summable_norm (weight_total hp hs).summable.norm
      (weight_total hq hr).summable.norm) (fun x ↦ shift y x.1 + shift z x.2)
  rw [ht'.tsum_prod]
  simpa only [applyShifts, zero_add, ← tsum_mul_left, mul_assoc] using he

end

end

end Papers.arxiv_2611_05981.SoftField
