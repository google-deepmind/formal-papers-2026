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

public import Papers.arxiv_2611_05981.SoftFieldTest
import Mathlib.Tactic.Choose

/-!
# Positive mixtures of translated tests
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {A : Type} {p y : A → ℝ} {f g : ℝ → ℝ}

/-- A nonnegative summable envelope makes a countable sum of tests a test.
The coefficients of every chosen upper support are separately summable. -/
theorem test_tsum {u : A → ℝ → ℝ} (hu : ∀ i, Test (u i))
    (hp : Summable p) (hb : ∀ i t, u i t ≤ p i) : Test (fun t ↦ ∑' i, u i t) := by
  have hs (t) : Summable fun i ↦ u i t :=
    Summable.of_nonneg_of_le (fun i ↦ (hu i).nonneg t) (fun i ↦ hb i t) hp
  refine ⟨fun t ↦ tsum_nonneg fun i ↦ (hu i).nonneg t,
    ⟨∑' i, p i, fun t ↦ (hs t).tsum_le_tsum (fun i ↦ hb i t) hp⟩, ?_⟩
  intro t
  choose c d hc hd he hl using fun i ↦ (hu i).support t
  have hcs : Summable c := by
    apply Summable.of_nonneg_of_le hc _ ((hs t).div_const (exp t))
    intro i
    rw [le_div_iff₀ (exp_pos _), he]
    exact le_add_of_nonneg_right (mul_nonneg (hd i) (exp_pos _).le)
  have hds : Summable d := by
    apply Summable.of_nonneg_of_le hd _ ((hs t).div_const (exp (-t)))
    intro i
    rw [le_div_iff₀ (exp_pos _), he]
    exact le_add_of_nonneg_left (mul_nonneg (hc i) (exp_pos _).le)
  refine ⟨∑' i, c i, ∑' i, d i, tsum_nonneg hc, tsum_nonneg hd, ?_, ?_⟩
  · simp only [he, (hcs.mul_right _).tsum_add (hds.mul_right _), tsum_mul_right]
  · intro z
    rw [← tsum_mul_right, ← tsum_mul_right, ← (hcs.mul_right _).tsum_add (hds.mul_right _)]
    exact (hs z).tsum_le_tsum (fun i ↦ hl i z) ((hcs.mul_right _).add (hds.mul_right _))

/-- Apply an unnormalized shift distribution, allowing additive size marks. -/
@[expose] def applyShifts {M : Type} [Add M] (p : A → ℝ) (y : A → M)
    (f : M → ℝ) (t : M) : ℝ := ∑' i, p i * f (t + y i)

/-- Tests used to identify measures. The shift series only require a
uniform bound and nonnegativity, without a concavity hypothesis. -/
structure Probe {M : Type} (f : M → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ f z
  bound : ∃ C, ∀ z, f z ≤ C

theorem Test.probe (hf : Test f) : Probe f := ⟨hf.nonneg, hf.bound⟩

theorem Probe.weighted_sum {M : Type} {u : M → ℝ} (hf : Probe u)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → M) :
    Summable (fun i ↦ p i * u (y i)) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp i) (hf.nonneg _))
    (fun i ↦ mul_le_mul_of_nonneg_left (hC _) (hp i)) (hs.mul_right C)

theorem Probe.shifts {M : Type} [Add M] {u : M → ℝ} (hf : Probe u)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → M) :
    Probe (applyShifts p y u) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨fun _ ↦ tsum_nonneg fun i ↦ mul_nonneg (hp i) (hf.nonneg _),
    ⟨∑' i, p i * C, fun t ↦ ?_⟩⟩
  exact (hf.weighted_sum hp hs (fun i ↦ t + y i)).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left (hC _) (hp i)) (hs.mul_right C)

theorem Test.weighted_sum (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → ℝ) :
    Summable (fun i ↦ p i * f (y i)) :=
  hf.probe.weighted_sum hp hs y

theorem Test.shifts (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → ℝ) :
    Test (applyShifts p y f) := by
  obtain ⟨C, hC⟩ := hf.bound
  have h (i : A) : Test (fun t ↦ p i * f (t + y i)) := by
    simpa only [add_comm] using (hf.translate (y i)).scale (hp i)
  exact test_tsum h (hs.mul_right C) (fun i _ ↦ mul_le_mul_of_nonneg_left (hC _) (hp i))

theorem applyShifts_mono (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hf : Test f) (hg : Test g)
    (h : ∀ t, f t ≤ g t) (y : A → ℝ) (t : ℝ) :
    applyShifts p y f t ≤ applyShifts p y g t :=
  (hf.weighted_sum hp hs (fun i ↦ t + y i)).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left (h _) (hp i)) (hg.weighted_sum hp hs _)

end

end

end Papers.arxiv_2611_05981.SoftField
