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
# Exponential generating functions of ordered marks
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {A B C M : Type} [Fintype A] [Fintype B] [Fintype C]
  [AddCommMonoid M] {p : A → ℝ} {q : B → ℝ} {c : C → ℝ}
  {y : A → M} {z : B → M} {u : C → M} {f : M → ℝ} {t : M}

/-- Unnormalized Poisson sum over ordered marks. -/
@[expose] def series (p : A → ℝ) (y : A → M) (f : M → ℝ) (t : M) :=
  exp (∑ i, p i) * applyShifts (weight p) (shift y) f t

theorem series_coeff (hp : ∀ i, 0 ≤ p i) (y : A → M) (hf : Probe f) (t : M) :
    HasSum (fun j ↦ coeff p y f j t) (series p y f t) := by
  simpa only [series, tsum_fintype] using coeff_series hf hp (hasSum_fintype _).summable y t

theorem series_probe (hp : ∀ i, 0 ≤ p i) (y : A → M) (hf : Probe f) :
    Probe (series p y f) := by
  have ht := hf.shifts (weight_nonneg hp)
    (weight_total hp (hasSum_fintype _).summable).summable (shift y)
  obtain ⟨K, hK⟩ := ht.bound
  exact ⟨fun _ ↦ mul_nonneg (exp_pos _).le (ht.nonneg _), exp (∑ i, p i) * K,
    fun _ ↦ mul_le_mul_of_nonneg_left (hK _) (exp_pos _).le⟩

theorem series_split (h : Split c u p y q z) (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hf : Probe f) (t : M) :
    series c u f t = series p y (series q z f) t := by
  have hm := h.mass
  simp only [tsum_fintype] at hm
  rw [series, hm, exp_add, h.cloud hc (hasSum_fintype _).summable hp
    (hasSum_fintype _).summable hq (hasSum_fintype _).summable hf]
  simp only [series, applyShifts, mul_left_comm _ (exp (∑ i, q i)), tsum_mul_left, mul_assoc]

theorem series_reindex (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hf : Probe f)
    (he : ∀ g : M → ℝ, Probe g → ∑ i, p i * g (y i) = ∑ i, q i * g (z i)) (t : M) :
    series p y f t = series q z f t := by
  have hs : Split p y (fun _ : Unit ↦ 0) (fun _ ↦ 0) q z := by
    intro g hg
    simpa only [tsum_fintype, zero_mul, sum_const_zero, zero_add] using he g hg
  rw [series_split hs hp (fun _ ↦ le_rfl) hq hf, series, zero_shift_cloud 0 le_rfl]
  simp

theorem series_empty [IsEmpty A] (p : A → ℝ) (y : A → M) (hf : Probe f) (t : M) :
    series p y f t = f t := by
  rw [series_reindex (fun i ↦ isEmptyElim i) (q := fun _ : Unit ↦ 0) (z := fun _ ↦ 0)
    (fun _ ↦ le_rfl) hf (fun g _ ↦ by simp), series, zero_shift_cloud 0 le_rfl]
  simp

theorem series_single {a : ℝ} (ha : 0 ≤ a) (v : M) (hf : Probe f) (t : M) :
    HasSum (fun j : ℕ ↦ a ^ j / j.factorial * f (t + j • v))
      (series (fun _ : Unit ↦ a) (fun _ ↦ v) f t) := by
  refine (series_coeff (fun _ ↦ ha) _ hf t).congr_fun fun j ↦ ?_
  rw [coeff, applyShifts, tsum_fintype, Fintype.sum_unique]
  simp only [tupleWeight_eq, prod_const, card_fin, shift, sum_const]

theorem series_option {p : Option A → ℝ} (hp : ∀ i, 0 ≤ p i) (y : Option A → M)
    (hf : Probe f) (t : M) :
    HasSum (fun j : ℕ ↦ p none ^ j / j.factorial *
      series (p ∘ some) (y ∘ some) f (t + j • y none)) (series p y f t) := by
  have hs : Split p y (fun _ : Unit ↦ p none) (fun _ ↦ y none) (p ∘ some) (y ∘ some) := by
    intro g _
    simp only [tsum_fintype, Fintype.sum_option, Fintype.sum_unique, Function.comp_apply]
  rw [series_split hs hp (fun _ ↦ hp _) (fun _ ↦ hp _) hf]
  exact series_single (hp none) _ (series_probe (fun _ ↦ hp _) _ hf) _

omit [Fintype A] [Fintype B] in
theorem fibers {g : A × B → ℝ} {b : A → ℝ} {r : ℝ}
    (hp : ∀ i, 0 ≤ g i) (hh : ∀ a, HasSum (fun i ↦ g (a, i)) (b a)) (hb : HasSum b r) :
    HasSum g r := by
  have he : (fun a ↦ ∑' i, g (a, i)) = b := funext fun a ↦ (hh a).tsum_eq
  have hs := (summable_prod_of_nonneg hp).mpr
    ⟨fun a ↦ (hh a).summable, he.symm ▸ hb.summable⟩
  rw [hs.hasSum_iff, hs.tsum_prod, he, hb.tsum_eq]

end

end

end Papers.arxiv_2611_05981.Witness
