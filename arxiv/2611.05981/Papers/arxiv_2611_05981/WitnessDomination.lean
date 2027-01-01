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

public import Papers.arxiv_2611_05981.WitnessSeries

/-!
# Comparing independent Poisson pools before normalization
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {A B C M : Type} [Fintype A] [Fintype B] [Fintype C]
  [AddCommMonoid M] {p : A → ℝ} {q : B → ℝ} {c : C → ℝ}
  {y : A → M} {z : B → M} {u : C → M} {f : M → ℝ} {t : M}

theorem series_le (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hf : Probe f)
    (he : ∀ g : M → ℝ, Probe g → ∑ i, p i * g (y i) ≤ ∑ i, q i * g (z i)) (t : M) :
    series p y f t ≤ series q z f t := by
  have hs := (hasSum_fintype p).summable
  have hr := (hasSum_fintype q).summable
  refine hasSum_le ?_ (series_coeff hp y hf t) (series_coeff hq z hf t)
  intro n
  induction n generalizing t with
  | zero => rw [coeff_zero, coeff_zero]
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity)
    rw [coeff_succ hf hp hs, coeff_succ hf hq hr, applyShifts, applyShifts, tsum_fintype,
      tsum_fintype]
    exact le_trans (he _ ((hf.coeff_test hp hs y n).comp (fun a ↦ t + a)))
      (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih _) (hq i))

theorem series_add (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (y : A → M) (z : B → M)
    (hf : Probe f) (t : M) :
    series (Sum.elim p q) (Sum.elim y z) f t = series p y (series q z f) t := by
  refine series_split ?_ (Sum.rec hp hq) hp hq hf t
  intro g _
  simp only [tsum_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

variable {L : Type} [AddCommMonoid L] {v : B → L} {g : L → ℝ}

/-- Multiply two independent bounded tests. -/
@[expose] def pair (f : M → ℝ) (g : L → ℝ) (p : M × L) := f p.1 * g p.2

omit [AddCommMonoid M] [AddCommMonoid L] in
theorem pair_probe (hf : Probe f) (hg : Probe g) : Probe (pair f g) := by
  obtain ⟨K, hk⟩ := hf.bound
  obtain ⟨H, hh⟩ := hg.bound
  exact ⟨fun _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _), K * H, fun a ↦
    mul_le_mul (hk _) (hh _) (hg.nonneg _) ((hf.nonneg _).trans (hk a.1))⟩

theorem series_right (f : M → ℝ) (g : L → ℝ) (q : B → ℝ) (v : B → L) (t : M × L) :
    series q (fun i ↦ ((0 : M), v i)) (pair f g) t =
      f t.1 * series q v g t.2 := by
  simp only [series, applyShifts, shift, pair, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
    Prod.snd_sum, sum_const_zero, add_zero, mul_left_comm _ (f t.1), tsum_mul_left]

theorem series_pair (p : A → ℝ) (y : A → M) (q : B → ℝ) (v : B → L)
    (f : M → ℝ) (g : L → ℝ) :
    series p (fun i ↦ (y i, (0 : L)))
        (series q (fun i ↦ ((0 : M), v i)) (pair f g)) 0 =
      series p y f 0 * series q v g 0 := by
  rw [series]
  simp only [applyShifts, shift, series_right, zero_add, Prod.fst_sum, Prod.snd_sum,
    sum_const_zero, ← mul_assoc, tsum_mul_right]
  simp only [series, applyShifts, shift, zero_add, mul_assoc]

theorem three_pools {w : C → M × L} {r : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hr : 0 ≤ r) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hf : Probe f) (hg : Probe g)
    (h : ∀ a : M × L → ℝ, Probe a →
      ∑ i, c i * a (w i) ≤ r * a 0 +
        ((∑ i, p i * a (y i, 0)) + ∑ i, q i * a (0, v i))) :
    series c w (pair f g) 0 ≤ exp r * (series p y f 0 * series q v g 0) := by
  let p' := Sum.elim (fun _ : Unit ↦ r) (Sum.elim p q)
  let y' := Sum.elim (fun _ : Unit ↦ (0 : M × L))
    (Sum.elim (fun i ↦ (y i, (0 : L))) (fun i ↦ ((0 : M), v i)))
  have ht : ∀ i, 0 ≤ p' i := Sum.rec (fun _ ↦ hr) (Sum.rec hp hq)
  refine (series_le (z := y') hc ht (pair_probe hf hg) ?_ 0).trans_eq ?_
  · intro a ha
    simpa only [p', y', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique] using h a ha
  · unfold p' y'
    rw [series_add (fun _ ↦ hr) (Sum.rec hp hq) _ _ (pair_probe hf hg),
      series, zero_shift_cloud _ hr, Fintype.sum_unique, series_add hp hq _ _ (pair_probe hf hg),
      series_pair]

end

end

end Papers.arxiv_2611_05981.Witness
