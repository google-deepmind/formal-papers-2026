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

public import Papers.arxiv_2611_05981.GraphUpper
public import Papers.arxiv_2611_05981.GraphPoisson

/-!
# Controlling the degree tail in graph expectations
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {d k K : ℕ} {α b : ℝ}

/-- Graph degree probability before the limit, with one variable removed. -/
@[expose] def degree (d : ℕ) (i : Index) (j : ℕ) :=
  bin i.2 (hit (size d i.1 + 1) (d + 1)) j

/-- Average an observable depending on the degree of the restored variable. -/
@[expose] def combine (d : ℕ) (i : Index) (f : ℕ → ℝ) :=
  ∑ j ∈ range (i.2 + 1), degree d i j * f j

theorem degree_pos (d : ℕ) (i : Index) (j : ℕ) : 0 ≤ degree d i j := by
  have hp : hit (size d i.1 + 1) (d + 1) ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < ↑(size d i.1 + 1))).mpr
      (Nat.cast_le.mpr ((fits d _).trans (Nat.le_succ _)))
  have hh : 0 ≤ hit (size d i.1 + 1) (d + 1) := by unfold hit; positivity
  have ht := sub_nonneg.mpr hp
  unfold degree bin
  positivity

theorem degree_total (d : ℕ) (i : Index) : ∑ j ∈ range (i.2 + 1), degree d i j = 1 := by
  let p := hit (size d i.1 + 1) (d + 1)
  have he := add_pow p (1 - p) i.2
  rw [add_sub_cancel, one_pow] at he
  exact (sum_congr rfl fun _ _ ↦ by unfold degree bin; dsimp only [p]; ring).trans he.symm

theorem combine_sub (d : ℕ) (i : Index) (f : ℕ → ℝ) (b : ℝ) :
    combine d i f - b = combine d i (fun j ↦ f j - b) := by
  simp only [combine, mul_sub, sum_sub_distrib, ← sum_mul, degree_total, one_mul]

theorem combine_le (d : ℕ) (i : Index) (K : ℕ) (f : ℕ → ℝ) (hf : ∀ j, f j ≤ b) :
    combine d i f ≤ (1 - ∑ j ∈ range K, degree d i j) * b +
      ∑ j ∈ range K, degree d i j * f j := by
  have he : ∑ j ∈ range K, degree d i j * (b - f j) ≤
      ∑ j ∈ range (i.2 + 1), degree d i j * (b - f j) := by
    rcases le_total K (i.2 + 1) with hh|hh
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun j _ _ ↦
        mul_nonneg (degree_pos _ _ _) (sub_nonneg.mpr (hf j)))
    exact le_of_eq (sum_subset (range_mono hh) (fun j _ hj ↦ by
      have ht : i.2 < j := by simp only [mem_range] at hj; omega
      simp [degree, bin, Nat.choose_eq_zero_of_lt ht])).symm
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, degree_total, one_mul] at he
  unfold combine
  linarith only [he]

theorem combine_upper (d K : ℕ) {f : Index → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i j, f i j ≤ b)
    (hg : ∀ j ∈ range K, UpperLimit (density α) (fun i ↦ f i j) (g j)) :
    UpperLimit (density α) (fun i ↦ combine d i (f i))
      (tail ((d + 1) * α) K * b +
        ∑ j ∈ range K, pois ((d + 1) * α) j * g j) := by
  have ht : Tendsto (fun i ↦ ∑ j ∈ range K, degree d i j) (density α)
      (𝓝 (∑ j ∈ range K, pois ((d + 1) * α) j)) :=
    tendsto_finsetSum _ fun j _ ↦ incident_limit d j α
  have hs := UpperLimit.of_tendsto (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const b)
  refine (hs.add (UpperLimit.sum (u := fun j i ↦ degree d i j * f i j)
    (v := fun j ↦ pois ((d + 1) * α) j * g j) (range K) fun j hj ↦
      (hg j hj).mul (incident_limit d j α) (fun _ ↦ degree_pos _ _ _))).of_le ?_
  exact Eventually.of_forall fun i ↦ combine_le d i K _ (hf i)

theorem combine_upper_all (d : ℕ) {f : Index → ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (hf : ∀ i j, f i j ≤ b)
    (hg : ∀ j, UpperLimit (density α) (fun i ↦ f i j) (g j))
    (hc : Tendsto (fun K ↦ ∑ j ∈ range K, pois ((d + 1) * α) j * g j) atTop (𝓝 c)) :
    UpperLimit (density α) (fun i ↦ combine d i (f i)) c := by
  have ht := ((tail_zero ((d + 1) * α)).mul_const b).add hc
  rw [zero_mul, zero_add] at ht
  exact UpperLimit.close ht (Eventually.of_forall fun K ↦ combine_upper d K hf (fun j _ ↦ hg j))

theorem combine_limit (d : ℕ) {f : Index → ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (hf : ∀ i j, |f i j| ≤ b)
    (hg : ∀ j, Tendsto (fun i ↦ f i j) (density α) (𝓝 (g j)))
    (hc : Tendsto (fun K ↦ ∑ j ∈ range K, pois ((d + 1) * α) j * g j) atTop (𝓝 c)) :
    Tendsto (fun i ↦ combine d i (f i)) (density α) (𝓝 c) := by
  refine tendsto_order.mpr ⟨fun u hu ↦ ?_, combine_upper_all d
    (fun i j ↦ le_trans (le_abs_self _) (hf i j)) (fun j ↦ .of_tendsto (hg j)) hc⟩
  have ht := combine_upper_all d (α := α) (f := fun i j ↦ -f i j) (g := fun j ↦ -g j)
    (c := -c) (fun i j ↦ le_trans (neg_le_abs _) (hf i j))
    (fun j ↦ .of_tendsto (hg j).neg) (by simp only [mul_neg, sum_neg_distrib]; exact hc.neg)
  simpa only [combine, mul_neg, sum_neg_distrib, neg_lt_neg_iff] using ht (-u) (neg_lt_neg hu)

theorem truncated_sum {D : ℝ} (hD : 0 ≤ D) (K : ℕ) (f : ℕ → ℝ) :
    Tendsto (fun T ↦ ∑ j ∈ range T, pois D j * (if j < K then f j else f 0))
      atTop (𝓝 (avg hD K f)) := by
  let g := fun j ↦ if j < K then f j else f 0
  have ht := ((pois_total D).tendsto_sum_nat.mul_const (f 0)).add
    (tendsto_const_nhds (x := ∑ j ∈ range K, pois D j * (g j - f 0)))
  have he : 1 * f 0 + ∑ j ∈ range K, pois D j * (g j - f 0) = avg hD K f := by
    have heq := sum_congr (s₁ := range K) (s₂ := range K) rfl fun j hj ↦
      show pois D j * (g j - f 0) = pois D j * (f j - f 0) by
        simp only [g, mem_range.mp hj, ↓reduceIte]
    rw [heq, avg_eq, tail]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop K] with T hT
  have hh := sum_subset (f := fun j ↦ pois D j * (g j - f 0)) (range_mono hT)
    (fun j _ hj ↦ by simp [g, show ¬ j < K from fun he ↦ hj (mem_range.mpr he)])
  rw [hh]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, add_sub_cancel, g]

end

end

end Papers.arxiv_2611_05981.GraphLaw
