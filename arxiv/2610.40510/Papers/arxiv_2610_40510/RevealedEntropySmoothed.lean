module

public import Papers.arxiv_2610_40510.RevealedEntropyVertexInc

/-!
# Revealed Entropy — Smoothed Cavity Increment (Step 2(c))

This file proves **Step 2(c)** (`smoothed_cavity_increment`, Eq. `eq:rsb-smoothed-cavity-increment`)
of Appendix E.3 of Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold* (arXiv:2610.40510v2):

For `d ≥ 1`, `SafeBetheKernel bk t`, and `θ ∈ (0, 1)`, there exist `C > 0` and `n₀ ≥ 4` such that
for every `s ∈ [0, 1]` and `n ≥ n₀`,
```
|f_{n+1} - f_n - ∑_{j ∈ ℳ_{dn}} b_{dn}(j) (∑_{l=0}^d Bin(d, θ)(l) A_l(n, j) - (θ d / 2) A_e(n, j))|
  ≤ C * log(n + 1)² / √n.
```
-/

open scoped BigOperators Finset
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2610_40510

section SmoothedCavityIncrement

private lemma binomPMF_nonneg_of_mem (m k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomPMF m p k := by
  unfold binomPMF
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma binom_window_sub_tail {d n m : ℕ} (hd : 1 ≤ d)
    (hm_pos : 0 < m) (hm_le : m ≤ d * n + d)
    (hn_exp : Nat.ceil (Real.exp (8 * (d : ℝ))) + 4 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {S : Finset ℕ}
    (hS : ∀ k ∈ S, k ∈ Finset.range (m + 1) ∧
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2 ≤ |(k : ℝ) - (m : ℝ) * (θ / 2)|) :
    ∑ k ∈ S, binomPMF m (θ / 2) k ≤ 2 / (n : ℝ) ^ 2 := by
  have hp0 : 0 ≤ θ / 2 := by linarith only [hθ0]
  have hp1 : θ / 2 ≤ 1 := by linarith only [hθ1]
  have hr_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have := Real.log_nonneg hn1
    positivity
  let T := (Finset.range (m + 1)).filter fun k : ℕ =>
    Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2 ≤ |(k : ℝ) - (m : ℝ) * (θ / 2)|
  have hsub : S ⊆ T := fun k hk => Finset.mem_filter.mpr (hS k hk)
  calc ∑ k ∈ S, binomPMF m (θ / 2) k
      ≤ ∑ k ∈ T, binomPMF m (θ / 2) k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => binomPMF_nonneg_of_mem m k hp0 hp1
    _ ≤ 2 * Real.exp (-2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2) ^ 2 / (m : ℝ)) :=
        binom_abs_sub_tail_le hm_pos hp0 hp1 hr_nn
    _ ≤ 2 / (n : ℝ) ^ 2 := exp_neg_half_window_le_inv_sq hd hm_pos hm_le hn_exp

private lemma smoothed_stepA_window_shrink {d n : ℕ} (hd : 1 ≤ d)
    (hn_exp : Nat.ceil (Real.exp (8 * (d : ℝ))) + 4 ≤ n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    {bk : BetheKernel Ω} {t s θ B_g : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hBg : 0 ≤ B_g)
    (hg_bd : ∀ K ∈ binomWindow (n + 1) (d * n + d) θ,
      |gFreeEnergy d (n + 1) K bk t s| ≤ B_g * ((n + 1 : ℕ) : ℝ)) :
    |smoothedFreeEnergy d (n + 1) bk t s θ -
      ∑ K ∈ binomWindow n (d * n + d) θ,
        binomPMF (d * n + d) (θ / 2) K * gFreeEnergy d (n + 1) K bk t s| ≤
      4 * B_g / (n : ℝ) := by
  have hp0 : 0 ≤ θ / 2 := by linarith only [hθ0]
  have hp1 : θ / 2 ≤ 1 := by linarith only [hθ1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_le : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
    exact mul_le_mul (Real.sqrt_le_sqrt hnle) (Real.log_le_log hn_pos hnle)
      (Real.log_nonneg hn1) (Real.sqrt_nonneg _)
  have hsub : binomWindow n (d * n + d) θ ⊆ binomWindow (n + 1) (d * n + d) θ := fun K hK => by
    rcases Finset.mem_filter.mp hK with ⟨hr, hbd⟩
    exact Finset.mem_filter.mpr ⟨hr, hbd.trans hrad_le⟩
  have hsm : smoothedFreeEnergy d (n + 1) bk t s θ =
      ∑ K ∈ binomWindow (n + 1) (d * n + d) θ,
        binomPMF (d * n + d) (θ / 2) K * gFreeEnergy d (n + 1) K bk t s := by
    unfold smoothedFreeEnergy; rw [show d * (n + 1) = d * n + d by ring]
  rw [hsm, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have htail : ∑ K ∈ binomWindow (n + 1) (d * n + d) θ \ binomWindow n (d * n + d) θ,
      binomPMF (d * n + d) (θ / 2) K ≤ 2 / (n : ℝ) ^ 2 := by
    refine binom_window_sub_tail hd (by positivity) le_rfl hn_exp hθ0 hθ1 fun K hK => ?_
    rcases Finset.mem_sdiff.mp hK with ⟨h1, h0⟩
    have hK_rng : K ∈ Finset.range (d * n + d + 1) := (Finset.mem_filter.mp h1).1
    refine ⟨hK_rng, ?_⟩
    have hgt : Real.sqrt (n : ℝ) * Real.log (n : ℝ) <
        |(K : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2| := by
      by_contra hle; push Not at hle
      exact h0 (Finset.mem_filter.mpr ⟨hK_rng, hle⟩)
    have hrad_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hn1)
    rw [show ((d * n + d : ℕ) : ℝ) * (θ / 2) = θ * ((d * n + d : ℕ) : ℝ) / 2 by ring]
    linarith only [hgt, hrad_nn]
  calc |∑ K ∈ binomWindow (n + 1) (d * n + d) θ \ binomWindow n (d * n + d) θ,
          binomPMF (d * n + d) (θ / 2) K * gFreeEnergy d (n + 1) K bk t s|
      ≤ ∑ K ∈ binomWindow (n + 1) (d * n + d) θ \ binomWindow n (d * n + d) θ,
          binomPMF (d * n + d) (θ / 2) K * (B_g * ((n + 1 : ℕ) : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K hK => ?_)
        rw [abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem _ K hp0 hp1)]
        exact mul_le_mul_of_nonneg_left (hg_bd K (Finset.mem_sdiff.mp hK).1)
          (binomPMF_nonneg_of_mem _ K hp0 hp1)
    _ = (∑ K ∈ binomWindow (n + 1) (d * n + d) θ \ binomWindow n (d * n + d) θ,
          binomPMF (d * n + d) (θ / 2) K) * (B_g * ((n + 1 : ℕ) : ℝ)) := by rw [Finset.sum_mul]
    _ ≤ (2 / (n : ℝ) ^ 2) * (B_g * ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right htail (by positivity)
    _ ≤ 4 * B_g / (n : ℝ) := by
        have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast (by omega : n + 1 ≤ 2 * n)
        calc (2 / (n : ℝ) ^ 2) * (B_g * ((n + 1 : ℕ) : ℝ))
            ≤ (2 / (n : ℝ) ^ 2) * (B_g * (2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2 hBg) (by positivity)
          _ = 4 * B_g / (n : ℝ) := by field_simp [hn_pos.ne']; ring

private lemma smoothed_stepB_couple_diff {d n : ℕ} (hd : 1 ≤ d)
    (hn_exp : Nat.ceil (Real.exp (8 * (d : ℝ))) + 4 ≤ n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    {bk : BetheKernel Ω} {t s θ B_g : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hBg : 0 ≤ B_g)
    (hd_rad : (d : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2)
    (hg_new : ∀ K ∈ binomWindow n (d * n + d) θ,
      |gFreeEnergy d (n + 1) K bk t s| ≤ B_g * ((n + 1 : ℕ) : ℝ))
    (hg_old : ∀ j ∈ binomWindow n (d * n) θ,
      |gFreeEnergy d n j bk t s| ≤ B_g * (n : ℝ)) :
    |(∑ K ∈ binomWindow n (d * n + d) θ,
        binomPMF (d * n + d) (θ / 2) K * gFreeEnergy d (n + 1) K bk t s) -
      smoothedFreeEnergy d n bk t s θ -
      ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
        ∑ j ∈ (binomWindow n (d * n) θ).filter (fun j => j + b ∈ binomWindow n (d * n + d) θ),
          binomPMF (d * n) (θ / 2) j *
            (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s)| ≤
      6 * B_g / (n : ℝ) := by
  have hp0 : 0 ≤ θ / 2 := by linarith only [hθ0]
  have hp1 : θ / 2 ≤ 1 := by linarith only [hθ1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let W0 := binomWindow n (d * n + d) θ
  let Wn := binomWindow n (d * n) θ
  let Wb : ℕ → Finset ℕ := fun b => Wn.filter fun j => j + b ∈ W0
  let Fnew : ℕ → ℝ := fun K => if K ∈ W0 then gFreeEnergy d (n + 1) K bk t s else 0
  have hsum_new : ∑ K ∈ W0, binomPMF (d * n + d) (θ / 2) K * gFreeEnergy d (n + 1) K bk t s =
      ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
        ∑ j ∈ Finset.range (d * n + 1), binomPMF (d * n) (θ / 2) j * Fnew (j + b) := by
    rw [← sum_binomPMF_add_conv (d * n) d (θ / 2) Fnew]
    have hfilt : ∑ K ∈ Finset.range (d * n + d + 1), binomPMF (d * n + d) (θ / 2) K * Fnew K =
        ∑ K ∈ (Finset.range (d * n + d + 1)).filter (fun K => K ∈ W0),
          binomPMF (d * n + d) (θ / 2) K * gFreeEnergy d (n + 1) K bk t s := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun K _ => by dsimp only [Fnew]; split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext K; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
  have hsum_old : smoothedFreeEnergy d n bk t s θ =
      ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
        ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s := by
    unfold smoothedFreeEnergy
    rw [← Finset.sum_mul, sum_binomPMF_eq_one d (θ / 2), one_mul]
  have htail_j : ∀ b ≤ d, ∀ j ∈ Finset.range (d * n + 1), j ∉ Wb b →
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2 ≤ |(j : ℝ) - ((d * n : ℕ) : ℝ) * (θ / 2)| := by
    intro b hbd j hj hj_not
    have hrad_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hn1)
    by_cases hjn : j ∈ Wn
    · have hjb_not : j + b ∉ W0 := fun h => hj_not (Finset.mem_filter.mpr ⟨hjn, h⟩)
      have hjb_rng : j + b ∈ Finset.range (d * n + d + 1) := by
        have := Finset.mem_range.mp hj; exact Finset.mem_range.mpr (by omega)
      have hgt : Real.sqrt (n : ℝ) * Real.log (n : ℝ) <
          |((j + b : ℕ) : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2| := by
        by_contra hle; push Not at hle
        exact hjb_not (Finset.mem_filter.mpr ⟨hjb_rng, hle⟩)
      have hb_diff : |(b : ℝ) - (d : ℝ) * (θ / 2)| ≤ (d : ℝ) := by
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        have hb_le : (b : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbd
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        exact abs_le.mpr
          ⟨by nlinarith only [hb0, hθ1, hd_nn], by nlinarith only [hb_le, hθ0, hd_nn]⟩
      have hsplit : ((j + b : ℕ) : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2 =
          ((j : ℝ) - ((d * n : ℕ) : ℝ) * (θ / 2)) + ((b : ℝ) - (d : ℝ) * (θ / 2)) := by
        push_cast; ring
      have htri := (abs_add_le ((j : ℝ) - ((d * n : ℕ) : ℝ) * (θ / 2))
        ((b : ℝ) - (d : ℝ) * (θ / 2)))
      rw [← hsplit] at htri
      linarith only [hgt, htri, hb_diff, hd_rad]
    · have hgt : Real.sqrt (n : ℝ) * Real.log (n : ℝ) <
          |(j : ℝ) - θ * ((d * n : ℕ) : ℝ) / 2| := by
        by_contra hle; push Not at hle
        exact hjn (Finset.mem_filter.mpr ⟨hj, hle⟩)
      rw [show ((d * n : ℕ) : ℝ) * (θ / 2) = θ * ((d * n : ℕ) : ℝ) / 2 by ring]
      linarith only [hgt, hrad_nn]
  have hinner : ∀ b ∈ Finset.range (d + 1),
      |(∑ j ∈ Finset.range (d * n + 1), binomPMF (d * n) (θ / 2) j * Fnew (j + b)) -
        (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s) -
        (∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j *
          (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s))| ≤
        6 * B_g / (n : ℝ) := fun b hb => by
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hsub1 : Wb b ⊆ Finset.range (d * n + 1) := fun j hj =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hsub2 : Wb b ⊆ Wn := Finset.filter_subset _ _
    have h1_split : ∑ j ∈ Finset.range (d * n + 1), binomPMF (d * n) (θ / 2) j * Fnew (j + b) =
        (∑ j ∈ Finset.range (d * n + 1) \ Wb b, binomPMF (d * n) (θ / 2) j * Fnew (j + b)) +
        ∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j * gFreeEnergy d (n + 1) (j + b) bk t s := by
      rw [← Finset.sum_sdiff hsub1]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Fnew, (Finset.mem_filter.mp hj).2, ↓reduceIte]
    have h2_split : ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s =
        (∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s) +
        ∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s := by
      rw [← Finset.sum_sdiff hsub2]
    have h3_split : ∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j *
          (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s) =
        (∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j * gFreeEnergy d (n + 1) (j + b) bk t s) -
        ∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1_split, h2_split, h3_split]
    rw [show ∀ A B C D : ℝ, (A + C) - (B + D) - (C - D) = A - B by intro A B C D; ring]
    have htail1 : ∑ j ∈ Finset.range (d * n + 1) \ Wb b, binomPMF (d * n) (θ / 2) j ≤
        2 / (n : ℝ) ^ 2 :=
      binom_window_sub_tail hd (Nat.mul_pos hd (by omega)) (by omega) hn_exp hθ0 hθ1 fun j hj =>
        ⟨(Finset.mem_sdiff.mp hj).1, htail_j b hbd j (Finset.mem_sdiff.mp hj).1
          (Finset.mem_sdiff.mp hj).2⟩
    have htail2 : ∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j ≤ 2 / (n : ℝ) ^ 2 :=
      binom_window_sub_tail hd (Nat.mul_pos hd (by omega)) (by omega) hn_exp hθ0 hθ1 fun j hj =>
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1,
          htail_j b hbd j (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
            (Finset.mem_sdiff.mp hj).2⟩
    have hA : |∑ j ∈ Finset.range (d * n + 1) \ Wb b, binomPMF (d * n) (θ / 2) j * Fnew (j + b)| ≤
        (2 / (n : ℝ) ^ 2) * (B_g * ((n + 1 : ℕ) : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j ∈ Finset.range (d * n + 1) \ Wb b,
              binomPMF (d * n) (θ / 2) j * (B_g * ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem _ j hp0 hp1)]
            refine mul_le_mul_of_nonneg_left ?_ (binomPMF_nonneg_of_mem _ j hp0 hp1)
            dsimp only [Fnew]; split_ifs with hmem
            · exact hg_new (j + b) hmem
            · rw [abs_zero]; positivity
        _ = (∑ j ∈ Finset.range (d * n + 1) \ Wb b, binomPMF (d * n) (θ / 2) j) *
              (B_g * ((n + 1 : ℕ) : ℝ)) := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right htail1 (by positivity)
    have hB : |∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j * gFreeEnergy d n j bk t s| ≤
        (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j * (B_g * (n : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem _ j hp0 hp1)]
            exact mul_le_mul_of_nonneg_left (hg_old j (Finset.mem_sdiff.mp hj).1)
              (binomPMF_nonneg_of_mem _ j hp0 hp1)
        _ = (∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j) * (B_g * (n : ℝ)) := by
            rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right htail2 (by positivity)
    have hsum_ab : (2 / (n : ℝ) ^ 2) * (B_g * ((n + 1 : ℕ) : ℝ)) +
        (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) ≤ 6 * B_g / (n : ℝ) := by
      have h3n : ((n + 1 : ℕ) : ℝ) + (n : ℝ) ≤ 3 * (n : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
      calc (2 / (n : ℝ) ^ 2) * (B_g * ((n + 1 : ℕ) : ℝ)) + (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ))
          = (2 / (n : ℝ) ^ 2) * (B_g * (((n + 1 : ℕ) : ℝ) + (n : ℝ))) := by ring
        _ ≤ (2 / (n : ℝ) ^ 2) * (B_g * (3 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3n hBg) (by positivity)
        _ = 6 * B_g / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    exact (abs_sub _ _).trans ((add_le_add hA hB).trans hsum_ab)
  rw [hsum_new, hsum_old, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b * (6 * B_g / (n : ℝ)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem d b hp0 hp1)]
        exact mul_le_mul_of_nonneg_left (hinner b hb) (binomPMF_nonneg_of_mem d b hp0 hp1)
    _ = 6 * B_g / (n : ℝ) := by rw [← Finset.sum_mul, sum_binomPMF_eq_one d (θ / 2), one_mul]

private lemma smoothed_stepC_increment_on_Wb {d n : ℕ} (hd : 1 ≤ d)
    (hn_exp : Nat.ceil (Real.exp (8 * (d : ℝ))) + 4 ≤ n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    {bk : BetheKernel Ω} {t s θ C_g C_ge B_v B_e : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCg : 0 ≤ C_g) (hCge : 0 ≤ C_ge) (hBv : 0 ≤ B_v) (hBe : 0 ≤ B_e)
    (hd_rad : (d : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2)
    (Al_clip : ℕ → ℕ → ℝ) (Ae_clip : ℕ → ℝ)
    (hAl_bd : ∀ l ≤ d, ∀ r, |Al_clip l r| ≤ B_v) (hAe_bd : ∀ r, |Ae_clip r| ≤ B_e)
    (hAl_eq : ∀ b ≤ d, ∀ j ∈ binomWindow n (d * n) θ, ∀ l ≤ d,
      Al_clip l (j + b - l) = vertexIncTerm d n (j + b - l) bk t s l)
    (hAe_eq1 : ∀ b ≤ d, ∀ j ∈ binomWindow n (d * n) θ, ∀ l ≤ d, ∀ i < l,
      Ae_clip (j + b - l + i) = edgeIncTerm d n (j + b - l + i) bk t s)
    (hAe_eq2 : ∀ b ≤ d, ∀ j ∈ binomWindow n (d * n) θ, ∀ r < b,
      Ae_clip (j + r) = edgeIncTerm d n (j + r) bk t s)
    (hvert : ∀ K ∈ binomWindow n (d * n + d) θ,
      |gFreeEnergy d (n + 1) K bk t s - gFreeEnergy d n K bk t s -
        ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          (vertexIncTerm d n (K - l) bk t s l -
            ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s)| ≤
        C_g * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))
    (hedge : ∀ b ≤ d, ∀ j ∈ binomWindow n (d * n) θ, ∀ r < b,
      |gFreeEnergy d n (j + r + 1) bk t s - gFreeEnergy d n (j + r) bk t s -
        edgeIncTerm d n (j + r) bk t s| ≤
        C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) :
    |(∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
        ∑ j ∈ (binomWindow n (d * n) θ).filter (fun j => j + b ∈ binomWindow n (d * n + d) θ),
          binomPMF (d * n) (θ / 2) j *
            (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s)) -
      (∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
        ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i))) +
            ∑ r ∈ Finset.range b, Ae_clip (j + r)))| ≤
      (C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) +
        (B_v + 2 * (d : ℝ) * B_e) * (2 / (n : ℝ) ^ 2) := by
  have hp0 : 0 ≤ θ / 2 := by linarith only [hθ0]
  have hp1 : θ / 2 ≤ 1 := by linarith only [hθ1]
  have hθ0' : 0 ≤ θ := hθ0.le
  have hθ1' : θ ≤ 1 := hθ1.le
  let W0 := binomWindow n (d * n + d) θ
  let Wn := binomWindow n (d * n) θ
  let Wb : ℕ → Finset ℕ := fun b => Wn.filter fun j => j + b ∈ W0
  let InExpr : ℕ → ℕ → ℝ := fun b j =>
    (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
      (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i))) +
      ∑ r ∈ Finset.range b, Ae_clip (j + r)
  have hIn_bd : ∀ b ≤ d, ∀ j, |InExpr b j| ≤ B_v + 2 * (d : ℝ) * B_e := fun b hbd j => by
    have h1 : |∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
        (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i))| ≤
        B_v + (d : ℝ) * B_e := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * (B_v + (d : ℝ) * B_e) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem d l hθ0' hθ1')]
            refine mul_le_mul_of_nonneg_left ?_ (binomPMF_nonneg_of_mem d l hθ0' hθ1')
            have hAi : |∑ i ∈ Finset.range l, Ae_clip (j + b - l + i)| ≤ (d : ℝ) * B_e := by
              calc _ ≤ ∑ _i ∈ Finset.range l, B_e :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hAe_bd _)
                _ = (l : ℝ) * B_e := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ (d : ℝ) * B_e := mul_le_mul_of_nonneg_right (by exact_mod_cast hld) hBe
            exact (abs_sub _ _).trans (add_le_add (hAl_bd l hld _) hAi)
        _ = B_v + (d : ℝ) * B_e := by rw [← Finset.sum_mul, sum_binomPMF_eq_one d θ, one_mul]
    have h2 : |∑ r ∈ Finset.range b, Ae_clip (j + r)| ≤ (d : ℝ) * B_e := by
      calc _ ≤ ∑ _r ∈ Finset.range b, B_e :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hAe_bd _)
        _ = (b : ℝ) * B_e := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (d : ℝ) * B_e := mul_le_mul_of_nonneg_right (by exact_mod_cast hbd) hBe
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have hpt : ∀ b ≤ d, ∀ j ∈ Wb b,
      |(gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s) - InExpr b j| ≤
        (C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    intro b hbd j hj
    rcases Finset.mem_filter.mp hj with ⟨hjn, hjb0⟩
    have hV_eq : ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i)) =
        ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          (vertexIncTerm d n (j + b - l) bk t s l -
            ∑ i ∈ Finset.range l, edgeIncTerm d n (j + b - l + i) bk t s) :=
      Finset.sum_congr rfl fun l hl => by
        have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [hAl_eq b hbd j hjn l hld]
        congr 2
        exact Finset.sum_congr rfl fun i hi => hAe_eq1 b hbd j hjn l hld i (Finset.mem_range.mp hi)
    have hE_eq : ∑ r ∈ Finset.range b, Ae_clip (j + r) =
        ∑ r ∈ Finset.range b, edgeIncTerm d n (j + r) bk t s :=
      Finset.sum_congr rfl fun r hr => hAe_eq2 b hbd j hjn r (Finset.mem_range.mp hr)
    have hv := hvert (j + b) hjb0
    have he_tele : |(gFreeEnergy d n (j + b) bk t s - gFreeEnergy d n j bk t s) -
        ∑ r ∈ Finset.range b, edgeIncTerm d n (j + r) bk t s| ≤
        (d : ℝ) * C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
      have hneg := gFreeEnergy_telescope_sub (d := d) (n := n) (j := j) (m := b)
        (bk := bk) (t := t) (s := s)
        (δ := C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))
        (fun r hr => hedge b hbd j hjn r hr)
      rw [show (gFreeEnergy d n (j + b) bk t s - gFreeEnergy d n j bk t s) -
          ∑ r ∈ Finset.range b, edgeIncTerm d n (j + r) bk t s =
          -((gFreeEnergy d n j bk t s - gFreeEnergy d n (j + b) bk t s) +
            ∑ r ∈ Finset.range b, edgeIncTerm d n (j + r) bk t s) by ring, abs_neg]
      refine hneg.trans ?_
      rw [← mul_assoc]
      have hrate_nn : 0 ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hbd) hCge) hrate_nn
    dsimp only [InExpr]; rw [hV_eq, hE_eq]
    rw [show (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s) -
        ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          (vertexIncTerm d n (j + b - l) bk t s l -
            ∑ i ∈ Finset.range l, edgeIncTerm d n (j + b - l + i) bk t s)) +
          ∑ r ∈ Finset.range b, edgeIncTerm d n (j + r) bk t s) =
        (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n (j + b) bk t s -
          ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
            (vertexIncTerm d n (j + b - l) bk t s l -
              ∑ i ∈ Finset.range l, edgeIncTerm d n (j + b - l + i) bk t s)) +
        ((gFreeEnergy d n (j + b) bk t s - gFreeEnergy d n j bk t s) -
          ∑ r ∈ Finset.range b, edgeIncTerm d n (j + r) bk t s) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hv, he_tele])
  have hinner : ∀ b ∈ Finset.range (d + 1),
      |(∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j *
          (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s)) -
        (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * InExpr b j)| ≤
        (C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) +
          (B_v + 2 * (d : ℝ) * B_e) * (2 / (n : ℝ) ^ 2) := fun b hb => by
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hsub : Wb b ⊆ Wn := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub (f := fun j => binomPMF (d * n) (θ / 2) j * InExpr b j)]
    rw [show ∀ A B C : ℝ, A - (B + C) = (A - C) - B by intro A B C; ring]
    have h1 : |(∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j *
          (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s)) -
        (∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j * InExpr b j)| ≤
        (C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hwb_le1 : ∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j ≤ 1 := by
        rw [← sum_binomPMF_eq_one (d * n) (θ / 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
          fun j _ _ => binomPMF_nonneg_of_mem _ j hp0 hp1
      calc _ ≤ ∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j *
              ((C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem _ j hp0 hp1)]
            exact mul_le_mul_of_nonneg_left (hpt b hbd j hj) (binomPMF_nonneg_of_mem _ j hp0 hp1)
        _ = (∑ j ∈ Wb b, binomPMF (d * n) (θ / 2) j) *
              ((C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) := by
            rw [Finset.sum_mul]
        _ ≤ 1 * ((C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hwb_le1 (by positivity)
        _ = _ := one_mul _
    have h2 : |∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j * InExpr b j| ≤
        (B_v + 2 * (d : ℝ) * B_e) * (2 / (n : ℝ) ^ 2) := by
      have htail : ∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j ≤ 2 / (n : ℝ) ^ 2 := by
        refine binom_window_sub_tail hd (Nat.mul_pos hd (by omega)) (by omega) hn_exp hθ0 hθ1
          fun j hj => ?_
        rcases Finset.mem_sdiff.mp hj with ⟨hjn, hjnot⟩
        have hj_rng : j ∈ Finset.range (d * n + 1) := (Finset.mem_filter.mp hjn).1
        have hjb_not : j + b ∉ W0 := fun h => hjnot (Finset.mem_filter.mpr ⟨hjn, h⟩)
        have hjb_rng : j + b ∈ Finset.range (d * n + d + 1) := by
          have := Finset.mem_range.mp hj_rng; exact Finset.mem_range.mpr (by omega)
        have hgt : Real.sqrt (n : ℝ) * Real.log (n : ℝ) <
            |((j + b : ℕ) : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2| := by
          by_contra hle; push Not at hle
          exact hjb_not (Finset.mem_filter.mpr ⟨hjb_rng, hle⟩)
        have hb_diff : |(b : ℝ) - (d : ℝ) * (θ / 2)| ≤ (d : ℝ) := by
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          have hb_le : (b : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbd
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          exact abs_le.mpr ⟨by nlinarith only [hb0, hθ1, hd_nn],
            by nlinarith only [hb_le, hθ0, hd_nn]⟩
        have hsplit : ((j + b : ℕ) : ℝ) - θ * ((d * n + d : ℕ) : ℝ) / 2 =
            ((j : ℝ) - ((d * n : ℕ) : ℝ) * (θ / 2)) + ((b : ℝ) - (d : ℝ) * (θ / 2)) := by
          push_cast; ring
        have htri := abs_add_le ((j : ℝ) - ((d * n : ℕ) : ℝ) * (θ / 2))
          ((b : ℝ) - (d : ℝ) * (θ / 2))
        rw [← hsplit] at htri
        exact ⟨hj_rng, by linarith only [hgt, htri, hb_diff, hd_rad]⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j * (B_v + 2 * (d : ℝ) * B_e) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem _ j hp0 hp1)]
            exact mul_le_mul_of_nonneg_left (hIn_bd b hbd j) (binomPMF_nonneg_of_mem _ j hp0 hp1)
        _ = (∑ j ∈ Wn \ Wb b, binomPMF (d * n) (θ / 2) j) * (B_v + 2 * (d : ℝ) * B_e) := by
            rw [Finset.sum_mul]
        _ ≤ (2 / (n : ℝ) ^ 2) * (B_v + 2 * (d : ℝ) * B_e) :=
            mul_le_mul_of_nonneg_right htail (by positivity)
        _ = _ := by ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
          ((C_g + (d : ℝ) * C_ge) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) +
            (B_v + 2 * (d : ℝ) * B_e) * (2 / (n : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem d b hp0 hp1)]
        exact mul_le_mul_of_nonneg_left (hinner b hb) (binomPMF_nonneg_of_mem d b hp0 hp1)
    _ = _ := by rw [← Finset.sum_mul, sum_binomPMF_eq_one d (θ / 2), one_mul]

private lemma smoothed_stepD_reindex_collapse {d n : ℕ}
    {θ C_reidx B_v B_e : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hCr : 0 ≤ C_reidx) (hBv : 0 ≤ B_v) (hBe : 0 ≤ B_e)
    (hjd : ∀ j ∈ binomWindow n (d * n) θ, d ≤ j)
    (Al_clip : ℕ → ℕ → ℝ) (Ae_clip : ℕ → ℝ)
    (hAl_bd : ∀ l ≤ d, ∀ r, |Al_clip l r| ≤ B_v) (hAe_bd : ∀ r, |Ae_clip r| ≤ B_e)
    (hreidx : ∀ (a c : ℕ), a ≤ 2 * d → c ≤ 2 * d → ∀ (B : ℝ), 0 ≤ B →
      ∀ (H : ℕ → ℝ), (∀ j, |H j| ≤ B) →
      |∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j + a - c) -
        ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H j| ≤
        (2 * (d : ℝ)) * C_reidx * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) :
    |(∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
        ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i))) +
            ∑ r ∈ Finset.range b, Ae_clip (j + r))) -
      ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
        ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) -
          (θ * (d : ℝ) / 2) * Ae_clip j)| ≤
      (2 * (d : ℝ)) * C_reidx * (B_v + 2 * (d : ℝ) * B_e) *
        (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  have hp0 : 0 ≤ θ / 2 := by linarith only [hθ0]
  have hp1 : θ / 2 ≤ 1 := by linarith only [hθ1]
  have hθ0' : 0 ≤ θ := hθ0.le
  have hθ1' : θ ≤ 1 := hθ1.le
  let Wn := binomWindow n (d * n) θ
  have hcollapse : ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
        ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) -
          (θ * (d : ℝ) / 2) * Ae_clip j) =
      ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
        ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (Al_clip l j - ∑ _i ∈ Finset.range l, Ae_clip j)) +
            ∑ _r ∈ Finset.range b, Ae_clip j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ b ∈ Finset.range (d + 1),
        (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
            (Al_clip l j - ∑ _i ∈ Finset.range l, Ae_clip j)) +
          ∑ _r ∈ Finset.range b, Ae_clip j =
        (∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) +
          ((b : ℝ) - (d : ℝ) * θ) * Ae_clip j := fun b _ => by
      have hsub_l : ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
            (Al_clip l j - ∑ _i ∈ Finset.range l, Ae_clip j) =
          (∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) -
            ((d : ℝ) * θ) * Ae_clip j := by
        simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        calc ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * ((l : ℝ) * Ae_clip j)
            = (∑ l ∈ Finset.range (d + 1), (l : ℝ) * binomPMF d θ l) * Ae_clip j := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ((d : ℝ) * θ) * Ae_clip j := by rw [sum_mul_binomPMF]
      rw [hsub_l, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) -
            (θ * (d : ℝ) / 2) * Ae_clip j)
        = binomPMF (d * n) (θ / 2) j *
            ((∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b) *
              (∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) +
              ((∑ b ∈ Finset.range (d + 1), (b : ℝ) * binomPMF d (θ / 2) b) -
                (∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b) * ((d : ℝ) * θ)) *
                Ae_clip j) := by
          rw [sum_binomPMF_eq_one d (θ / 2), sum_mul_binomPMF d (θ / 2)]; ring
      _ = ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
            (binomPMF (d * n) (θ / 2) j *
              ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) +
                ((b : ℝ) - (d : ℝ) * θ) * Ae_clip j)) := by
          set S_Al := ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j
          have hL : binomPMF (d * n) (θ / 2) j *
              ((∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b) * S_Al +
                ((∑ b ∈ Finset.range (d + 1), (b : ℝ) * binomPMF d (θ / 2) b) -
                  (∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b) * ((d : ℝ) * θ)) *
                  Ae_clip j) =
              (∑ b ∈ Finset.range (d + 1), binomPMF (d * n) (θ / 2) j *
                (binomPMF d (θ / 2) b * S_Al)) +
              ((∑ b ∈ Finset.range (d + 1), binomPMF (d * n) (θ / 2) j *
                  ((b : ℝ) * binomPMF d (θ / 2) b * Ae_clip j)) -
                (∑ b ∈ Finset.range (d + 1), binomPMF (d * n) (θ / 2) j *
                  (binomPMF d (θ / 2) b * ((d : ℝ) * θ) * Ae_clip j))) := by
            rw [mul_add, sub_mul, mul_sub, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
              Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          rw [hL, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
            (binomPMF (d * n) (θ / 2) j *
              ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
                  (Al_clip l j - ∑ _i ∈ Finset.range l, Ae_clip j)) +
                ∑ _r ∈ Finset.range b, Ae_clip j)) :=
          Finset.sum_congr rfl fun b hb => by rw [hinner b hb]
  rw [hcollapse, ← Finset.sum_sub_distrib]
  have hterm_b : ∀ b ∈ Finset.range (d + 1),
      |(∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i))) +
            ∑ r ∈ Finset.range b, Ae_clip (j + r))) -
        (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (Al_clip l j - ∑ _i ∈ Finset.range l, Ae_clip j)) +
            ∑ _r ∈ Finset.range b, Ae_clip j))| ≤
        (2 * (d : ℝ)) * C_reidx * (B_v + 2 * (d : ℝ) * B_e) *
          (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := fun b hb => by
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hdiff_split : (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i))) +
            ∑ r ∈ Finset.range b, Ae_clip (j + r))) -
        (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (Al_clip l j - ∑ _i ∈ Finset.range l, Ae_clip j)) +
            ∑ _r ∈ Finset.range b, Ae_clip j)) =
        (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          ((∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Al_clip l (j + b - l) -
            ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Al_clip l j) -
          ∑ i ∈ Finset.range l,
            (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip (j + b - l + i) -
              ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip j))) +
        ∑ r ∈ Finset.range b,
          (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip (j + r) -
            ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [show ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) by intro A B C D; ring]
      congr 1
      · rw [Finset.sum_comm (s := Wn), Finset.sum_comm (s := Wn), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [show ∀ A B C D : ℝ, (A - B) - (C - D) = (A - C) - (B - D) by intro A B C D; ring]
        congr 1
        · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.sum_comm (s := Wn), Finset.sum_comm (s := Wn), ← Finset.sum_sub_distrib,
            mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm (s := Wn), Finset.sum_comm (s := Wn), ← Finset.sum_sub_distrib]
    rw [hdiff_split]
    have h1 : |∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          ((∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Al_clip l (j + b - l) -
            ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Al_clip l j) -
          ∑ i ∈ Finset.range l,
            (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip (j + b - l + i) -
              ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip j))| ≤
        (2 * (d : ℝ)) * C_reidx * (B_v + (d : ℝ) * B_e) *
          (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              ((2 * (d : ℝ)) * C_reidx * (B_v + (d : ℝ) * B_e) *
                (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem d l hθ0' hθ1')]
            refine mul_le_mul_of_nonneg_left ?_ (binomPMF_nonneg_of_mem d l hθ0' hθ1')
            have hA1 := hreidx b l (by omega) (by omega) B_v hBv (Al_clip l) (hAl_bd l hld)
            have hE1 : |∑ i ∈ Finset.range l,
                (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip (j + b - l + i) -
                  ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip j)| ≤
                (d : ℝ) * ((2 * (d : ℝ)) * C_reidx * B_e *
                  (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc _ ≤ ∑ _i ∈ Finset.range l, (2 * (d : ℝ)) * C_reidx * B_e *
                      (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hil : i < l := Finset.mem_range.mp hi
                    have heq : ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip (j + b - l + i) =
                        ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip (j + (b + i) - l) :=
                      Finset.sum_congr rfl fun j hj => by
                        have := hjd j hj
                        rw [show j + b - l + i = j + (b + i) - l by omega]
                    rw [heq]
                    exact hreidx (b + i) l (by omega) (by omega) B_e hBe Ae_clip hAe_bd
                _ = (l : ℝ) * ((2 * (d : ℝ)) * C_reidx * B_e *
                      (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ _ := by
                    have hlog_nn : 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
                      by_cases h0 : n = 0
                      · simp [h0]
                      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
                          (Real.sqrt_nonneg _)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hld) (by positivity)
            exact (abs_sub _ _).trans (by linarith only [hA1, hE1])
        _ = _ := by rw [← Finset.sum_mul, sum_binomPMF_eq_one d θ, one_mul]
    have h2 : |∑ r ∈ Finset.range b,
          (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip (j + r) -
            ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * Ae_clip j)| ≤
        (d : ℝ) * ((2 * (d : ℝ)) * C_reidx * B_e *
          (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _r ∈ Finset.range b, (2 * (d : ℝ)) * C_reidx * B_e *
              (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrb : r < b := Finset.mem_range.mp hr
            simpa only [Nat.sub_zero] using hreidx r 0 (by omega) (by omega) B_e hBe Ae_clip hAe_bd
        _ = (b : ℝ) * ((2 * (d : ℝ)) * C_reidx * B_e *
              (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by
            have hlog_nn : 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
              by_cases h0 : n = 0
              · simp [h0]
              · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
                  (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbd) (by positivity)
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
          ((2 * (d : ℝ)) * C_reidx * (B_v + 2 * (d : ℝ) * B_e) *
            (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (binomPMF_nonneg_of_mem d b hp0 hp1)]
        exact mul_le_mul_of_nonneg_left (hterm_b b hb) (binomPMF_nonneg_of_mem d b hp0 hp1)
    _ = _ := by rw [← Finset.sum_mul, sum_binomPMF_eq_one d (θ / 2), one_mul]

/-- **Step 2(c) — Smoothed cavity increment** (Appendix E.3,
Eq. `eq:rsb-smoothed-cavity-increment`):
for any `d ≥ 1`, `SafeBetheKernel bk t`, and `θ ∈ (0, 1)`, there exist `C > 0` and `n₀ ≥ 4` such
that uniformly over `s ∈ [0, 1]` and `n ≥ n₀`,
`|f_{n+1} - f_n - ∑_{j ∈ ℳ_{dn}} b_{dn}(j) (∑_l Bin(d,θ)(l) A_l(n,j) - (θ d / 2) A_e(n,j))|`
`≤ C * log(n + 1)² / √n`. -/
theorem smoothed_cavity_increment {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t θ : ℝ}
    (hk : SafeBetheKernel bk t) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (n : ℕ), n₀ ≤ n →
        |smoothedFreeEnergy d (n + 1) bk t s θ - smoothedFreeEnergy d n bk t s θ -
          ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
            ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * vertexIncTerm d n j bk t s l) -
              (θ * (d : ℝ) / 2) * edgeIncTerm d n j bk t s)| ≤
          C * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  let θ₀ : ℝ := min θ (1 - θ) / 2
  have hθ₀ : 0 < θ₀ := half_pos (lt_min hθ0 (sub_pos.mpr hθ1))
  obtain ⟨B_g, hBg, hg_abs⟩ := abs_gFreeEnergy_le (d := d) hk
  obtain ⟨n₁, _, hadm⟩ := binom_window_admissible hd hθ0 hθ1
  obtain ⟨C_re, C_ge, _, hCge, n₂, _, hedge⟩ := edge_insertion_ratio_and_increment hd hk hθ₀
  obtain ⟨C_r, C_g, _, hCg, n₃, _, hvert⟩ := vertex_addition_increment hd hk hθ0 hθ1
  obtain ⟨C_reidx, hCr, n₄, _, hreidx⟩ := binom_reindex_shift_add_sub hd hθ0 hθ1
  let Mmax : ℝ := kernelMax bk t
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  let B_e : ℝ := 1 + Mmax ^ 2
  have hBe_pos : 0 < B_e := by dsimp only [B_e]; positivity
  let B_v : ℝ := 1 + Mmax ^ (2 * d)
  have hBv_pos : 0 < B_v := by dsimp only [B_v]; positivity
  let n_exp : ℕ := Nat.ceil (Real.exp (8 * (d : ℝ))) + 4
  let n_rad : ℕ := max (4 * d * d + 4) n_exp
  let N₀ : ℕ := max n₁ (max n₂ (max n₃ (max n₄ n_rad)))
  let C_tot : ℝ := 10 * B_g + (C_g + (d : ℝ) * C_ge) + 2 * (B_v + 2 * (d : ℝ) * B_e) +
    (2 * (d : ℝ)) * C_reidx * (B_v + 2 * (d : ℝ) * B_e) + 1
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  refine ⟨C_tot, hCtot_pos, N₀, by omega, fun s hs0 hs1 n hn => ?_⟩
  have hn_n1 : n₁ ≤ n := by omega
  have hn_n2 : n₂ ≤ n := by omega
  have hn_n3 : n₃ ≤ n := by omega
  have hn_n4 : n₄ ≤ n := by omega
  have hn_exp : Nat.ceil (Real.exp (8 * (d : ℝ))) + 4 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ (n : ℝ) := by
      have h2 : Real.exp 1 ≤ Real.exp (8 * (d : ℝ)) :=
        Real.exp_le_exp.mpr (by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith only [hd1])
      have h3 : Real.exp (8 * (d : ℝ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          Nat.ceil (Real.exp (8 * (d : ℝ))) ≤ n))
      exact h2.trans h3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    hlogn_ge1.trans (Real.log_le_log hn_pos (by linarith only []))
  have hd_rad : (d : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2 := by
    have h4dd : (2 * (d : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have : 4 * d * d ≤ n := by omega
      have hR : (4 : ℝ) * (d : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have h2d : 2 * (d : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (d : ℝ))]
      exact Real.sqrt_le_sqrt h4dd
    nlinarith only [h2d, hlogn_ge1]
  have hinv_le_rate : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith only [h1n])
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    calc 1 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hsq_pos hsq_le_n
      _ ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith only [hlog1]) hsq_pos.le
  have hinv2_le_rate : 1 / (n : ℝ) ^ 2 ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hle : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hn_pos (by nlinarith only [h1n])
    exact hle.trans hinv_le_rate
  have hlog_le_rate : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤
      Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hn_pos (by linarith only [])
    exact div_le_div_of_nonneg_right (h1.trans (by nlinarith only [hlog1])) hsq_pos.le
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hadm_n_shift : ∀ j ∈ binomWindow n (d * n) θ, ∀ u : ℕ, j - d ≤ u → u ≤ j + d →
      2 * (u + 1) ≤ d * n ∧ θ₀ ≤ (2 * (u : ℝ)) / ((d * n : ℕ) : ℝ) ∧
        (2 * (u : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀ ∧
        0 < partialFirstMoment d n u bk t := fun j hj u hu1 hu2 => by
    have hA := hadm n (d * n) j (d + 1) hn_n1 le_rfl (by omega) hj (by omega)
    have hlo : θ₀ ≤ (2 * (u : ℝ)) / ((d * n : ℕ) : ℝ) :=
      hA.2.2.1.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * (j - (d + 1)) ≤ 2 * u)) hdn_pos.le)
    have hhi : (2 * (u : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀ :=
      (div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * u ≤ 2 * (j + (d + 1)))) hdn_pos.le).trans hA.2.2.2
    exact ⟨by omega, hlo, hhi, (hedge s hs0 hs1 n u hn_n2 (by omega) hlo hhi).1⟩
  have hg_n1 : ∀ K ∈ binomWindow (n + 1) (d * n + d) θ,
      |gFreeEnergy d (n + 1) K bk t s| ≤ B_g * ((n + 1 : ℕ) : ℝ) := fun K hK => by
    have hK' : K ∈ binomWindow (n + 1) (d * (n + 1)) θ := by
      rwa [show d * (n + 1) = d * n + d by ring]
    have hA := hadm (n + 1) (d * (n + 1)) K 1 (by omega) le_rfl (by omega) hK' (by omega)
    have hd1_pos : (0 : ℝ) < ((d * (n + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
    have hlo : θ₀ ≤ (2 * (K : ℝ)) / ((d * (n + 1) : ℕ) : ℝ) :=
      hA.2.2.1.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * (K - 1) ≤ 2 * K)) hd1_pos.le)
    have hhi : (2 * (K : ℝ)) / ((d * (n + 1) : ℕ) : ℝ) ≤ 1 - θ₀ :=
      (div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * K ≤ 2 * (K + 1))) hd1_pos.le).trans hA.2.2.2
    have ha := (hedge s hs0 hs1 (n + 1) K (by omega) (by omega) hlo hhi).1
    exact hg_abs (n + 1) K s (by omega) hs0 hs1 ha
  have hg_n0 : ∀ K ∈ binomWindow n (d * n + d) θ,
      |gFreeEnergy d (n + 1) K bk t s| ≤ B_g * ((n + 1 : ℕ) : ℝ) := fun K hK => by
    have hrad : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
        Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
      exact mul_le_mul (Real.sqrt_le_sqrt hnle) (Real.log_le_log hn_pos hnle)
        (Real.log_nonneg hn1) (Real.sqrt_nonneg _)
    rcases Finset.mem_filter.mp hK with ⟨hr, hbd⟩
    exact hg_n1 K (Finset.mem_filter.mpr ⟨hr, hbd.trans hrad⟩)
  have hg_old : ∀ j ∈ binomWindow n (d * n) θ,
      |gFreeEnergy d n j bk t s| ≤ B_g * (n : ℝ) := fun j hj => by
    obtain ⟨h2u, _, _, ha⟩ := hadm_n_shift j hj j (by omega) (by omega)
    exact hg_abs n j s (by omega) hs0 hs1 ha
  have hStepA := smoothed_stepA_window_shrink hd hn_exp hθ0 hθ1 hBg.le hg_n1
  have hStepB := smoothed_stepB_couple_diff hd hn_exp hθ0 hθ1 hBg.le hd_rad hg_n0 hg_old
  let Al_clip : ℕ → ℕ → ℝ := fun l r =>
    if 2 * r ≤ d * n ∧ 0 < partialFirstMoment d n r bk t then vertexIncTerm d n r bk t s l else 0
  let Ae_clip : ℕ → ℝ := fun r =>
    if 2 * r ≤ d * n ∧ 0 < partialFirstMoment d n r bk t then edgeIncTerm d n r bk t s else 0
  have hAl_bd : ∀ l ≤ d, ∀ r, |Al_clip l r| ≤ B_v := fun l hld r => by
    dsimp only [Al_clip]; split_ifs with hcond
    · exact ((abs_vertexIncTerm_le hk hs0 hs1 hcond.2).trans_eq
        (by rw [← pow_mul, mul_comm])).trans
        (add_le_add le_rfl (pow_le_pow_right₀ hMmax1 (by omega)))
    · rw [abs_zero]; exact hBv_pos.le
  have hAe_bd : ∀ r, |Ae_clip r| ≤ B_e := fun r => by
    dsimp only [Ae_clip]; split_ifs with hcond
    · exact abs_edgeIncTerm_le hk hs0 hs1 hcond.2
    · rw [abs_zero]; exact hBe_pos.le
  have hjd : ∀ j ∈ binomWindow n (d * n) θ, d ≤ j := fun j hj =>
    (hadm n (d * n) j d hn_n1 le_rfl (by omega) hj (by omega)).1
  have hAl_eq_u : ∀ j ∈ binomWindow n (d * n) θ, ∀ u : ℕ, j - d ≤ u → u ≤ j + d → ∀ l,
      Al_clip l u = vertexIncTerm d n u bk t s l := fun j hj u hu1 hu2 l => by
    obtain ⟨h2u, _, _, ha⟩ := hadm_n_shift j hj u hu1 hu2
    simp only [Al_clip, ha, show 2 * u ≤ d * n by omega, and_self, ↓reduceIte]
  have hAe_eq_u : ∀ j ∈ binomWindow n (d * n) θ, ∀ u : ℕ, j - d ≤ u → u ≤ j + d →
      Ae_clip u = edgeIncTerm d n u bk t s := fun j hj u hu1 hu2 => by
    obtain ⟨h2u, _, _, ha⟩ := hadm_n_shift j hj u hu1 hu2
    simp only [Ae_clip, ha, show 2 * u ≤ d * n by omega, and_self, ↓reduceIte]
  have hStepC := smoothed_stepC_increment_on_Wb hd hn_exp hθ0 hθ1 hCg.le hCge.le hBv_pos.le
    hBe_pos.le hd_rad Al_clip Ae_clip hAl_bd hAe_bd
    (fun b hbd j hj l hld => hAl_eq_u j hj (j + b - l) (by omega) (by omega) l)
    (fun b hbd j hj l hld i hil => by
      have := hjd j hj
      exact hAe_eq_u j hj (j + b - l + i) (by omega) (by omega))
    (fun b hbd j hj r hrb => hAe_eq_u j hj (j + r) (by omega) (by omega))
    (fun K hK => (hvert s hs0 hs1 n K hn_n3 hK).2.2.2)
    (fun b hbd j hj r hrb => by
      obtain ⟨h2u, hlo, hhi, _⟩ := hadm_n_shift j hj (j + r) (by omega) (by omega)
      exact (hedge s hs0 hs1 n (j + r) hn_n2 h2u hlo hhi).2.2.2)
  have hStepD := smoothed_stepD_reindex_collapse hθ0 hθ1 hCr.le hBv_pos.le hBe_pos.le hjd
    Al_clip Ae_clip hAl_bd hAe_bd (fun a c ha hc B hB H hH => hreidx n a c hn_n4 ha hc B hB H hH)
  have htarget_eq : ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
        ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * Al_clip l j) -
          (θ * (d : ℝ) / 2) * Ae_clip j) =
      ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
        ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * vertexIncTerm d n j bk t s l) -
          (θ * (d : ℝ) / 2) * edgeIncTerm d n j bk t s) :=
    Finset.sum_congr rfl fun j hj => by
      rw [hAe_eq_u j hj j (by omega) (by omega)]
      congr 2; exact Finset.sum_congr rfl fun l _ => by rw [hAl_eq_u j hj j (by omega) (by omega) l]
  rw [htarget_eq] at hStepD
  set X0 := smoothedFreeEnergy d (n + 1) bk t s θ
  set X1 := ∑ K ∈ binomWindow n (d * n + d) θ,
    binomPMF (d * n + d) (θ / 2) K * gFreeEnergy d (n + 1) K bk t s
  set Y0 := smoothedFreeEnergy d n bk t s θ
  set S_B := ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
    ∑ j ∈ (binomWindow n (d * n) θ).filter (fun j => j + b ∈ binomWindow n (d * n + d) θ),
      binomPMF (d * n) (θ / 2) j *
        (gFreeEnergy d (n + 1) (j + b) bk t s - gFreeEnergy d n j bk t s)
  set S_C := ∑ b ∈ Finset.range (d + 1), binomPMF d (θ / 2) b *
    ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
      ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          (Al_clip l (j + b - l) - ∑ i ∈ Finset.range l, Ae_clip (j + b - l + i))) +
        ∑ r ∈ Finset.range b, Ae_clip (j + r))
  set S_D := ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
    ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * vertexIncTerm d n j bk t s l) -
      (θ * (d : ℝ) / 2) * edgeIncTerm d n j bk t s)
  have htele : X0 - Y0 - S_D = (X0 - X1) + (X1 - Y0 - S_B) + (S_B - S_C) + (S_C - S_D) := by ring
  have htri : |X0 - Y0 - S_D| ≤ |X0 - X1| + |X1 - Y0 - S_B| + |S_B - S_C| + |S_C - S_D| := by
    rw [htele]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  set rate := Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)
  have hA' : 4 * B_g / (n : ℝ) ≤ 4 * B_g * rate := by
    rw [show 4 * B_g / (n : ℝ) = 4 * B_g * (1 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hinv_le_rate (by positivity)
  have hB' : 6 * B_g / (n : ℝ) ≤ 6 * B_g * rate := by
    rw [show 6 * B_g / (n : ℝ) = 6 * B_g * (1 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hinv_le_rate (by positivity)
  have hC2' : (B_v + 2 * (d : ℝ) * B_e) * (2 / (n : ℝ) ^ 2) ≤
      2 * (B_v + 2 * (d : ℝ) * B_e) * rate := by
    rw [show (B_v + 2 * (d : ℝ) * B_e) * (2 / (n : ℝ) ^ 2) =
      2 * (B_v + 2 * (d : ℝ) * B_e) * (1 / (n : ℝ) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hinv2_le_rate (by positivity)
  have hD' : (2 * (d : ℝ)) * C_reidx * (B_v + 2 * (d : ℝ) * B_e) *
      (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
      (2 * (d : ℝ)) * C_reidx * (B_v + 2 * (d : ℝ) * B_e) * rate :=
    mul_le_mul_of_nonneg_left hlog_le_rate (by positivity)
  have hrate_nn : 0 ≤ rate := by dsimp only [rate]; positivity
  have hsum_coeff : (4 * B_g + 6 * B_g + (C_g + (d : ℝ) * C_ge) + 2 * (B_v + 2 * (d : ℝ) * B_e) +
      (2 * (d : ℝ)) * C_reidx * (B_v + 2 * (d : ℝ) * B_e)) * rate ≤ C_tot * rate := by
    refine mul_le_mul_of_nonneg_right ?_ hrate_nn
    dsimp only [C_tot]; linarith only []
  linarith only [htri, hStepA, hStepB, hStepC, hStepD, hA', hB', hC2', hD', hsum_coeff]

end SmoothedCavityIncrement

end Papers.arxiv_2610_40510
