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


public import Papers.arxiv_2611_05981.TreeGibbsRoot

/-!
# Finite sums for fixed trees and weights

For fixed trees and weights in `(0,1)` the pair laws have finite support. We write averages over
independent subtrees as finite sums, and compute the average acceptance weight.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak MeasureTheory Measure ProbabilityTheory Ordinary Pinning
  LocalLaw
open scoped NNReal ENNReal

variable {d N n : ℕ} {r : ℕ} {A X : Type}

theorem pi_finite [MeasurableSpace X] (m : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (m i)] (B : Fin n → Finset A) {c : Fin n → A → ℝ}
    (hc : ∀ i a, 0 ≤ c i a) (v : Fin n → A → X)
    (h : ∀ i, m i = ∑ a ∈ B i, ENNReal.ofReal (c i a) • dirac (v i a)) :
    Measure.pi m = ∑ T ∈ Fintype.piFinset B,
      ENNReal.ofReal (∏ i, c i (T i)) • dirac fun i ↦ v i (T i) := by
  classical
  refine pi_eq fun s hs ↦ ?_
  have hm (i) : m i (s i) = ∑ a ∈ B i, ENNReal.ofReal (c i a) * (s i).indicator 1 (v i a) := by
    rw [h i, sum_apply]
    exact sum_congr rfl fun a _ ↦ by rw [smul_apply, dirac_apply' _ (hs i), smul_eq_mul]
  simp only [hm, prod_univ_sum, sum_apply]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [smul_apply, dirac_apply' _ (.univ_pi hs), smul_eq_mul, prod_mul_distrib,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hc i _]
  congr 1
  by_cases hT : ∀ i, v i (T i) ∈ s i
  · rw [Set.indicator_of_mem (by simpa using hT), prod_eq_one fun i _ ↦ by simp [hT i]]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp hT
    have hn : (fun i ↦ v i (T i)) ∉ Set.pi Set.univ s := fun h ↦ hi (h i (Set.mem_univ i))
    rw [Set.indicator_of_notMem hn, prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)]

theorem sum_lintegral [MeasurableSpace X] [MeasurableSingletonClass X] (S : Finset A)
    {c : A → ℝ} (hc : ∀ a, 0 ≤ c a) (v : A → X) {H : X → ℝ} (hH : ∀ x, 0 ≤ H x) :
    ∫⁻ x, ENNReal.ofReal (H x) ∂(∑ a ∈ S, ENNReal.ofReal (c a) • dirac (v a)) =
      ENNReal.ofReal (∑ a ∈ S, c a * H (v a)) := by
  rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hc a) (hH _)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (hc a)]

/-- Normalised weight of a set of true vertices. -/
@[expose] def share (r : ℕ) (s : Weighted d) (T : Finset (Node d)) :=
  dens s.1 s.2 r T / total s.1 s.2 r (whole s.1 r)

theorem share_nonneg (s : Weighted d) (T : Finset (Node d)) : 0 ≤ share r s T :=
  div_nonneg (dens_nonneg _ _ _ _) (total_nonneg _ _ _ _)

theorem kids_sum {t : Fin n → Weighted d} (ht : ∀ i, partition (t i).1 (t i).2 r ≠ 0)
    {H : (Fin n → Observation) → ℝ} (hH : ∀ o, 0 ≤ H o) :
    ∫⁻ o, ENNReal.ofReal (H o) ∂kids r t =
      ENNReal.ofReal (∑ T ∈ Fintype.piFinset fun i ↦ whole (t i).1 r,
        (∏ i, share r (t i) (T i)) * H fun i ↦ look (t i).1 (t i).2 r (T i)) := by
  rw [kids, pi_finite _ (fun i ↦ whole (t i).1 r) (fun i ↦ share_nonneg (r := r) (t i))
    (fun i ↦ look (t i).1 (t i).2 r) fun i ↦ given_sum (ht i)]
  exact sum_lintegral (Fintype.piFinset fun i ↦ whole (t i).1 r)
    (c := fun T ↦ ∏ i, share r (t i) (T i))
    (fun T ↦ prod_nonneg fun i _ ↦ share_nonneg (t i) (T i))
    (fun T i ↦ look (t i).1 (t i).2 r (T i)) hH

/-- One step of the recursion for a fixed tree and fixed weights in `(0,1)`. -/
theorem given_step (hd : 0 < d) {ω : Marked d} {p : Node d → BitProb}
    (hp : ∀ v, (p v : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {f : Observation → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(pairGiven ω p (r + 1) : Measure Observation) =
      ∫⁻ o, ENNReal.ofReal (mass post (o, signsAt ω) / mass pre (o, signsAt ω) *
        f (output (o, signsAt ω))) ∂kids r fun i ↦ (below ω i, below p i) := by
  have hz (i : Fin ((ω []).1 * d)) : partition (below ω i) (below p i) r ≠ 0 :=
    (partition_pos hd _ _ (fun v ↦ hp _) r).ne'
  have hl := sum_lintegral (whole ω (r + 1)) (share_nonneg (r := r + 1) (ω, p))
    (look ω p (r + 1)) hf
  refine (congrArg (fun m ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂m)
    (given_sum (partition_pos hd ω p hp _).ne')).trans (hl.trans ?_)
  rw [kids_sum (n := (ω []).1 * d)
    (t := fun i ↦ (below ω i, below p i)) hz fun o ↦ mul_nonneg (div_nonneg
      (mass_nonneg (fun z ↦ z.2.property) _) (mass_nonneg (fun z ↦ z.1.property) _)) (hf _)]
  exact congrArg ENNReal.ofReal (reweight hd hp f)

section Average

theorem weight_bits {u : Fin (N * d) → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin N → Signs d) (b : Bool) [∀ c : Fin (N * d) → Bool, Decidable (accepts s b c)] :
    weight b (rows N d ℝ u) s =
      ∑ c : Fin (N * d) → Bool, (if accepts s b c then 1 else 0) * ∏ i, signed (u i) (c i) := by
  rw [← accept_bits hu, CoreLaw.Dist.pr, sum_filter]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [independentBits, CoreLaw.draw, coin_wt (hu _)]
  split <;> simp

/-- The acceptance weight is affine in every child probability. -/
theorem weight_average (B : Fin (N * d) → Finset A) {w u : Fin (N * d) → A → ℝ}
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a ∈ B i, w i a = 1)
    (hu : ∀ i a, u i a ∈ Set.Icc (0 : ℝ) 1) (s : Fin N → Signs d) (b : Bool) :
    ∑ T ∈ Fintype.piFinset B, (∏ i, w i (T i)) * weight b (rows N d ℝ fun i ↦ u i (T i)) s =
      weight b (rows N d ℝ fun i ↦ ∑ a ∈ B i, w i a * u i a) s := by
  classical
  have hm (i) : ∑ a ∈ B i, w i a * u i a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sum_nonneg fun a _ ↦ mul_nonneg (hw i a) (hu i a).1, ?_⟩
    exact (sum_le_sum fun a _ ↦ mul_le_of_le_one_right (hw i a) (hu i a).2).trans_eq (h1 i)
  have hs (i) (c : Bool) : ∑ a ∈ B i, w i a * signed (u i a) c =
      signed (∑ a ∈ B i, w i a * u i a) c := by
    cases c with
    | true => simp [signed]
    | false => simp [signed, mul_sub, sum_sub_distrib, h1]
  rw [weight_bits hm]
  simp only [weight_bits fun i ↦ hu i _, mul_sum, ← hs]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_mul_distrib]
  ring

theorem share_total {s : Weighted d} (h : partition s.1 s.2 r ≠ 0) :
    ∑ T ∈ whole s.1 r, share r s T = 1 := by
  have h' : total s.1 s.2 r (whole s.1 r) ≠ 0 := by rwa [← partition_total]
  simp only [share, ← sum_div]
  exact div_self h'

/-- The conditional root probability averages to the root marginal. -/
theorem share_average (s : Weighted d) :
    ∑ T ∈ whole s.1 r, share r s T * post (look s.1 s.2 r T) =
      quot s.1 s.2 r (whole s.1 r) := by
  classical
  have hn (Y : Finset (Node d)) : (∑ T ∈ fiber s.1 r Y, dens s.1 s.2 r T) *
      quot s.1 s.2 r (fiber s.1 r Y) = ∑ T ∈ fiber s.1 r Y with [] ∈ T, dens s.1 s.2 r T := by
    rcases (total_nonneg s.1 s.2 r (fiber s.1 r Y)).eq_or_lt with h | h
    · have hz := (sum_eq_zero_iff_of_nonneg fun T _ ↦ dens_nonneg s.1 s.2 r T).mp h.symm
      rw [sum_eq_zero hz, zero_mul, sum_eq_zero fun T hT ↦ hz T (mem_filter.mp hT).1]
    · exact mul_div_cancel₀ _ h.ne'
  have he : ∑ T ∈ whole s.1 r, dens s.1 s.2 r T *
      quot s.1 s.2 r (fiber s.1 r (edge s.1 r T)) =
        ∑ T ∈ whole s.1 r with [] ∈ T, dens s.1 s.2 r T := by
    have hm : ∀ T ∈ whole s.1 r, edge s.1 r T ∈ (whole s.1 r).image (edge s.1 r) :=
      fun _ ↦ mem_image_of_mem _
    rw [← sum_fiberwise_of_maps_to hm, sum_filter, ← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun Y _ ↦ ?_
    rw [← sum_filter]
    refine Eq.trans ?_ (hn Y)
    rw [sum_mul]
    exact sum_congr rfl fun T hT ↦ by rw [(mem_filter.mp hT).2]
  rw [quot, ← he, sum_div]
  refine sum_congr rfl fun T _ ↦ ?_
  change dens s.1 s.2 r T / _ * quot s.1 s.2 r (fiber s.1 r (edge s.1 r T)) = _
  ring

/-- Averaging the boundary observations leaves the acceptance weight of the marginals. -/
theorem mass_average {t : Fin (N * d) → Weighted d}
    (ht : ∀ i, partition (t i).1 (t i).2 r ≠ 0) (s : Fin N → Signs d) :
    ∑ T ∈ Fintype.piFinset fun i ↦ whole (t i).1 r, (∏ i, share r (t i) (T i)) *
        mass post ((fun i ↦ look (t i).1 (t i).2 r (T i), s) : Star Observation d N) =
      normalizer (rows N d ℝ fun i ↦ quot (t i).1 (t i).2 r (whole (t i).1 r)) s := by
  have h (b : Bool) := weight_average (fun i ↦ whole (t i).1 r)
    (fun i ↦ share_nonneg (r := r) (t i)) (fun i ↦ share_total (ht i))
    (u := fun i T ↦ post (look (t i).1 (t i).2 r T)) (fun i T ↦ (look _ _ _ _).2.property) s b
  simp only [share_average] at h
  rw [normalizer, ← h, ← h, ← sum_add_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← mul_add]
  rfl

end Average

end

end

end Papers.arxiv_2611_05981.TreeGibbs
