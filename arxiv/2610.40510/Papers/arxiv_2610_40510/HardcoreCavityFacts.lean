module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph
public import Papers.arxiv_2610_40510.HardcoreCavitySurgery
public import Papers.arxiv_2610_40510.HardcoreCavityCoupling
public import Papers.arxiv_2610_40510.HardcoreCavitySwitch
public import Papers.arxiv_2610_40510.HardcoreCavityMarginals
public import Papers.arxiv_2610_40510.HardcoreCavityFactorization
public import Papers.arxiv_2610_40510.HardcoreCavityRoot

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardcore Cavity Fact 4.10 (BP Fixed-Point L² Approximation)

Formalizes **Fact 4.10** (`fact:fixed-point`, `hc_cavity_bp_fixed_point_L2`) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

section CavityFact410

/-- **Fact 4.10 (`fact:fixed-point`)**: for every bounded Lipschitz `h : ℝ → ℝ` on `ℐ_λ`,
`𝔼_{G ∼ 𝒢_{n,d}}[(∫ h dη_G - ∫ h d(T η_G))²] → 0`. -/
theorem hc_cavity_bp_fixed_point_L2 {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    {h : ℝ → ℝ}
    (hh_bd : ∀ x ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re, |h x| ≤ M)
    (hh_lip : ∀ x ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
      ∀ y ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re, |h x - h y| ≤ L * |x - y|) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ =>
        ∫ G, (hcMsgAvg d G lam h -
          hcMsgProdAvg (d - 1) d G lam (fun q => h (hcBPMap d lam q))) ^ 2 ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  let i0 : Fin d := ⟨0, by omega⟩
  let hT : (Fin (d - 1) → ℝ) → ℝ := fun q => h (hcBPMap d lam q)
  have hBP_mem : ∀ q : Fin (d - 1) → ℝ, (∀ j, q j ∈ hcMsgInterval d lam) →
      hcBPMap d lam q ∈ hcMsgInterval d lam := fun q hq => by
    -- Direct proof using `1 / (1 + lam) ≤ 1 - q j ≤ 1`.
    set P := ∏ j : Fin (d - 1), (1 - q j)
    have h1q : ∀ j, 1 / (1 + lam) ≤ 1 - q j ∧ 1 - q j ≤ 1 := fun j => by
      have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
      exact ⟨by linarith [(hq j).2], by linarith [le_trans (by positivity) (hq j).1]⟩
    have hP_lo : 1 / (1 + lam) ^ (d - 1) ≤ P := by
      calc 1 / (1 + lam) ^ (d - 1) = ∏ _j : Fin (d - 1), (1 / (1 + lam)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
        _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => (h1q j).1
    have hP_hi : P ≤ 1 := (Finset.prod_le_prod₀ (fun j _ => le_trans (by positivity) (h1q j).1)
      fun j _ => (h1q j).2).trans_eq Finset.prod_const_one
    have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_lo
    constructor
    · dsimp only [hcBPMap]
      rw [div_le_div_iff₀ (pow_pos h1lam d) (by positivity)]
      have hpow : (1 + lam) ^ d = (1 + lam) * (1 + lam) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have h3 : 1 ≤ (1 + lam) ^ (d - 1) * P := by
        have := mul_le_mul_of_nonneg_left hP_lo (pow_pos h1lam (d - 1)).le
        rwa [mul_one_div_cancel (pow_pos h1lam (d - 1)).ne'] at this
      have h1 : lam * (1 + lam * P) ≤ lam * (1 + lam) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlam.le
      calc lam * (1 + lam * P) ≤ lam * (1 + lam) := h1
        _ = lam * (1 + lam) * 1 := (mul_one _).symm
        _ ≤ lam * (1 + lam) * ((1 + lam) ^ (d - 1) * P) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = lam * P * (1 + lam) ^ d := by rw [hpow]; ring
    · dsimp only [hcBPMap]
      rw [div_le_div_iff₀ (by positivity) h1lam]; nlinarith
  have hhT_bd : ∀ q : Fin (d - 1) → ℝ, (∀ j, q j ∈ hcMsgInterval d lam) → |hT q| ≤ M :=
    fun q hq => hh_bd _ (hBP_mem q hq)
  have hhT_lip : ∀ (q : Fin (d - 1) → ℝ) (j : Fin (d - 1)) (x y : ℝ),
      (∀ l, q l ∈ hcMsgInterval d lam) → x ∈ hcMsgInterval d lam → y ∈ hcMsgInterval d lam →
      |hT (Function.update q j x) - hT (Function.update q j y)| ≤ (L * lam) * |x - y| :=
    fun q j x y hq hx hy => by
      have hqx : ∀ l, Function.update q j x l ∈ hcMsgInterval d lam := fun l => by
        by_cases hl : l = j
        · subst hl; simpa using hx
        · simpa [hl] using hq l
      have hqy : ∀ l, Function.update q j y l ∈ hcMsgInterval d lam := fun l => by
        by_cases hl : l = j
        · subst hl; simpa using hy
        · simpa [hl] using hq l
      have h1 : |hcBPMap d lam (Function.update q j x) -
          hcBPMap d lam (Function.update q j y)| ≤ lam * |x - y| := by
        have hmem_bd : ∀ z ∈ hcMsgInterval d lam, 0 ≤ 1 - z ∧ 1 - z ≤ 1 := fun z hz => by
          have h1 : lam / (1 + lam) ≤ 1 := (div_le_one h1lam).mpr (by linarith)
          exact ⟨by linarith [hz.2], by linarith [le_trans (by positivity) hz.1]⟩
        set Px := ∏ l : Fin (d - 1), (1 - Function.update q j x l)
        set Py := ∏ l : Fin (d - 1), (1 - Function.update q j y l)
        have hPx_nn : 0 ≤ Px := Finset.prod_nonneg fun l _ => (hmem_bd _ (hqx l)).1
        have hPy_nn : 0 ≤ Py := Finset.prod_nonneg fun l _ => (hmem_bd _ (hqy l)).1
        have hlip1 : |lam * Px / (1 + lam * Px) - lam * Py / (1 + lam * Py)| ≤ lam * |Px - Py| := by
          have hdiff : lam * Px / (1 + lam * Px) - lam * Py / (1 + lam * Py) =
              lam * (Px - Py) / ((1 + lam * Px) * (1 + lam * Py)) := by
            field_simp [(show 0 < 1 + lam * Px by nlinarith).ne',
              (show 0 < 1 + lam * Py by nlinarith).ne']; ring
          rw [hdiff, abs_div, abs_mul, abs_of_pos hlam,
            abs_of_pos (mul_pos (show 0 < 1 + lam * Px by nlinarith)
              (show 0 < 1 + lam * Py by nlinarith))]
          exact div_le_self (mul_nonneg hlam.le (abs_nonneg _))
            (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith))
        have hP_diff : |Px - Py| ≤ |x - y| := by
          have hsplit : ∀ z : ℝ, (∏ l : Fin (d - 1), (1 - Function.update q j z l)) =
              (1 - z) * ∏ l ∈ Finset.univ.erase j, (1 - q l) := fun z => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [Function.update_self]
            congr 1; exact Finset.prod_congr rfl fun l hl => by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
          dsimp only [Px, Py]; rw [hsplit x, hsplit y, ← sub_mul, abs_mul,
            show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
          have hrest_nn : 0 ≤ ∏ l ∈ Finset.univ.erase j, (1 - q l) :=
            Finset.prod_nonneg fun l _ => (hmem_bd _ (hq l)).1
          have hrest_le : ∏ l ∈ Finset.univ.erase j, (1 - q l) ≤ 1 :=
            (Finset.prod_le_prod₀ (fun l _ => (hmem_bd _ (hq l)).1)
              fun l _ => (hmem_bd _ (hq l)).2).trans_eq Finset.prod_const_one
          rw [abs_of_nonneg hrest_nn]
          exact (mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)).trans_eq (mul_one _)
        exact hlip1.trans (mul_le_mul_of_nonneg_left hP_diff hlam.le)
      exact (hh_lip _ (hBP_mem _ hqx) _ (hBP_mem _ hqy)).trans
        ((mul_le_mul_of_nonneg_left h1 hL).trans_eq (by ring))
  -- Helper bounds on `hcMsgAvg` and `hcMsgProdAvg (d - 1)` on regular graphs.
  have havg_bd : ∀ {m : ℕ} (hm : 1 ≤ m) (H : SimpleGraph (Fin m)), H ∈ regGraphs d m →
      |hcMsgAvg d H lam h| ≤ M ∧ |hcMsgProdAvg (d - 1) d H lam hT| ≤ M := fun {m} hm H hH => by
    have hdegH : ∀ u : Fin m, (H.neighborFinset u).card ≤ d := fun u =>
      le_of_eq (mem_regGraphs_iff_card.mp hH u)
    have hdm_pos : (0 : ℝ) < (d : ℝ) * (m : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hm)
    constructor
    · dsimp only [hcMsgAvg]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hdm_pos)]
      calc _ ≤ (1 / ((d : ℝ) * (m : ℝ))) * ∑ _p ∈ dirEdges H, M :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun p hp => hh_bd _
                (hcMsg_mem_interval H hdegH hlam (Finset.mem_filter.mp hp).2))) (by positivity)
        _ = M := by
            rw [Finset.sum_const, card_dirEdges_eq hH, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc,
              one_div_mul_cancel hdm_pos.ne', one_mul]
    · dsimp only [hcMsgProdAvg]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hdm_pos (d - 1)))]
      calc _ ≤ (1 / (((d : ℝ) * (m : ℝ)) ^ (d - 1))) *
            ∑ _e ∈ Fintype.piFinset (fun _ : Fin (d - 1) => dirEdges H), M :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e he => hhT_bd _ fun j => hcMsg_mem_interval H hdegH hlam
                (Finset.mem_filter.mp (Fintype.mem_piFinset.mp he j)).2)) (by positivity)
        _ = M := by
            rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, card_dirEdges_eq hH, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
              ← mul_assoc, one_div_mul_cancel (pow_pos hdm_pos (d - 1)).ne', one_mul]
  obtain ⟨K_c, hKc_pos, hcomp⟩ := cavity_increment_comparison hd
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hmsg_ap := hc_root_msg_approx hd hα hα2 hrs
  have hstab1 := hc_cavity_switch_msg_stability hd hα hα2 hrs hM hL hh_bd hh_lip
  have hstabT := hc_cavity_switch_prod_msg_stability (d - 1) hd hα hα2 hrs hM (by positivity)
    hhT_bd hhT_lip
  let D_fn {m : ℕ} (H : SimpleGraph (Fin m)) : ℝ :=
    hcMsgAvg d H lam h - hcMsgProdAvg (d - 1) d H lam hT
  let D_nb : ℕ := 1 + d + d ^ 2 + d ^ 3
  have hlim : Tendsto (fun n : ℕ =>
      (4 * (D_nb : ℝ) * M ^ 2 + 8 * K_c * M ^ 2) / (n : ℝ) +
      (2 * M * L) * (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
        |hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0))) -
          hcBPMap d lam (fun j : Fin (d - 1) =>
            hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩) (C ⟨j.1 + 1, by omega⟩))|)
        else 0) +
      (2 * M) * (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
        |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ B C) lam h|) else 0) +
      (4 * M) * (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
        |hcMsgProdAvg (d - 1) d G lam hT -
          hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT|) else 0))
      (admissibleFilter d) (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (4 * (D_nb : ℝ) * M ^ 2 + 8 * K_c * M ^ 2) / (n : ℝ))
        (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (4 * (D_nb : ℝ) * M ^ 2 + 8 * K_c * M ^ 2)).mono_left
        (inf_le_left : admissibleFilter d ≤ Filter.atTop)
    have hb := hmsg_ap.const_mul (2 * M * L)
    rw [mul_zero] at hb
    have hc := hstab1.const_mul (2 * M)
    rw [mul_zero] at hc
    have hd_t := hstabT.const_mul (4 * M)
    rw [mul_zero] at hd_t
    simpa only [add_zero] using ((ha.add hb).add hc).add hd_t
  refine squeeze_zero' ?_ ?_ hlim
  · obtain ⟨_, _, hne_ev⟩ := cavity_marginal_rn_bound hd
    have hge2 : ∀ᶠ n : ℕ in admissibleFilter d, 2 ≤ n :=
      (inf_le_left : admissibleFilter d ≤ Filter.atTop)
        (Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩)
    filter_upwards [hne_ev, hge2] with n hmrn hn
    rw [integral_rrgMeasure_eq_avg (hmrn hn).1]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hbig : ∀ᶠ n : ℕ in admissibleFilter d, max 4 (2 * (1 + d + d ^ 2 + d ^ 3)) ≤ n :=
      (inf_le_left : admissibleFilter d ≤ Filter.atTop)
        (Filter.eventually_atTop.mpr ⟨max 4 (2 * (1 + d + d ^ 2 + d ^ 3)), fun _ h => h⟩)
    filter_upwards [hcomp, hmrn_ev, hbig] with n hcomp_n hmrn hn_big
    have hn : 2 ≤ n := by omega
    simp only [hn, ↓reduceDIte]
    rcases hcomp_n hn with ⟨hK_supp, hK_mass, hK_rn⟩
    rcases hmrn hn with ⟨hne, hne2, hvp, _, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hD_bd : ∀ {m : ℕ} (hm : 1 ≤ m) (H : SimpleGraph (Fin m)),
        H ∈ regGraphs d m → |D_fn H| ≤ 2 * M := fun hm H hH =>
      (abs_sub _ _).trans (by linarith [(havg_bd hm H hH).1, (havg_bd hm H hH).2])
    -- Split `𝔼_G[D_fn(G)²] = 𝔼_G[D_fn(G) * hcMsgAvg G] - 𝔼_G[D_fn(G) * hcMsgProdAvg (d-1) G]`.
    have hsq_split : ∫ G, (D_fn G) ^ 2 ∂rrgMeasure d n =
        (∫ G, D_fn G * hcMsgAvg d G lam h ∂rrgMeasure d n) -
        (∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n) := by
      rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne,
        integral_rrgMeasure_eq_avg hne, ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun G _ => by dsimp only [D_fn]; ring)
    rw [show (∫ G, (hcMsgAvg d G lam h -
        hcMsgProdAvg (d - 1) d G lam (fun q => h (hcBPMap d lam q)))
        ^ 2 ∂rrgMeasure d n) = ∫ G, (D_fn G) ^ 2 ∂rrgMeasure d n from rfl, hsq_split]
    -- Step 1: `𝔼_G[D_fn G * hcMsgAvg G]` vs `𝔼_{𝕄_n}[D_fn G * h(m_{a → b_0, G})]`.
    let g1 : SimpleGraph (Fin n) → Fin n → Fin n → ℝ := fun G u _ =>
      if G ∈ regGraphs d n then
        D_fn G * ((1 / (d : ℝ)) * ∑ w ∈ G.neighborFinset u, h (hcMsg G lam u w)) else 0
    have hg1_bd : ∀ G u v, |g1 G u v| ≤ 2 * M ^ 2 := fun G u _ => by
      dsimp only [g1]; split_ifs with hG
      · have hdegG : ∀ v : Fin n, (G.neighborFinset v).card ≤ d := fun v =>
          le_of_eq (mem_regGraphs_iff_card.mp hG v)
        have hhd : |(1 / (d : ℝ)) * ∑ w ∈ G.neighborFinset u, h (hcMsg G lam u w)| ≤ M := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < d)))]
          calc _ ≤ (1 / (d : ℝ)) * ∑ _w ∈ G.neighborFinset u, M :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun w hw => hh_bd _
                    (hcMsg_mem_interval G hdegG hlam ((G.mem_neighborFinset u w).mp hw))))
                  (by positivity)
            _ = M := by
                rw [Finset.sum_const, mem_regGraphs_iff_card.mp hG u, nsmul_eq_mul, ← mul_assoc,
                  one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega : d ≠ 0)), one_mul]
        rw [abs_mul]
        calc |D_fn G| * |_| ≤ (2 * M) * M :=
              mul_le_mul (hD_bd (by omega) G hG) hhd (abs_nonneg _) (by positivity)
          _ = 2 * M ^ 2 := by ring
      · rw [abs_zero]; positivity
    have h1 : |(∫ G, D_fn G * hcMsgAvg d G lam h ∂rrgMeasure d n) -
        cavityCoupledExpect (d := d) hn (fun G τ B _ =>
          D_fn G * h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0)))))| ≤
        4 * (D_nb : ℝ) * M ^ 2 / (n : ℝ) := by
      have hrp := cavityCoupledExpect_root_pair_diff (d := d) hn hne (by omega)
        (by positivity : 0 ≤ 2 * M ^ 2) hg1_bd
      have hL : cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
          g1 G (τ (cavRoot1 hn)) (τ (cavRoot2 hn))) =
          cavityCoupledExpect (d := d) hn (fun G τ B _ =>
            D_fn G * h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0))))) := by
        simp only [cavityCoupledExpect]
        refine congrArg _ (Finset.sum_congr rfl fun G hG =>
          congrArg _ (Finset.sum_congr rfl fun τ hτ => ?_))
        have havg := avg_validBC_fst hn (by omega : 1 ≤ d) hG hτ i0
          (fun w => h (hcMsg G lam (τ (cavRoot1 hn)) w))
        have hconst : (1 / ((d.factorial : ℝ) ^ 2)) * ∑ _p ∈ validBC (d := d) hn G τ,
            g1 G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) =
            g1 G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) := by
          rw [Finset.sum_const, card_validBC_eq hn hG hτ, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
            one_div_mul_cancel (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))),
            one_mul]
        rw [hconst, ← Finset.mul_sum, ← mul_assoc, mul_comm (1 / ((d.factorial : ℝ) ^ 2)),
          mul_assoc, havg]
        dsimp only [g1]; simp only [hG, ↓reduceIte]
      have hR : ∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, g1 G u v ∂rrgMeasure d n =
          ∫ G, D_fn G * hcMsgAvg d G lam h ∂rrgMeasure d n := by
        rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne]
        refine congrArg _ (Finset.sum_congr rfl fun G hG => ?_)
        dsimp only [g1, hcMsgAvg]; simp only [hG, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        have hdir : ∑ p ∈ dirEdges G, h (hcMsg G lam p.1 p.2) =
            ∑ u : Fin n, ∑ w ∈ G.neighborFinset u, h (hcMsg G lam u w) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := dirEdges G) (t := Finset.univ)
            (g := Prod.fst) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun u _ => ?_
          exact Finset.sum_nbij Prod.snd
            (fun p hp => (G.mem_neighborFinset u p.2).mpr (by
              have h1 := Finset.mem_filter.mp hp
              rw [← h1.2]; exact (Finset.mem_filter.mp h1.1).2))
            (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext
              ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq)
            (fun w hw => ⟨(u, w), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset u w).mp hw⟩, rfl⟩,
              rfl⟩)
            (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [hdir]; field_simp [hn_pos.ne', (Nat.cast_pos.mpr (by omega : 0 < d)).ne']
      rw [hL, hR, abs_sub_comm] at hrp
      exact hrp.trans_eq (by dsimp only [D_nb]; ring)
    -- Step 2: `𝔼_{𝕄_n}[D_fn G * h(m_{a→b_0, G})]` vs `𝔼_{𝕄_n}[D_fn G' * h(𝒯(Q_1..Q_{d-1}))]`.
    have h2 : |cavityCoupledExpect (d := d) hn (fun G τ B _ =>
          D_fn G * h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0))))) -
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          D_fn (cavityGraph G τ B C) *
            h (hcBPMap d lam (fun j : Fin (d - 1) =>
              hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩)
                (C ⟨j.1 + 1, by omega⟩))))| ≤
        (2 * M * L) * cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0))) -
            hcBPMap d lam (fun j : Fin (d - 1) =>
              hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩) (C ⟨j.1 + 1, by omega⟩))|) +
        M * cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ B C) lam h|) +
        M * cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsgProdAvg (d - 1) d G lam hT -
            hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT|) := by
      rw [← cavityCoupledExpect_sub]
      refine (abs_cavityCoupledExpect_le hn _).trans ?_
      have hpt2 : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
          |D_fn G * h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (p.1 i0)))) -
            D_fn (cavityGraph G τ p.1 p.2) *
              h (hcBPMap d lam (fun j : Fin (d - 1) =>
                hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 ⟨j.1 + 1, by omega⟩)
                  (p.2 ⟨j.1 + 1, by omega⟩)))| ≤
          (2 * M * L) * |hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (p.1 i0))) -
              hcBPMap d lam (fun j : Fin (d - 1) =>
                hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 ⟨j.1 + 1, by omega⟩)
                  (p.2 ⟨j.1 + 1, by omega⟩))| +
          M * |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ p.1 p.2) lam h| +
          M * |hcMsgProdAvg (d - 1) d G lam hT -
              hcMsgProdAvg (d - 1) d (cavityGraph G τ p.1 p.2) lam hT| := by
        intro G hG τ hτ p hp
        set G' := cavityGraph G τ p.1 p.2
        have hM_v := isCavityMarked_of_valid hn hG hτ hp
        have hdegG : ∀ v : Fin n, (G.neighborFinset v).card ≤ d := fun v =>
          le_of_eq (mem_regGraphs_iff_card.mp hG v)
        have hdegG' : ∀ u : Fin (n - 2), (G'.neighborFinset u).card ≤ d := fun u =>
          le_of_eq (mem_regGraphs_iff_card.mp (mem_regGraphs.mpr hM_v.1) u)
        have hmG : hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (p.1 i0))) ∈ hcMsgInterval d lam :=
          hcMsg_mem_interval G hdegG hlam
            (((Finset.mem_filter.mp hp).2.2.1 (p.1 i0)).mpr ⟨i0, rfl⟩)
        have hmT : hcBPMap d lam (fun j : Fin (d - 1) =>
            hcMsg G' lam (p.1 ⟨j.1 + 1, by omega⟩) (p.2 ⟨j.1 + 1, by omega⟩)) ∈
            hcMsgInterval d lam :=
          hBP_mem _ fun j => hcMsg_mem_interval G' hdegG' hlam (hM_v.2.1 ⟨j.1 + 1, by omega⟩)
        have hsplit : D_fn G * h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (p.1 i0)))) -
            D_fn G' * h (hcBPMap d lam (fun j : Fin (d - 1) =>
              hcMsg G' lam (p.1 ⟨j.1 + 1, by omega⟩) (p.2 ⟨j.1 + 1, by omega⟩))) =
            D_fn G * (h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (p.1 i0)))) -
              h (hcBPMap d lam (fun j : Fin (d - 1) =>
                hcMsg G' lam (p.1 ⟨j.1 + 1, by omega⟩) (p.2 ⟨j.1 + 1, by omega⟩)))) +
            (D_fn G - D_fn G') * h (hcBPMap d lam (fun j : Fin (d - 1) =>
              hcMsg G' lam (p.1 ⟨j.1 + 1, by omega⟩) (p.2 ⟨j.1 + 1, by omega⟩))) := by ring
        rw [hsplit]
        have hD_diff : |D_fn G - D_fn G'| ≤
            |hcMsgAvg d G lam h - hcMsgAvg d G' lam h| +
            |hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT| := by
          dsimp only [D_fn]
          rw [show (hcMsgAvg d G lam h - hcMsgProdAvg (d - 1) d G lam hT) -
              (hcMsgAvg d G' lam h - hcMsgProdAvg (d - 1) d G' lam hT) =
              (hcMsgAvg d G lam h - hcMsgAvg d G' lam h) -
              (hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT) by ring]
          exact abs_sub _ _
        calc |_| ≤ |D_fn G| * |h _ - h _| + |D_fn G - D_fn G'| * |h _| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (2 * M) * (L * |_|) + (|hcMsgAvg d G lam h - hcMsgAvg d G' lam h| +
                |hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT|) * M :=
              add_le_add (mul_le_mul (hD_bd (by omega) G hG) (hh_lip _ hmG _ hmT)
                (abs_nonneg _) (by positivity))
                (mul_le_mul hD_diff (hh_bd _ hmT) (abs_nonneg _) (by positivity))
          _ = _ := by ring
      refine (cavityCoupledExpect_mono hn
        (Φ₂ := fun G τ B C =>
          (2 * M * L) * |hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0))) -
              hcBPMap d lam (fun j : Fin (d - 1) =>
                hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩)
                  (C ⟨j.1 + 1, by omega⟩))| +
          M * |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ B C) lam h| +
          M * |hcMsgProdAvg (d - 1) d G lam hT -
              hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT|) hpt2).trans ?_
      rw [cavityCoupledExpect_add, cavityCoupledExpect_add, cavityCoupledExpect_const_mul,
        cavityCoupledExpect_const_mul, cavityCoupledExpect_const_mul]
    -- Step 3: compare `𝔼_{𝕄_n}[D_fn G' * h(𝒯(Q))]` with `𝔼_{H}[D_fn H * ∫ h d(T η_H)]`.
    let Ψ3 : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ := fun H e =>
      if H ∈ regGraphs d (n - 2) ∧ ∀ i : Fin d, H.Adj (e i).1 (e i).2 then
        D_fn H * hT (fun j : Fin (d - 1) =>
          hcMsg H lam (e ⟨j.1 + 1, by omega⟩).1 (e ⟨j.1 + 1, by omega⟩).2) else 0
    have hΨ3_bd : ∀ H e, |Ψ3 H e| ≤ 2 * M ^ 2 := fun H e => by
      dsimp only [Ψ3]; split_ifs with hv
      · have hdegH : ∀ u : Fin (n - 2), (H.neighborFinset u).card ≤ d := fun u =>
          le_of_eq (mem_regGraphs_iff_card.mp hv.1 u)
        rw [abs_mul]
        calc |D_fn H| * |hT _| ≤ (2 * M) * M :=
              mul_le_mul (hD_bd (by omega) H hv.1)
                (hhT_bd _ fun j => hcMsg_mem_interval H hdegH hlam (hv.2 ⟨j.1 + 1, by omega⟩))
                (abs_nonneg _) (by positivity)
          _ = 2 * M ^ 2 := by ring
      · rw [abs_zero]; positivity
    have href3 : cavityRefExpect d (n - 2) Ψ3 =
        ∫ H, D_fn H * hcMsgProdAvg (d - 1) d H lam hT ∂rrgMeasure d (n - 2) := by
      rw [cavityRefExpect, integral_rrgMeasure_eq_avg hne2, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (regGraphs d (n - 2)))]
      · refine Finset.sum_congr rfl fun H hH => ?_
        have hdn2_pos : (0 : ℝ) < (d : ℝ) * ((n - 2 : ℕ) : ℝ) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
        have hsum_e : ∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
            cavityRefPMF d (n - 2) H e * Ψ3 H e =
            (1 / ((#(regGraphs d (n - 2)) : ℝ) * (((d : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ d))) *
              ∑ e ∈ Fintype.piFinset (fun _ : Fin d => dirEdges H),
                D_fn H * hT (fun j : Fin (d - 1) =>
                  hcMsg H lam (e ⟨j.1 + 1, by omega⟩).1 (e ⟨j.1 + 1, by omega⟩).2) := by
          have hE_eq : Fintype.piFinset (fun _ : Fin d => dirEdges H) =
              Finset.univ.filter fun e : Fin d → Fin (n - 2) × Fin (n - 2) =>
                ∀ i : Fin d, H.Adj (e i).1 (e i).2 := by
            ext e; simp [Fintype.mem_piFinset, dirEdges]
          rw [hE_eq, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hadj : ∀ i : Fin d, H.Adj (e i).1 (e i).2
          · simp only [cavityRefPMF, Ψ3, hH, eq_true hadj, and_self, ↓reduceIte]
          · simp only [cavityRefPMF, Ψ3, hH, eq_false hadj, and_false, ↓reduceIte, mul_zero]
        have htail_sum : ∑ e ∈ Fintype.piFinset (fun _ : Fin d => dirEdges H),
            D_fn H * hT (fun j : Fin (d - 1) =>
              hcMsg H lam (e ⟨j.1 + 1, by omega⟩).1 (e ⟨j.1 + 1, by omega⟩).2) =
            ((d : ℝ) * ((n - 2 : ℕ) : ℝ)) * D_fn H *
              ∑ tail ∈ Fintype.piFinset (fun _ : Fin (d - 1) => dirEdges H),
                hT (fun j => hcMsg H lam (tail j).1 (tail j).2) := by
          rw [← Finset.mul_sum, mul_comm ((d : ℝ) * ((n - 2 : ℕ) : ℝ)) (D_fn H),
            mul_assoc]; congr 1
          let φ : (Fin (n - 2) × Fin (n - 2)) × (Fin (d - 1) → Fin (n - 2) × Fin (n - 2)) →
              (Fin d → Fin (n - 2) × Fin (n - 2)) :=
            fun q i => if hi : i.1 = 0 then q.1 else q.2 ⟨i.1 - 1, by omega⟩
          have hbi : ∑ e ∈ Fintype.piFinset (fun _ : Fin d => dirEdges H),
              hT (fun j : Fin (d - 1) =>
                hcMsg H lam (e ⟨j.1 + 1, by omega⟩).1 (e ⟨j.1 + 1, by omega⟩).2) =
              ∑ _p ∈ dirEdges H, ∑ tail ∈ Fintype.piFinset (fun _ : Fin (d - 1) => dirEdges H),
                hT (fun j => hcMsg H lam (tail j).1 (tail j).2) := by
            rw [← Finset.sum_product']
            refine (Finset.sum_nbij φ
              (fun q hq => Fintype.mem_piFinset.mpr fun i => by
                dsimp only [φ]; split_ifs
                · exact (Finset.mem_product.mp hq).1
                · exact Fintype.mem_piFinset.mp (Finset.mem_product.mp hq).2 _)
              (fun q₁ _ q₂ _ heq => Prod.ext (by simpa [φ, i0] using congrFun heq i0)
                (funext fun j => by
                  have := congrFun heq ⟨j.1 + 1, by omega⟩
                  simpa [φ] using this))
              (fun e he => ⟨(e i0, fun j => e ⟨j.1 + 1, by omega⟩), Finset.mem_product.mpr
                ⟨Fintype.mem_piFinset.mp he i0, Fintype.mem_piFinset.mpr fun j =>
                  Fintype.mem_piFinset.mp he ⟨j.1 + 1, by omega⟩⟩,
                funext fun i => by
                  dsimp only [φ]; split_ifs with hi
                  · exact congrArg e (Fin.ext hi.symm)
                  · exact congrArg e (Fin.ext (by dsimp only; omega))⟩)
              (fun q _ => by
                refine congrArg hT (funext fun j => ?_)
                dsimp only [φ]
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel])).symm
          rw [hbi, Finset.sum_const, card_dirEdges_eq hH, nsmul_eq_mul, Nat.cast_mul]
        rw [hsum_e, htail_sum, hcMsgProdAvg]
        have hpow : ((d : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ d =
            ((d : ℝ) * ((n - 2 : ℕ) : ℝ)) * ((d : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
        have hn2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hpow]; field_simp [hd_ne, hn2_ne, hdn2_pos.ne', (pow_pos hdn2_pos (d - 1)).ne',
          (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne2).ne')]
      · intro H _ hH; exact Finset.sum_eq_zero fun e _ => by simp [cavityRefPMF, hH]
    have h3 : |cavityCoupledExpect (d := d) hn (fun G τ B C =>
          D_fn (cavityGraph G τ B C) *
            h (hcBPMap d lam (fun j : Fin (d - 1) =>
              hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩)
                (C ⟨j.1 + 1, by omega⟩)))) -
        ∫ H, D_fn H * hcMsgProdAvg (d - 1) d H lam hT ∂rrgMeasure d (n - 2)| ≤
        4 * K_c * M ^ 2 / (n : ℝ) := by
      have hce := cavity_expect_diff_le hn K_c (2 * M ^ 2) (by positivity) hK_supp hK_mass hK_rn
        (by omega) (by omega) hne2 hΨ3_bd
      have hL : cavityCoupledExpect (d := d) hn (fun G τ B C =>
          Ψ3 (cavityGraph G τ B C) (fun i => (B i, C i))) =
          cavityCoupledExpect (d := d) hn (fun G τ B C =>
            D_fn (cavityGraph G τ B C) *
              h (hcBPMap d lam (fun j : Fin (d - 1) =>
                hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩)
                  (C ⟨j.1 + 1, by omega⟩)))) := by
        simp only [cavityCoupledExpect]
        refine congrArg _ (Finset.sum_congr rfl fun G hG =>
          congrArg _ (Finset.sum_congr rfl fun τ hτ =>
            congrArg _ (Finset.sum_congr rfl fun p hp => ?_)))
        have hM_v := isCavityMarked_of_valid hn hG hτ hp
        have hG' : cavityGraph G τ p.1 p.2 ∈ regGraphs d (n - 2) := mem_regGraphs.mpr hM_v.1
        dsimp only [Ψ3, hT]; simp only [hG', eq_true hM_v.2.1, and_self, ↓reduceIte]
      rw [hL, href3] at hce
      exact hce.trans_eq (by ring)
    -- Step 4: compare `𝔼_H[D_fn H * hcMsgProdAvg (d-1) H]` with `𝔼_G[D_fn G * hcMsgProdAvg]`.
    let g4 : SimpleGraph (Fin (n - 2)) → ℝ := fun H =>
      if H ∈ regGraphs d (n - 2) then D_fn H * hcMsgProdAvg (d - 1) d H lam hT else 0
    have hg4_bd : ∀ H, |g4 H| ≤ 2 * M ^ 2 := fun H => by
      dsimp only [g4]; split_ifs with hH
      · rw [abs_mul]
        calc |D_fn H| * |_| ≤ (2 * M) * M :=
              mul_le_mul (hD_bd (by omega) H hH) (havg_bd (by omega) H hH).2
                (abs_nonneg _) (by positivity)
          _ = 2 * M ^ 2 := by ring
      · rw [abs_zero]; positivity
    have h4 : |cavityCoupledExpect (d := d) hn (fun G τ B C =>
          D_fn (cavityGraph G τ B C) * hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT) -
        ∫ H, D_fn H * hcMsgProdAvg (d - 1) d H lam hT ∂rrgMeasure d (n - 2)| ≤
        4 * K_c * M ^ 2 / (n : ℝ) := by
      have hce := cavity_expect_diff_le hn K_c (2 * M ^ 2) (by positivity) hK_supp hK_mass hK_rn
        (by omega) (by omega) hne2 (Ψ := fun H _ => g4 H) fun H _ => hg4_bd H
      have hL : cavityCoupledExpect (d := d) hn (fun G τ B C => g4 (cavityGraph G τ B C)) =
          cavityCoupledExpect (d := d) hn (fun G τ B C =>
            D_fn (cavityGraph G τ B C) * hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT) := by
        simp only [cavityCoupledExpect]
        refine congrArg _ (Finset.sum_congr rfl fun G hG =>
          congrArg _ (Finset.sum_congr rfl fun τ hτ =>
            congrArg _ (Finset.sum_congr rfl fun p hp => by
              have hG' : cavityGraph G τ p.1 p.2 ∈ regGraphs d (n - 2) :=
                mem_regGraphs.mpr (isCavityMarked_of_valid hn hG hτ hp).1
              dsimp only [g4]; simp only [hG', ↓reduceIte])))
      have hR : cavityRefExpect d (n - 2) (fun H _ => g4 H) =
          ∫ H, D_fn H * hcMsgProdAvg (d - 1) d H lam hT ∂rrgMeasure d (n - 2) := by
        rw [cavityRefExpect_graph_only (by omega) (by omega) hne2 g4,
          integral_rrgMeasure_eq_avg hne2, integral_rrgMeasure_eq_avg hne2]
        exact congrArg _ (Finset.sum_congr rfl fun H hH => by
          dsimp only [g4]; simp only [hH, ↓reduceIte])
      rw [hL, hR] at hce
      exact hce.trans_eq (by ring)
    have h5 : |cavityCoupledExpect (d := d) hn (fun G τ B C =>
          D_fn (cavityGraph G τ B C) * hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT) -
        ∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n| ≤
        M * cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ B C) lam h|) +
        (3 * M) * cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsgProdAvg (d - 1) d G lam hT -
            hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT|) := by
      rw [abs_sub_comm, ← cavityCoupledExpect_graph_only hn hne hvp, ← cavityCoupledExpect_sub]
      refine (abs_cavityCoupledExpect_le hn _).trans ?_
      have hpt5 : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
          |D_fn G * hcMsgProdAvg (d - 1) d G lam hT -
            D_fn (cavityGraph G τ p.1 p.2) *
              hcMsgProdAvg (d - 1) d (cavityGraph G τ p.1 p.2) lam hT| ≤
          M * |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ p.1 p.2) lam h| +
          (3 * M) * |hcMsgProdAvg (d - 1) d G lam hT -
              hcMsgProdAvg (d - 1) d (cavityGraph G τ p.1 p.2) lam hT| := by
        intro G hG τ hτ p hp
        set G' := cavityGraph G τ p.1 p.2
        have hG' : G' ∈ regGraphs d (n - 2) :=
          mem_regGraphs.mpr (isCavityMarked_of_valid hn hG hτ hp).1
        have hsplit : D_fn G * hcMsgProdAvg (d - 1) d G lam hT -
            D_fn G' * hcMsgProdAvg (d - 1) d G' lam hT =
            D_fn G * (hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT) +
            (D_fn G - D_fn G') * hcMsgProdAvg (d - 1) d G' lam hT := by ring
        rw [hsplit]
        have hD_diff : |D_fn G - D_fn G'| ≤
            |hcMsgAvg d G lam h - hcMsgAvg d G' lam h| +
            |hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT| := by
          dsimp only [D_fn]
          rw [show (hcMsgAvg d G lam h - hcMsgProdAvg (d - 1) d G lam hT) -
              (hcMsgAvg d G' lam h - hcMsgProdAvg (d - 1) d G' lam hT) =
              (hcMsgAvg d G lam h - hcMsgAvg d G' lam h) -
              (hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT) by ring]
          exact abs_sub _ _
        calc |_| ≤ |D_fn G| * |hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT| +
              |D_fn G - D_fn G'| * |hcMsgProdAvg (d - 1) d G' lam hT| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (2 * M) * |_| + (|hcMsgAvg d G lam h - hcMsgAvg d G' lam h| +
                |hcMsgProdAvg (d - 1) d G lam hT - hcMsgProdAvg (d - 1) d G' lam hT|) * M :=
              add_le_add (mul_le_mul_of_nonneg_right (hD_bd (by omega) G hG) (abs_nonneg _))
                (mul_le_mul hD_diff (havg_bd (by omega) G' hG').2 (abs_nonneg _) (by positivity))
          _ = _ := by ring
      refine (cavityCoupledExpect_mono hn
        (Φ₂ := fun G τ B C =>
          M * |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ B C) lam h| +
          (3 * M) * |hcMsgProdAvg (d - 1) d G lam hT -
              hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT|) hpt5).trans ?_
      rw [cavityCoupledExpect_add, cavityCoupledExpect_const_mul, cavityCoupledExpect_const_mul]
    -- Combine Steps 1–5.
    have hnn : (∫ G, D_fn G * hcMsgAvg d G lam h ∂rrgMeasure d n) -
        (∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n) ≤
        |(∫ G, D_fn G * hcMsgAvg d G lam h ∂rrgMeasure d n) -
          (∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n)| := le_abs_self _
    have ht1 := abs_sub_le
      (∫ G, D_fn G * hcMsgAvg d G lam h ∂rrgMeasure d n)
      (cavityCoupledExpect (d := d) hn (fun G τ B _ =>
        D_fn G * h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0))))))
      (∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n)
    have ht2 := abs_sub_le
      (cavityCoupledExpect (d := d) hn (fun G τ B _ =>
        D_fn G * h (hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B i0))))))
      (cavityCoupledExpect (d := d) hn (fun G τ B C =>
        D_fn (cavityGraph G τ B C) *
          h (hcBPMap d lam (fun j : Fin (d - 1) =>
            hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩) (C ⟨j.1 + 1, by omega⟩)))))
      (∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n)
    have ht3 := abs_sub_le
      (cavityCoupledExpect (d := d) hn (fun G τ B C =>
        D_fn (cavityGraph G τ B C) *
          h (hcBPMap d lam (fun j : Fin (d - 1) =>
            hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩) (C ⟨j.1 + 1, by omega⟩)))))
      (∫ H, D_fn H * hcMsgProdAvg (d - 1) d H lam hT ∂rrgMeasure d (n - 2))
      (∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n)
    have ht4 := abs_sub_le
      (∫ H, D_fn H * hcMsgProdAvg (d - 1) d H lam hT ∂rrgMeasure d (n - 2))
      (cavityCoupledExpect (d := d) hn (fun G τ B C =>
        D_fn (cavityGraph G τ B C) * hcMsgProdAvg (d - 1) d (cavityGraph G τ B C) lam hT))
      (∫ G, D_fn G * hcMsgProdAvg (d - 1) d G lam hT ∂rrgMeasure d n)
    rw [abs_sub_comm] at h4
    have hadd : (4 * (D_nb : ℝ) * M ^ 2 + 8 * K_c * M ^ 2) / (n : ℝ) =
        4 * (D_nb : ℝ) * M ^ 2 / (n : ℝ) + 4 * K_c * M ^ 2 / (n : ℝ) +
          4 * K_c * M ^ 2 / (n : ℝ) := by ring
    dsimp only [D_nb] at hadd
    exact hnn.trans (ht1.trans ((add_le_add h1 (ht2.trans (add_le_add h2
      (ht3.trans (add_le_add h3 (ht4.trans (add_le_add h4 h5))))))).trans_eq
      (by dsimp only [D_nb]; rw [hadd]; ring)))

end CavityFact410

end Papers.arxiv_2610_40510
