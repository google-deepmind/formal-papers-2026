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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardcore Cavity Neighbor-Spin Factorization (Eq. 27)

Formalizes the neighbor-spin product factorization **Eq. (27)** (`eq:fact-hc-product`) and the
deleted-root conditioning approximation (`hc_delete_root_cond_a'_approx`) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 4. Neighbor-Spin Product Factorization (Eq. 27) & Root Approximations -/

section NeighborFactorization

/-- Single-edge expansion identity on a hardcore graph `H` (`H.Adj b c`):
`1_{σ_b = x, σ_c = 0} = if x then 1_{σ_b = 1} else 1 - 1_{σ_b = 1} - 1_{σ_c = 1}`
for every independent set `σ`. -/
private lemma hc_edge_cond_expand {V : Type*} (H : SimpleGraph V)
    {b c : V} (hbc : H.Adj b c) (x : Bool) (σ : V → Bool)
    (hind : ∀ u v, H.Adj u v → ¬ (σ u = true ∧ σ v = true)) :
    (if σ b = x ∧ σ c = false then (1 : ℝ) else 0) =
      if x then (if σ b = true then 1 else 0)
      else (1 - (if σ b = true then 1 else 0) - (if σ c = true then 1 else 0)) := by
  cases x <;> cases hb : σ b <;> cases hc : σ c
  · simp only [Bool.false_eq_true, and_self, ↓reduceIte, sub_zero]
  · simp only [Bool.true_eq_false, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero, sub_self]
  · simp only [Bool.true_eq_false, Bool.false_eq_true, false_and, ↓reduceIte, sub_self]
  · exact False.elim (hind b c hbc ⟨hb, hc⟩)
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  · simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, ↓reduceIte]
  · simp only [and_self, ↓reduceIte]
  · exact False.elim (hind b c hbc ⟨hb, hc⟩)

/-- Single-edge probability identity on a hardcore graph `H` (`H.Adj b c`):
`(1 - p_c) * Bern(m_{b→c})(x) = if x then p_b else 1 - p_b - p_c`. -/
private lemma hc_edge_marginal_expand {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) {b c : V} (x : Bool) :
    (1 - hcOccProb H lam c) * (if x then hcMsg H lam b c else 1 - hcMsg H lam b c) =
      if x then hcOccProb H lam b else 1 - hcOccProb H lam b - hcOccProb H lam c := by
  have h1c : 0 < 1 - hcOccProb H lam c := by
    have h1lam : 0 < 1 + lam := by linarith
    have := hcOccProb_le H hlam c
    have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
    linarith [show (0 : ℝ) < 1 / (1 + lam) by positivity]
  cases x <;> simp only [hcMsg, Bool.false_eq_true, ↓reduceIte]
  · field_simp [h1c.ne']; ring
  · field_simp [h1c.ne']

/-- Joint numerator factorization under the reference distribution `ℝ_{n-2}` for any
`y : Fin d → Bool`. -/
private lemma hc_cavity_joint_ref_tendsto {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2) (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) (y : Fin d → Bool) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if _hn : 4 ≤ n then
        cavityRefExpect d (n - 2) (fun H e =>
          |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
            ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
              (if y i then hcMsg H lam (e i).1 (e i).2 else 1 - hcMsg H lam (e i).1 (e i).2)|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have hw_nn : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Bool),
      0 ≤ (normConfigWeight (hardcoreKernel d) G (α : ℂ) σ).re :=
    Filter.Eventually.of_forall fun _ G σ => hc_normConfigWeight_re_nonneg d G hα hα2 σ
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, 4 ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨4, fun _ h => h⟩)
  let active (f : Fin d → Fin 3) : Finset (Fin d) := Finset.univ.filter fun i => f i ≠ 0
  have hsum_tend : Tendsto (fun n : ℕ =>
      ∑ f : Fin d → Fin 3, (2 : ℝ) *
        ∫ H, avgKPointTV (gibbsProb (hardcoreKernel d) H α) (active f).card
          ∂rrgMeasure d (n - 2)) (admissibleFilter d) (𝓝 0) := by
    have hterm : ∀ f : Fin d → Fin 3, Tendsto (fun n : ℕ =>
        (2 : ℝ) * ∫ H, avgKPointTV (gibbsProb (hardcoreKernel d) H α) (active f).card
          ∂rrgMeasure d (n - 2)) (admissibleFilter d) (𝓝 0) := fun f => by
      by_cases h0 : (active f).card = 0
      · rw [h0]; refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
        have havg0 : ∀ H : SimpleGraph (Fin (n - 2)),
            avgKPointTV (gibbsProb (hardcoreKernel d) H α) 0 = 0 := fun H => by
          have hpmf := isSpinPMF_gibbsProb (hardcoreKernel d) H α
            (hc_normConfigWeight_re_nonneg d H hα hα2)
          simp only [avgKPointTV, mul_eq_zero]; right
          refine Finset.sum_eq_zero fun vs _ => ?_
          simp only [tvDist, mul_eq_zero]; right
          refine Finset.sum_eq_zero fun as _ => ?_
          have h1 : marginalK (gibbsProb (hardcoreKernel d) H α) vs as = 1 := by
            rw [marginalK, Finset.filter_true_of_mem (fun _ _ i => Fin.elim0 i), hpmf.2]
          have h2 : prodMarginal1 (gibbsProb (hardcoreKernel d) H α) vs as = 1 := by
            simp [prodMarginal1]
          rw [h1, h2, sub_self, abs_zero]
        simp [havg0]
      · have hk1 : 1 ≤ (active f).card := Nat.pos_of_ne_zero h0
        have ht := (isReplicaSymmetric_kPoint_factorization (hardcoreKernel d) hd α hw_nn hrs
          hk1).comp (tendsto_sub_two_admissibleFilter hd)
        simpa only [Function.comp_apply, mul_zero] using ht.const_mul 2
    have hfs : ∀ s : Finset (Fin d → Fin 3), Tendsto (fun n : ℕ =>
        ∑ f ∈ s, (2 : ℝ) * ∫ H, avgKPointTV (gibbsProb (hardcoreKernel d) H α) (active f).card
          ∂rrgMeasure d (n - 2)) (admissibleFilter d) (𝓝 0) := by
      intro s
      refine Finset.induction_on s (by simpa using tendsto_const_nhds) fun f s hf ih => ?_
      simp_rw [Finset.sum_insert hf]; simpa only [add_zero] using (hterm f).add ih
    exact hfs Finset.univ
  refine squeeze_zero' ?_ ?_ hsum_tend
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn4 : 4 ≤ n
    · simp only [hn4, ↓reduceDIte]
      exact Finset.sum_nonneg fun H _ => Finset.sum_nonneg fun e _ =>
        mul_nonneg (cavityRefPMF_nonneg _ _ H e) (abs_nonneg _)
    · simp [hn4]
  · filter_upwards [hmrn_ev, hbig] with n hmrn hn4
    simp only [hn4, ↓reduceDIte]
    rcases hmrn (by omega) with ⟨_, hne2, _, _, _⟩
    let coeff (f : Fin d → Fin 3) : ℝ :=
      ∏ i : Fin d, if y i then (if f i = 1 then 1 else 0)
        else (if f i = 0 then 1 else -1)
    let sel (f : Fin d → Fin 3) : Fin d → Bool := fun i => decide (f i = 1)
    have hcoeff_bd : ∀ f, |coeff f| ≤ 1 := fun f => by
      dsimp only [coeff]; rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
        generalize f i = z; cases y i <;> fin_cases z <;> simp).trans_eq Finset.prod_const_one
    have hexpand_pt : ∀ (H : SimpleGraph (Fin (n - 2)))
        (e : Fin d → Fin (n - 2) × Fin (n - 2)), (∀ i : Fin d, H.Adj (e i).1 (e i).2) →
        |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
          ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
            (if y i then hcMsg H lam (e i).1 (e i).2 else 1 - hcMsg H lam (e i).1 (e i).2)| ≤
        ∑ f : Fin d → Fin 3,
          |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i ∈ active f, ρ (if sel f i then (e i).1 else (e i).2) = true), hcPMF H lam ρ) -
            ∏ i ∈ active f, hcOccProb H lam (if sel f i then (e i).1 else (e i).2)| := by
      intro H e hadj
      have hLHS_eq : (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) =
          ∑ f : Fin d → Fin 3, coeff f *
            ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i ∈ active f, ρ (if sel f i then (e i).1 else (e i).2) = true),
              hcPMF H lam ρ := by
        have h1 : ∀ ρ : Fin (n - 2) → Bool,
            (if ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false then hcPMF H lam ρ else 0) =
            hcPMF H lam ρ * ∑ f : Fin d → Fin 3, coeff f *
              (if ∀ i ∈ active f, ρ (if sel f i then (e i).1 else (e i).2) = true
                then 1 else 0) := by
          intro ρ
          by_cases hind : ∀ u v, H.Adj u v → ¬ (ρ u = true ∧ ρ v = true)
          · have hprod_ind : (if ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false
                then (1 : ℝ) else 0) =
                ∏ i : Fin d, (if ρ (e i).1 = y i ∧ ρ (e i).2 = false then (1 : ℝ) else 0) := by
              split_ifs with h
              · exact (Finset.prod_eq_one fun i _ => by
                  simp only [(h i).1, (h i).2, and_self, ↓reduceIte]).symm
              · push Not at h; rcases h with ⟨i, hi⟩
                exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
                  have hne : ¬ (ρ (e i).1 = y i ∧ ρ (e i).2 = false) := fun hc => hi hc.1 hc.2
                  simp only [hne, ↓reduceIte])).symm
            have hfactor : ∀ i : Fin d,
                (if ρ (e i).1 = y i ∧ ρ (e i).2 = false then (1 : ℝ) else 0) =
                ∑ c : Fin 3,
                  (if y i then (if c = 1 then 1 else 0) else (if c = 0 then 1 else -1)) *
                  (if c ≠ 0 then (if ρ (if decide (c = 1) then (e i).1 else (e i).2) = true
                    then 1 else 0) else 1) := fun i => by
              rw [hc_edge_cond_expand H (hadj i) (y i) ρ hind, Fin.sum_univ_three]
              cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq,
                decide_eq_true_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false,
                not_false_eq_true, one_mul, zero_mul, neg_mul, mul_one] <;> ring
            have hexp : ∏ i : Fin d,
                (if ρ (e i).1 = y i ∧ ρ (e i).2 = false then (1 : ℝ) else 0) =
                ∑ f : Fin d → Fin 3, coeff f *
                  (if ∀ i ∈ active f, ρ (if sel f i then (e i).1 else (e i).2) = true
                    then (1 : ℝ) else 0) := by
              simp_rw [hfactor]
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.prod_mul_distrib]
              congr 1
              split_ifs with h
              · exact Finset.prod_eq_one fun i _ => by
                  by_cases hfi : f i = 0
                  · simp [hfi]
                  · have hmem := h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩)
                    simp only [hfi, ne_eq, not_false_eq_true, ↓reduceIte]
                    dsimp only [sel] at hmem
                    simp only [hmem, ↓reduceIte]
              · push Not at h; rcases h with ⟨i, hi, hne⟩
                have hfi : f i ≠ 0 := (Finset.mem_filter.mp hi).2
                exact Finset.prod_eq_zero (Finset.mem_univ i) (by
                  simp only [hfi, ne_eq, not_false_eq_true, ↓reduceIte]
                  dsimp only [sel] at hne; simp only [Bool.not_eq_true] at hne
                  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte])
            rw [← hexp, ← hprod_ind]; split_ifs <;> simp
          · have h0 : hcPMF H lam ρ = 0 := by
              simp only [hcPMF, hcWeight, eq_false hind, ↓reduceIte, zero_div]
            simp [h0]
        rw [Finset.sum_filter]
        simp_rw [h1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
      have hRHS_eq : (∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
            (if y i then hcMsg H lam (e i).1 (e i).2 else 1 - hcMsg H lam (e i).1 (e i).2)) =
          ∑ f : Fin d → Fin 3, coeff f *
            ∏ i ∈ active f, hcOccProb H lam (if sel f i then (e i).1 else (e i).2) := by
        have hfactor : ∀ i : Fin d,
            (1 - hcOccProb H lam (e i).2) *
              (if y i then hcMsg H lam (e i).1 (e i).2 else 1 - hcMsg H lam (e i).1 (e i).2) =
            ∑ c : Fin 3,
              (if y i then (if c = 1 then 1 else 0) else (if c = 0 then 1 else -1)) *
              (if c ≠ 0 then hcOccProb H lam (if decide (c = 1) then (e i).1 else (e i).2)
                else 1) := fun i => by
          rw [hc_edge_marginal_expand H hlam.le (y i), Fin.sum_univ_three]
          cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq,
            decide_eq_true_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false,
            not_false_eq_true, one_mul, zero_mul, neg_mul, mul_one] <;> ring
        simp_rw [hfactor]; rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib]; congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => f i ≠ 0)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ f i ≠ 0),
            (if f i ≠ 0 then hcOccProb H lam (if decide (f i = 1) then (e i).1 else (e i).2)
              else 1) = 1 := Finset.prod_eq_one fun i hi => by
          simp [(Finset.mem_filter.mp hi).2]
        rw [h1, mul_one]
        exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, sel]
      rw [hLHS_eq, hRHS_eq, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hcoeff_bd f) (abs_nonneg _)).trans (by rw [one_mul])
    calc cavityRefExpect d (n - 2) (fun H e => |∑ ρ ∈ _, hcPMF H lam ρ - ∏ i, _|)
        ≤ cavityRefExpect d (n - 2) (fun H e => ∑ f : Fin d → Fin 3,
            |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i ∈ active f, ρ (if sel f i then (e i).1 else (e i).2) = true),
                hcPMF H lam ρ) -
              ∏ i ∈ active f, hcOccProb H lam (if sel f i then (e i).1 else (e i).2)|) := by
          refine Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun e _ => ?_
          by_cases hvalid : H ∈ regGraphs d (n - 2) ∧ ∀ i : Fin d, H.Adj (e i).1 (e i).2
          · exact mul_le_mul_of_nonneg_left (hexpand_pt H e hvalid.2)
              (cavityRefPMF_nonneg _ _ H e)
          · simp only [cavityRefPMF, eq_false hvalid, ↓reduceIte, zero_mul, le_refl]
      _ = ∑ f : Fin d → Fin 3, cavityRefExpect d (n - 2) (fun H e =>
            |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i ∈ active f, ρ (if sel f i then (e i).1 else (e i).2) = true),
                hcPMF H lam ρ) -
              ∏ i ∈ active f, hcOccProb H lam (if sel f i then (e i).1 else (e i).2)|) := by
          simp only [cavityRefExpect, Finset.mul_sum]
          trans ∑ H : SimpleGraph (Fin (n - 2)), ∑ f : Fin d → Fin 3,
              ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), cavityRefPMF d (n - 2) H e *
                |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                    ∀ i ∈ active f, ρ (if sel f i then (e i).1 else (e i).2) = true),
                    hcPMF H lam ρ) -
                  ∏ i ∈ active f, hcOccProb H lam (if sel f i then (e i).1 else (e i).2)|
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ ≤ ∑ f : Fin d → Fin 3, (2 : ℝ) *
            ∫ H, avgKPointTV (gibbsProb (hardcoreKernel d) H α) (active f).card
              ∂rrgMeasure d (n - 2) := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [cavityRefExpect_select_endpoints (by omega) (by omega) hne2 (sel f)
            (fun H v => |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i ∈ active f, ρ (v i) = true), hcPMF H lam ρ) -
              ∏ i ∈ active f, hcOccProb H lam (v i)|)]
          rw [integral_rrgMeasure_eq_avg hne2, integral_rrgMeasure_eq_avg hne2, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun H hH => ?_
          have heq_gibbs : hcPMF H lam = gibbsProb (hardcoreKernel d) H α :=
            (hcPMF_eq_gibbsProb (by omega : 1 ≤ d) (mem_regGraphs.mp hH) hα hα2).2
          set k := (active f).card
          let emb : Fin k ≃ active f := (Finset.equivFinOfCardEq rfl).symm
          let projV : (Fin d → Fin (n - 2)) → (Fin k → Fin (n - 2)) :=
            fun v j => v (emb j).1
          have hfib_sum : (1 / (((n - 2 : ℕ) : ℝ) ^ d)) * ∑ v : Fin d → Fin (n - 2),
              |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                  ∀ i ∈ active f, ρ (v i) = true), hcPMF H lam ρ) -
                ∏ i ∈ active f, hcOccProb H lam (v i)| =
              (1 / (((n - 2 : ℕ) : ℝ) ^ k)) * ∑ w : Fin k → Fin (n - 2),
                |marginalK (hcPMF H lam) w (fun _ => true) -
                  prodMarginal1 (hcPMF H lam) w (fun _ => true)| := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := projV) (fun _ _ => Finset.mem_univ _)]
            have hterm_w : ∀ w : Fin k → Fin (n - 2),
                ∑ v ∈ Finset.univ.filter (fun v => projV v = w),
                  |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                      ∀ i ∈ active f, ρ (v i) = true), hcPMF H lam ρ) -
                    ∏ i ∈ active f, hcOccProb H lam (v i)| =
                (((n - 2 : ℕ) : ℝ) ^ (d - k)) *
                  |marginalK (hcPMF H lam) w (fun _ => true) -
                    prodMarginal1 (hcPMF H lam) w (fun _ => true)| := fun w => by
              have hval : ∀ v ∈ Finset.univ.filter (fun v => projV v = w),
                  |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                      ∀ i ∈ active f, ρ (v i) = true), hcPMF H lam ρ) -
                    ∏ i ∈ active f, hcOccProb H lam (v i)| =
                  |marginalK (hcPMF H lam) w (fun _ => true) -
                    prodMarginal1 (hcPMF H lam) w (fun _ => true)| := fun v hv => by
                have hvw := (Finset.mem_filter.mp hv).2
                have h1 : (Finset.univ.filter fun ρ : Fin (n - 2) → Bool =>
                    ∀ i ∈ active f, ρ (v i) = true) =
                    Finset.univ.filter fun ρ : Fin (n - 2) → Bool =>
                      ∀ j : Fin k, ρ (w j) = true := by
                  ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro h j; rw [← congrFun hvw j]; exact h (emb j).1 (emb j).2
                  · intro h i hi
                    have h' := h (emb.symm ⟨i, hi⟩)
                    rw [← congrFun hvw (emb.symm ⟨i, hi⟩)] at h'
                    simpa [projV] using h'
                have h2 : ∏ i ∈ active f, hcOccProb H lam (v i) =
                    prodMarginal1 (hcPMF H lam) w (fun _ => true) := by
                  rw [prodMarginal1, ← Finset.prod_coe_sort (active f)]
                  refine Fintype.prod_equiv emb.symm (fun i : active f => hcOccProb H lam (v i.1))
                    (fun j : Fin k => marginal1 (hcPMF H lam) (w j) true) fun ⟨i, hi⟩ => ?_
                  have h' := congrFun hvw (emb.symm ⟨i, hi⟩)
                  dsimp only [projV] at h'; rw [Equiv.apply_symm_apply] at h'
                  rw [h', hcOccProb]
                rw [h1, h2, marginalK]
              have hcard_w : #((Finset.univ : Finset (Fin d → Fin (n - 2))).filter
                  fun v => projV v = w) = (n - 2) ^ (d - k) := by
                let rest := (Finset.univ : Finset ({i : Fin d // i ∉ active f} → Fin (n - 2)))
                have hbij := Finset.card_nbij
                  (s := (Finset.univ : Finset (Fin d → Fin (n - 2))).filter fun v => projV v = w)
                  (t := rest)
                  (fun (v : Fin d → Fin (n - 2)) (i : {i : Fin d // i ∉ active f}) => v i.1)
                  (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
                  (fun v₁ hv₁ v₂ hv₂ heq => funext fun i => by
                    by_cases hi : i ∈ active f
                    · have h1 := congrFun (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
                        (emb.symm ⟨i, hi⟩)
                      have h2 := congrFun (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
                        (emb.symm ⟨i, hi⟩)
                      dsimp only [projV] at h1 h2; rw [Equiv.apply_symm_apply] at h1 h2
                      exact h1.trans h2.symm
                    · exact congrFun heq ⟨i, hi⟩)
                  (fun r _ => ⟨fun i => if hi : i ∈ active f then w (emb.symm ⟨i, hi⟩)
                      else r ⟨i, hi⟩,
                    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j =>
                      by simp [projV, (emb j).2]⟩),
                    funext fun ⟨i, hi⟩ => by simp [hi]⟩)
                have hcard_compl : Fintype.card {i : Fin d // i ∉ active f} = d - k := by
                  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
                rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_compl]
              rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard_w, nsmul_eq_mul,
                Nat.cast_pow]
            simp_rw [hterm_w, ← Finset.mul_sum]
            have hk_le : k ≤ d := (Finset.card_le_univ _).trans_eq (by simp)
            have hpow : ((n - 2 : ℕ) : ℝ) ^ d =
                ((n - 2 : ℕ) : ℝ) ^ k * ((n - 2 : ℕ) : ℝ) ^ (d - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hk_le]
            have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [hpow]; field_simp [(pow_pos hn2_pos k).ne', (pow_pos hn2_pos (d - k)).ne']
          rw [hfib_sum, avgKPointTV, ← heq_gibbs, Fintype.card_fin, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          rw [tvDist, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
          exact Finset.single_le_sum
            (f := fun a : Fin k → Bool =>
              |marginalK (hcPMF H lam) w a - prodMarginal1 (hcPMF H lam) w a|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- Pointwise denominator-division estimate for `hc_cavity_cond_C_product`. -/
private lemma hc_cavity_cond_C_pt_div {d m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : Fin d → Bool) (H : SimpleGraph (Fin m)) (e : Fin d → Fin m × Fin m) :
    open scoped Classical in
    (if ∀ i : Fin d, H.Adj (e i).1 (e i).2 then
      |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
          (∀ i : Fin d, ρ (e i).1 = x i) ∧ ∀ i : Fin d, ρ (e i).2 = false), hcPMF H lam ρ) /
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
          ∀ i : Fin d, ρ (e i).2 = false), hcPMF H lam ρ) -
        ∏ i : Fin d, if x i then hcMsg H lam (e i).1 (e i).2
          else 1 - hcMsg H lam (e i).1 (e i).2|
    else 0) ≤
    (1 + lam) ^ d *
      (|(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
          ∀ i : Fin d, ρ (e i).1 = x i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
        ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
          (if x i then hcMsg H lam (e i).1 (e i).2 else 1 - hcMsg H lam (e i).1 (e i).2)| +
      ∑ y : Fin d → Bool,
        |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
            ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
          ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
            (if y i then hcMsg H lam (e i).1 (e i).2
              else 1 - hcMsg H lam (e i).1 (e i).2)|) := by
  classical
  have h1lam : 0 < 1 + lam := by linarith
  by_cases hadj : ∀ i : Fin d, H.Adj (e i).1 (e i).2
  · simp only [eq_true hadj, ↓reduceIte]
    set num := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
      ∀ i : Fin d, ρ (e i).1 = x i ∧ ρ (e i).2 = false), hcPMF H lam ρ
    set den := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
      ∀ i : Fin d, ρ (e i).2 = false), hcPMF H lam ρ
    set p_x := ∏ i : Fin d, if x i then hcMsg H lam (e i).1 (e i).2
      else 1 - hcMsg H lam (e i).1 (e i).2
    set den_prod := ∏ i : Fin d, (1 - hcOccProb H lam (e i).2)
    have hnum_eq : (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
        (∀ i : Fin d, ρ (e i).1 = x i) ∧ ∀ i : Fin d, ρ (e i).2 = false), hcPMF H lam ρ) =
        num := Finset.sum_congr (by ext ρ; simp [forall_and]) fun _ _ => rfl
    rw [hnum_eq]
    have hden_ge : 1 / (1 + lam) ^ d ≤ den := by
      have hge := hcPMF_vacant_set_ge H hlam.le (Finset.univ.image (fun i => (e i).2))
      have hcard : (Finset.univ.image (fun i => (e i).2)).card ≤ d :=
        Finset.card_image_le.trans_eq (by simp)
      refine (div_le_div_of_nonneg_left zero_le_one (pow_pos h1lam _)
        (pow_le_pow_right₀ (by linarith) hcard)).trans (hge.trans_eq ?_)
      exact Finset.sum_congr (by ext ρ; simp) fun _ _ => rfl
    have hden_pos : 0 < den := lt_of_lt_of_le (by positivity) hden_ge
    have hinv_den : 1 / den ≤ (1 + lam) ^ d := by
      rw [div_le_iff₀ hden_pos]
      have := mul_le_mul_of_nonneg_left hden_ge (pow_pos h1lam d).le
      rwa [mul_one_div_cancel (pow_pos h1lam d).ne'] at this
    have hpx_bd : |p_x| ≤ 1 := by
      dsimp only [p_x]; rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_).trans_eq
        Finset.prod_const_one
      have h1c : 0 < 1 - hcOccProb H lam (e i).2 := by
        have := hcOccProb_le H hlam.le (e i).2
        have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
        linarith [show (0 : ℝ) < 1 / (1 + lam) by positivity]
      have hm0 : 0 ≤ hcMsg H lam (e i).1 (e i).2 :=
        div_nonneg (Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF H hlam.le).1 _) h1c.le
      have hm1 : hcMsg H lam (e i).1 (e i).2 ≤ 1 := by
        have hsum_le : hcOccProb H lam (e i).1 + hcOccProb H lam (e i).2 ≤ 1 := by
          have hdisj : Disjoint
              (Finset.univ.filter fun ρ : Fin m → Bool => ρ (e i).1 = true)
              (Finset.univ.filter fun ρ : Fin m → Bool =>
                ρ (e i).2 = true ∧ ∀ u v, H.Adj u v → ¬ (ρ u = true ∧ ρ v = true)) :=
            Finset.disjoint_left.mpr fun ρ h1 h2 =>
              (Finset.mem_filter.mp h2).2.2 _ _ (hadj i)
                ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1⟩
          have hocc2 : hcOccProb H lam (e i).2 = ∑ ρ ∈ Finset.univ.filter
              (fun ρ : Fin m → Bool => ρ (e i).2 = true ∧
                ∀ u v, H.Adj u v → ¬ (ρ u = true ∧ ρ v = true)), hcPMF H lam ρ := by
            refine (Finset.sum_subset (fun ρ hρ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hρ).2.1⟩) fun ρ hρ hnot => ?_).symm
            have h1 := (Finset.mem_filter.mp hρ).2
            have hni : ¬ ∀ u v, H.Adj u v → ¬ (ρ u = true ∧ ρ v = true) := fun hi =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hi⟩)
            simp only [hcPMF, hcWeight, eq_false hni, ↓reduceIte, zero_div]
          rw [hcOccProb, marginal1, hocc2, ← Finset.sum_union hdisj]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => (isSpinPMF_hcPMF H hlam.le).1 _).trans_eq
            (isSpinPMF_hcPMF H hlam.le).2
        rw [hcMsg, div_le_one h1c]; linarith
      cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg hm0]; exact hm1
    have hden_sum : den = ∑ y : Fin d → Bool, ∑ ρ ∈ Finset.univ.filter
        (fun ρ : Fin m → Bool => ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false),
        hcPMF H lam ρ := by
      dsimp only [den]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun ρ : Fin m → Bool => ∀ i : Fin d, ρ (e i).2 = false)
        (t := Finset.univ) (g := fun ρ i => ρ (e i).1) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      exact ⟨fun ⟨h2, h1⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩⟩
    have hden_prod_sum : den_prod = ∑ y : Fin d → Bool,
        ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
          (if y i then hcMsg H lam (e i).1 (e i).2
            else 1 - hcMsg H lam (e i).1 (e i).2) := by
      have hps := Fintype.prod_sum (fun (i : Fin d) (b : Bool) =>
        (1 - hcOccProb H lam (e i).2) *
          (if b = true then hcMsg H lam (e i).1 (e i).2
            else 1 - hcMsg H lam (e i).1 (e i).2))
      rw [← hps]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hprod_mul : den_prod * p_x = ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
        (if x i then hcMsg H lam (e i).1 (e i).2 else 1 - hcMsg H lam (e i).1 (e i).2) :=
      (Finset.prod_mul_distrib).symm
    have hden_diff : |den - den_prod| ≤ ∑ y : Fin d → Bool,
        |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
            ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
          ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
            (if y i then hcMsg H lam (e i).1 (e i).2
              else 1 - hcMsg H lam (e i).1 (e i).2)| := by
      rw [hden_sum, hden_prod_sum, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hrew : num / den - p_x = ((num - den_prod * p_x) - (den - den_prod) * p_x) / den := by
      field_simp [hden_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hden_pos, div_eq_mul_one_div, mul_comm]
    calc (1 / den) * |(num - den_prod * p_x) - (den - den_prod) * p_x|
        ≤ (1 + lam) ^ d * (|num - den_prod * p_x| + |(den - den_prod) * p_x|) :=
          mul_le_mul hinv_den (abs_sub _ _) (abs_nonneg _) (by positivity)
      _ ≤ (1 + lam) ^ d * (|num - den_prod * p_x| + |den - den_prod|) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hpx_bd (abs_nonneg _)).trans_eq (mul_one _)
      _ ≤ (1 + lam) ^ d * (|num - den_prod * p_x| + ∑ y : Fin d → Bool, _) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hden_diff) (by positivity)
      _ = _ := by rw [hprod_mul]
  · simp only [eq_false hadj, ↓reduceIte]
    exact mul_nonneg (by positivity)
      (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- Conditional factorization on `G'` given `σ_C = 0`: for every `x : Fin d → Bool`,
`𝔼_{𝕄_n}[|μ_{G'}(σ_B = x | σ_C = 0) - ∏_i Bern(Q_i)(x_i)|] → 0` where `Q_i = m_{b_i → c_i, G'}`. -/
theorem hc_cavity_cond_C_product {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) (x : Fin d → Bool) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          let G' := cavityGraph G τ B C
          let num := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            (∀ i : Fin d, ρ (B i) = x i) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
          let den := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
          |num / den - ∏ i : Fin d, if x i then hcMsg G' lam (B i) (C i)
            else 1 - hcMsg G' lam (B i) (C i)|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  obtain ⟨K_c, hKc_pos, hcomp⟩ := cavity_increment_comparison hd
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, 4 ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨4, fun _ h => h⟩)
  have hjoint_ref := fun y : Fin d → Bool => hc_cavity_joint_ref_tendsto hd hα hα2 hrs y
  -- Deduce conditional factorization on `G'` by dividing by `μ_{G'}(σ_C = 0)` vs
  -- `∏ (1 - p_{c_i, G'})`, using `hjoint_ref x` and summing `hjoint_ref y` over all `y`.
  have hall_tend : Tendsto (fun n : ℕ =>
      (1 + K_c / (n : ℝ)) * (1 + lam) ^ d *
        ((if _hn : 4 ≤ n then cavityRefExpect d (n - 2) (fun H e =>
            |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (e i).1 = x i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
              ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
                (if x i then hcMsg H lam (e i).1 (e i).2
                  else 1 - hcMsg H lam (e i).1 (e i).2)|) else 0) +
         ∑ y : Fin d → Bool, (if _hn : 4 ≤ n then cavityRefExpect d (n - 2) (fun H e =>
            |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
              ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
                (if y i then hcMsg H lam (e i).1 (e i).2
                  else 1 - hcMsg H lam (e i).1 (e i).2)|) else 0)))
      (admissibleFilter d) (𝓝 0) := by
    have hKc_t : Tendsto (fun n : ℕ => K_c / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat K_c).mono_left
        (inf_le_left : admissibleFilter d ≤ Filter.atTop)
    have hK_t : Tendsto (fun n : ℕ => (1 + K_c / (n : ℝ)) * (1 + lam) ^ d)
        (admissibleFilter d) (𝓝 ((1 + 0) * (1 + lam) ^ d)) :=
      (tendsto_const_nhds.add hKc_t).mul_const _
    have hsum_y : Tendsto (fun n : ℕ => ∑ y : Fin d → Bool,
        if _hn : 4 ≤ n then cavityRefExpect d (n - 2) (fun H e =>
          |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
            ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
              (if y i then hcMsg H lam (e i).1 (e i).2
                else 1 - hcMsg H lam (e i).1 (e i).2)|) else 0)
        (admissibleFilter d) (𝓝 0) := by
      have hfs : ∀ s : Finset (Fin d → Bool), Tendsto (fun n : ℕ =>
          ∑ y ∈ s, if _hn : 4 ≤ n then cavityRefExpect d (n - 2) (fun H e =>
            |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
              ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
                (if y i then hcMsg H lam (e i).1 (e i).2
                  else 1 - hcMsg H lam (e i).1 (e i).2)|) else 0)
          (admissibleFilter d) (𝓝 0) := by
        intro s
        refine Finset.induction_on s (by simpa using tendsto_const_nhds) fun y s hy ih => ?_
        simp_rw [Finset.sum_insert hy]; simpa only [add_zero] using (hjoint_ref y).add ih
      exact hfs Finset.univ
    have hsum_t := (hjoint_ref x).add hsum_y
    simpa only [add_zero, mul_zero] using hK_t.mul hsum_t
  refine squeeze_zero' ?_ ?_ hall_tend
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact cavityCoupledExpect_nonneg hn fun _ _ _ _ _ _ => abs_nonneg _
    · simp [hn]
  · filter_upwards [hcomp, hbig] with n hcomp_n hn4
    have hn : 2 ≤ n := by omega
    simp only [hn, hn4, ↓reduceDIte]
    rcases hcomp_n hn with ⟨hK_supp, _, hK_rn⟩
    let Ψ : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ := fun H e =>
      if ∀ i : Fin d, H.Adj (e i).1 (e i).2 then
        |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            (∀ i : Fin d, ρ (e i).1 = x i) ∧ ∀ i : Fin d, ρ (e i).2 = false), hcPMF H lam ρ) /
          (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (e i).2 = false), hcPMF H lam ρ) -
          ∏ i : Fin d, if x i then hcMsg H lam (e i).1 (e i).2
            else 1 - hcMsg H lam (e i).1 (e i).2|
      else 0
    have hEq_cav : cavityCoupledExpect (d := d) hn (fun G τ B C =>
        let G' := cavityGraph G τ B C
        let num := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (B i) = x i) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
        let den := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
        |num / den - ∏ i : Fin d, if x i then hcMsg G' lam (B i) (C i)
          else 1 - hcMsg G' lam (B i) (C i)|) =
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          Ψ (cavityGraph G τ B C) (fun i => (B i, C i))) := by
      simp only [cavityCoupledExpect]; congr 1
      refine Finset.sum_congr rfl fun G hG => congrArg _ (Finset.sum_congr rfl fun τ hτ =>
        congrArg _ (Finset.sum_congr rfl fun p hp => ?_))
      have hadj : ∀ i : Fin d, (cavityGraph G τ p.1 p.2).Adj (p.1 i) (p.2 i) :=
        (isCavityMarked_of_valid hn hG hτ hp).2.1
      dsimp only [Ψ]; simp only [eq_true hadj, ↓reduceIte]
    have hpt_div : ∀ (H : SimpleGraph (Fin (n - 2)))
        (e : Fin d → Fin (n - 2) × Fin (n - 2)),
        Ψ H e ≤ (1 + lam) ^ d *
          (|(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (e i).1 = x i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
            ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
              (if x i then hcMsg H lam (e i).1 (e i).2 else 1 - hcMsg H lam (e i).1 (e i).2)| +
          ∑ y : Fin d → Bool,
            |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
              ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
                (if y i then hcMsg H lam (e i).1 (e i).2
                  else 1 - hcMsg H lam (e i).1 (e i).2)|) := fun H e =>
      hc_cavity_cond_C_pt_div hlam x H e
    rw [hEq_cav]
    refine (cavity_expect_le_ref hn hKc_pos.le hK_supp hK_rn
      (fun H e => by dsimp only [Ψ]; split_ifs <;> positivity)).trans ?_
    have href_le : cavityRefExpect d (n - 2) Ψ ≤ (1 + lam) ^ d *
        (cavityRefExpect d (n - 2) (fun H e =>
          |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (e i).1 = x i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
            ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
              (if x i then hcMsg H lam (e i).1 (e i).2
                else 1 - hcMsg H lam (e i).1 (e i).2)|) +
        ∑ y : Fin d → Bool, cavityRefExpect d (n - 2) (fun H e =>
          |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
            ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
              (if y i then hcMsg H lam (e i).1 (e i).2
                else 1 - hcMsg H lam (e i).1 (e i).2)|)) := by
      calc cavityRefExpect d (n - 2) Ψ
          ≤ cavityRefExpect d (n - 2) (fun H e => (1 + lam) ^ d *
              (|(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                  ∀ i : Fin d, ρ (e i).1 = x i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
                ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
                  (if x i then hcMsg H lam (e i).1 (e i).2
                    else 1 - hcMsg H lam (e i).1 (e i).2)| +
              ∑ y : Fin d → Bool,
                |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                    ∀ i : Fin d, ρ (e i).1 = y i ∧ ρ (e i).2 = false), hcPMF H lam ρ) -
                  ∏ i : Fin d, (1 - hcOccProb H lam (e i).2) *
                    (if y i then hcMsg H lam (e i).1 (e i).2
                      else 1 - hcMsg H lam (e i).1 (e i).2)|)) :=
            Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left (hpt_div H e) (cavityRefPMF_nonneg _ _ H e)
        _ = _ := by
            have hlin : ∀ (c : ℝ)
                (f : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ)
                (g : (Fin d → Bool) → SimpleGraph (Fin (n - 2)) →
                  (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ),
                cavityRefExpect d (n - 2) (fun H e => c * (f H e + ∑ y, g y H e)) =
                c * (cavityRefExpect d (n - 2) f + ∑ y, cavityRefExpect d (n - 2) (g y)) := by
              intro c f g
              simp only [cavityRefExpect, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
              refine congrArg₂ (· + ·) ?_ ?_
              · exact Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun e _ => by ring
              · trans ∑ H, ∑ y, ∑ e, cavityRefPMF d (n - 2) H e * (c * g y H e)
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun H _ =>
                    Finset.sum_congr rfl fun e _ => by ring
            exact hlin _ _ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left href_le (by positivity)

/-- Pointwise cavity covariance bound for `hc_delete_root_cond_a'_approx`. -/
private lemma hc_delete_root_cond_a'_pt {d n : ℕ} (hn : 2 ≤ n) {lam c2 : ℝ}
    (hlam : 0 < lam) (hc2_eq : c2 = lam / (1 + lam) ^ (d + 2)) (hc2_pos : 0 < c2)
    (x : Fin d → Bool) {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G)
    {p : (Fin d → Fin (n - 2)) × (Fin d → Fin (n - 2))} (hp : p ∈ validBC (d := d) hn G τ)
    {ν : (Fin n → Bool) → ℝ}
    (hν_eq : ∀ σ, ν σ = if σ (τ (cavRoot1 hn)) = false then
      hcPMF G lam σ / (1 - hcOccProb G lam (τ (cavRoot1 hn))) else 0)
    (h1a_pos : 0 < 1 - hcOccProb G lam (τ (cavRoot1 hn))) (hν_pmf : IsSpinPMF ν)
    {nbhdOrds : Finset (Fin d → Fin n)}
    (hnbhd_eq : open scoped Classical in nbhdOrds = Finset.univ.filter (fun b : Fin d → Fin n =>
      Function.Injective b ∧ ∀ w : Fin n, G.Adj (τ (cavRoot1 hn)) w ↔ ∃ i : Fin d, b i = w))
    {g_b : (Fin d → Fin n) → (Fin n → Bool) → ℝ}
    (hg_b_eq : ∀ b σ, g_b b σ = if ∀ i : Fin d, σ (b i) = x i then (1 : ℝ) else 0) :
    let a := τ (cavRoot1 hn)
    let a' := τ (cavRoot2 hn)
    let G' := cavityGraph G τ p.1 p.2
    let pGa := (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
      σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (p.1 i))) = x i), hcPMF G lam σ) /
      (1 - hcOccProb G lam a)
    let pG' := (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
      (∀ i : Fin d, ρ (p.1 i) = x i) ∧ ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ) /
      (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ)
    |pGa - pG'| ≤ (1 / c2) * ∑ b' ∈ nbhdOrds, |spinCovFn ν (g_b b') (a', true)| := by
  classical
  dsimp only
  set a := τ (cavRoot1 hn); set a' := τ (cavRoot2 hn); set G' := cavityGraph G τ p.1 p.2
  set b : Fin d → Fin n := fun i => τ (cavEmb n (p.1 i))
  have hZG : 0 < hcZ G lam := hcZ_pos G hlam.le
  have hZG' : 0 < hcZ G' lam := hcZ_pos G' hlam.le
    -- Identify `pG'` with `μ_G(σ_a = 0, σ_{a'} = 1, σ_B = x) / μ_G(σ_a = 0, σ_{a'} = 1)` via
  -- `hc_cavity_weight_bijection`.
  have hbij_num := hc_cavity_weight_bijection hn hτ hp (lam := lam)
    (fun ρ => ∀ i : Fin d, ρ (p.1 i) = x i)
  have hbij_den := hc_cavity_weight_bijection hn hτ hp (lam := lam) (fun _ => True)
  have hdist : DistGeFour G a a' := (Finset.mem_filter.mp hτ).2
  have hm2_ge : c2 ≤ marginal2 (hcPMF G lam) a a' false true := by
    rw [hc2_eq]
    exact hcPMF_vacant_occ_ge G hlam hdist.1 (le_of_eq (mem_regGraphs_iff_card.mp hG a'))
  have hm2_pos : 0 < marginal2 (hcPMF G lam) a a' false true :=
    lt_of_lt_of_le hc2_pos hm2_ge
  have hpG'_eq :
      (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (p.1 i) = x i) ∧ ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ) /
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
          σ a = false ∧ σ a' = true ∧ ∀ i : Fin d, σ (b i) = x i), hcPMF G lam σ) /
        marginal2 (hcPMF G lam) a a' false true := by
    have hL_num : ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        (∀ i : Fin d, ρ (p.1 i) = x i) ∧ ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ =
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (p.2 i) = false) ∧ ∀ i : Fin d, ρ (p.1 i) = x i),
          hcWeight G' lam ρ) / hcZ G' lam := by
      simp only [hcPMF, ← Finset.sum_div]
      congr 1; exact Finset.sum_congr (by ext ρ; simp [and_comm]) fun _ _ => rfl
    have hL_den : ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ =
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (p.2 i) = false) ∧ True), hcWeight G' lam ρ) / hcZ G' lam := by
      simp only [hcPMF, ← Finset.sum_div]
      congr 1; exact Finset.sum_congr (by ext ρ; simp) fun _ _ => rfl
    have hR_num : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ σ a' = true ∧ ∀ i : Fin d, σ (b i) = x i), hcPMF G lam σ =
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
          σ a = false ∧ σ a' = true ∧ ∀ i : Fin d, σ (b i) = x i),
          hcWeight G lam σ) / hcZ G lam := by
      simp only [hcPMF, ← Finset.sum_div]
    have hR_den : marginal2 (hcPMF G lam) a a' false true =
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
          σ a = false ∧ σ a' = true ∧ True), hcWeight G lam σ) / hcZ G lam := by
      simp only [marginal2, hcPMF, ← Finset.sum_div, and_true]
    rw [hL_num, hL_den, div_div_div_cancel_right₀ hZG'.ne', hR_num, hR_den,
      div_div_div_cancel_right₀ hZG.ne']
    have hbn : (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ σ a' = true ∧ ∀ i : Fin d, σ (b i) = x i), hcWeight G lam σ) =
        lam * ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (p.2 i) = false) ∧ ∀ i : Fin d, ρ (p.1 i) = x i),
          hcWeight G' lam ρ := by convert hbij_num
    have hbd : (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ σ a' = true ∧ True), hcWeight G lam σ) =
        lam * ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (p.2 i) = false) ∧ True), hcWeight G' lam ρ := by convert hbij_den
    rw [hbn, hbd, mul_div_mul_left _ _ hlam.ne']
  -- Express difference via `-spinCovFn (ν) (g_b b) (a', true)` divided by `a'` occ.
  have hE : spinExpect (ν) (g_b b) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ ∀ i : Fin d, σ (b i) = x i), hcPMF G lam σ) /
      (1 - hcOccProb G lam a) := by
    dsimp only [spinExpect]; simp_rw [hν_eq, hg_b_eq]
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by dsimp only [a]; split_ifs <;> simp_all
  have hm1_a' : marginal1 (ν) a' true =
      marginal2 (hcPMF G lam) a a' false true / (1 - hcOccProb G lam a) := by
    dsimp only [marginal1, marginal2]; simp_rw [hν_eq]
    rw [Finset.sum_div, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by dsimp only [a]; split_ifs <;> simp_all
  have hm1_a'_ge : c2 ≤ marginal1 (ν) a' true := by
    rw [hm1_a']
    have h1a_le1 : 1 - hcOccProb G lam a ≤ 1 := by
      have : 0 ≤ hcOccProb G lam a :=
        Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF G hlam.le).1 _
      linarith
    exact hm2_ge.trans ((le_div_iff₀ h1a_pos).mpr (by nlinarith [hm2_pos]))
  have hm1_a'_pos : 0 < marginal1 (ν) a' true := lt_of_lt_of_le hc2_pos hm1_a'_ge
  have hcov_eq : spinCovFn (ν) (g_b b) (a', true) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ σ a' = true ∧ ∀ i : Fin d, σ (b i) = x i), hcPMF G lam σ) /
        (1 - hcOccProb G lam a) -
      spinExpect (ν) (g_b b) * marginal1 (ν) a' true := by
    have h1 : spinCovFn (ν) (g_b b) (a', true) =
        (∑ σ : Fin n → Bool, ν σ * g_b b σ *
          (if σ a' = true then (1 : ℝ) else 0)) -
        spinExpect (ν) (g_b b) * marginal1 (ν) a' true := by
      dsimp only [spinCovFn]
      have hsub : ∀ σ : Fin n → Bool,
          ν σ * (g_b b σ - spinExpect (ν) (g_b b)) *
            ((if σ a' = true then (1 : ℝ) else 0) - marginal1 (ν) a' true) =
          ν σ * g_b b σ * (if σ a' = true then (1 : ℝ) else 0) -
          spinExpect (ν) (g_b b) *
            (ν σ * (if σ a' = true then (1 : ℝ) else 0)) -
          marginal1 (ν) a' true * (ν σ * g_b b σ) +
          spinExpect (ν) (g_b b) * marginal1 (ν) a' true * ν σ :=
        fun _ => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hν_pmf.2]
      have hm1' : ∑ σ : Fin n → Bool, ν σ * (if σ a' = true then (1 : ℝ) else 0) =
          marginal1 (ν) a' true := by
        rw [marginal1, Finset.sum_filter]
        exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      rw [hm1']; change _ - _ - _ * spinExpect (ν) (g_b b) + _ = _; ring
    rw [h1]; congr 1
    simp_rw [hν_eq, hg_b_eq]; rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by dsimp only [a]; split_ifs <;> simp_all
  have hdiff_eq : (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ σ a' = true ∧ ∀ i : Fin d, σ (b i) = x i), hcPMF G lam σ) /
        marginal2 (hcPMF G lam) a a' false true -
        spinExpect (ν) (g_b b) =
      spinCovFn (ν) (g_b b) (a', true) / marginal1 (ν) a' true := by
    rw [hcov_eq, sub_div, mul_div_cancel_right₀ _ hm1_a'_pos.ne', hm1_a',
      div_div_div_cancel_right₀ h1a_pos.ne']
  -- Check `b ∈ nbhdOrds`.
  have hb_mem : b ∈ nbhdOrds := by
    rw [hnbhd_eq]
    have hBC' := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i j hij => hBC'.1 ((cavEmb n).injective (τ.injective hij)), fun w => ?_⟩
    constructor
    · intro haw
      have hne_r1 : τ.symm w ≠ cavRoot1 hn := fun h => by
        have hw : w = a := by rw [← τ.apply_symm_apply w, h]
        exact G.loopless.irrefl a (hw ▸ haw)
      have hne_r2 : τ.symm w ≠ cavRoot2 hn := fun h => by
        have hw : w = a' := by rw [← τ.apply_symm_apply w, h]
        exact hdist.2.1 (hw ▸ haw)
      have hlt : (τ.symm w).1 < n - 2 := by
        have h1 : (τ.symm w).1 < n := (τ.symm w).2
        have h2 : (τ.symm w).1 ≠ n - 2 := fun h' => hne_r1 (Fin.ext h')
        have h3 : (τ.symm w).1 ≠ n - 1 := fun h' => hne_r2 (Fin.ext h')
        omega
      have hw_eq : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
        rw [show cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w from Fin.ext rfl, τ.apply_symm_apply]
      rw [← hw_eq] at haw
      rcases (hBC'.2.1 ⟨(τ.symm w).1, hlt⟩).mp haw with ⟨i, hi⟩
      exact ⟨i, by dsimp only [b]; rw [hi, hw_eq]⟩
    · rintro ⟨i, rfl⟩
      exact (hBC'.2.1 (p.1 i)).mpr ⟨i, rfl⟩
  rw [hpG'_eq, ← hE, abs_sub_comm, hdiff_eq, abs_div, abs_of_pos hm1_a'_pos, div_eq_mul_one_div,
    mul_comm]
  calc (1 / marginal1 (ν) a' true) * |spinCovFn (ν) (g_b b) (a', true)|
      ≤ (1 / c2) * |spinCovFn (ν) (g_b b) (a', true)| :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc2_pos hm1_a'_ge) (abs_nonneg _)
    _ ≤ ((1 / c2) * ∑ b' ∈ nbhdOrds, |spinCovFn ν (g_b b') (a', true)|) := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun b' => |spinCovFn (ν) (g_b b') (a', true)|)
          (fun _ _ => abs_nonneg _) hb_mem) (by positivity)

/-- **Eq. (27) bridge**: conditioning `μ_{G - a}` on `σ_{a'} = 1` (equal to `μ_{G'}(· | σ_C = 0)`
by `hc_cavity_weight_bijection`) changes the law of `σ_B` by `o(1)` in `L¹`. -/
theorem hc_delete_root_cond_a'_approx {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) (x : Fin d → Bool) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          let a := τ (cavRoot1 hn)
          let G' := cavityGraph G τ B C
          let pGa := (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
            σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (B i))) = x i), hcPMF G lam σ) /
            (1 - hcOccProb G lam a)
          let pG' := (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            (∀ i : Fin d, ρ (B i) = x i) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ) /
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ)
          |pGa - pG'|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  have hw_nn : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Bool),
      0 ≤ (normConfigWeight (hardcoreKernel d) G (α : ℂ) σ).re :=
    Filter.Eventually.of_forall fun _ G σ => hc_normConfigWeight_re_nonneg d G hα hα2 σ
  have hop := isReplicaSymmetric_implies_covOpNorm (hardcoreKernel d) hd α hw_nn hrs
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, max 4 (2 * (1 + d + d ^ 2 + d ^ 3)) ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨max 4 (2 * (1 + d + d ^ 2 + d ^ 3)), fun _ h => h⟩)
  set c2 : ℝ := lam / (1 + lam) ^ (d + 2)
  have hc2_pos : 0 < c2 := by positivity
  set K0 : ℝ := (2 * ((d ^ d : ℕ) : ℝ) / c2) * Real.sqrt (1 + lam)
  have hK0_nn : 0 ≤ K0 := by positivity
  have hlim : Tendsto (fun n : ℕ => K0 * Real.sqrt
      (∫ G, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ) ∂rrgMeasure d n))
      (admissibleFilter d) (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt
        (∫ G, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ) ∂rrgMeasure d n))
        (admissibleFilter d) (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hop
    simpa only [Real.sqrt_zero, mul_zero] using hsq.const_mul K0
  refine squeeze_zero' ?_ ?_ hlim
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact cavityCoupledExpect_nonneg hn fun _ _ _ _ _ _ => abs_nonneg _
    · simp [hn]
  · filter_upwards [hmrn_ev, hbig] with n hmrn hn_big
    have hn : 2 ≤ n := by omega
    simp only [hn, ↓reduceDIte]
    rcases hmrn hn with ⟨hne, _, _, _, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    -- Define extended conditional PMF `ν_ext G u` on all of `Fin n` and neighborhood orderings.
    let ν_ext (G : SimpleGraph (Fin n)) (u : Fin n) : (Fin n → Bool) → ℝ := fun σ =>
      if σ u = false then hcPMF G lam σ / (1 - hcOccProb G lam u) else 0
    let nbhdOrds (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin d → Fin n) :=
      Finset.univ.filter fun b => Function.Injective b ∧ ∀ w : Fin n, G.Adj u w ↔ ∃ i, b i = w
    let g_b (b : Fin d → Fin n) : (Fin n → Bool) → ℝ :=
      fun σ => if ∀ i : Fin d, σ (b i) = x i then 1 else 0
    let F : SimpleGraph (Fin n) → Fin n → Fin n → ℝ := fun G u v =>
      (1 / c2) * ∑ b ∈ nbhdOrds G u, |spinCovFn (ν_ext G u) (g_b b) (v, true)|
    have hν_props : ∀ (G : SimpleGraph (Fin n)) (u : Fin n),
        0 < 1 - hcOccProb G lam u ∧ IsSpinPMF (ν_ext G u) ∧
        ∀ σ, ν_ext G u σ ≤ (1 + lam) * hcPMF G lam σ := fun G u => by
      have h1u_ge : 1 / (1 + lam) ≤ 1 - hcOccProb G lam u := by
        have := hcOccProb_le G hlam.le u
        have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
        linarith
      have h1u_pos : 0 < 1 - hcOccProb G lam u := lt_of_lt_of_le (by positivity) h1u_ge
      have hinv_le : 1 / (1 - hcOccProb G lam u) ≤ 1 + lam := by
        rw [div_le_iff₀ h1u_pos]
        have := mul_le_mul_of_nonneg_left h1u_ge h1lam.le
        rwa [mul_one_div_cancel h1lam.ne'] at this
      have hsum_f : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => σ u = false),
          hcPMF G lam σ = 1 - hcOccProb G lam u := by
        have htot : ∑ a : Bool, marginal1 (hcPMF G lam) u a = 1 := by
          simp only [marginal1]
          rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n → Bool => σ u)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _), (isSpinPMF_hcPMF G hlam.le).2]
        rw [Fintype.sum_bool] at htot; dsimp only [marginal1] at htot
        rw [hcOccProb, marginal1]; linarith
      refine ⟨h1u_pos, ⟨fun σ => by
        dsimp only [ν_ext]; split_ifs
        · exact div_nonneg ((isSpinPMF_hcPMF G hlam.le).1 σ) h1u_pos.le
        · exact le_rfl, ?_⟩, fun σ => by
        dsimp only [ν_ext]; split_ifs
        · rw [div_eq_mul_one_div, mul_comm]
          exact mul_le_mul_of_nonneg_right hinv_le ((isSpinPMF_hcPMF G hlam.le).1 σ)
        · exact mul_nonneg h1lam.le ((isSpinPMF_hcPMF G hlam.le).1 σ)⟩
      dsimp only [ν_ext]; rw [← Finset.sum_filter, ← Finset.sum_div, hsum_f, div_self h1u_pos.ne']
    have hpt : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
        let a := τ (cavRoot1 hn)
        let G' := cavityGraph G τ p.1 p.2
        let pGa := (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
          σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (p.1 i))) = x i), hcPMF G lam σ) /
          (1 - hcOccProb G lam a)
        let pG' := (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (p.1 i) = x i) ∧ ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ) /
          (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ)
        |pGa - pG'| ≤ F G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) := fun G hG τ hτ p hp =>
      hc_delete_root_cond_a'_pt hn hlam rfl hc2_pos x hG hτ hp (fun _ => rfl)
        (hν_props G (τ (cavRoot1 hn))).1 (hν_props G (τ (cavRoot1 hn))).2.1 rfl (fun _ _ => rfl)
    refine (cavityCoupledExpect_mono hn
      (Φ₂ := fun G τ _ _ => F G (τ (cavRoot1 hn)) (τ (cavRoot2 hn))) hpt).trans ?_
    refine (cavityCoupledExpect_root_pair_le (d := d) hn hne (by omega) (g := F)
      (fun G u v => mul_nonneg (one_div_nonneg.mpr hc2_pos.le)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans ?_
    -- Bound `2 * 𝔼_G[(1/n²) ∑_{u, v} F G u v]` via `covOpNorm_le_of_density_le`.
    rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne]
    have hG_bd : ∀ G ∈ regGraphs d n,
        (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, F G u v ≤
        (((d ^ d : ℕ) : ℝ) / c2) * Real.sqrt (1 + lam) *
          Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
      intro G hG
      have heq_gibbs : hcPMF G lam = gibbsProb (hardcoreKernel d) G α :=
        (hcPMF_eq_gibbsProb (by omega : 1 ≤ d) (mem_regGraphs.mp hG) hα hα2).2
      have hu_bd : ∀ u : Fin n, (1 / (n : ℝ)) * ∑ v : Fin n, F G u v ≤
          (((d ^ d : ℕ) : ℝ) / c2) * Real.sqrt (1 + lam) *
            Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := fun u => by
        rcases hν_props G u with ⟨_, hν_pmf, hν_le⟩
        have hcov_le : covOpNorm (ν_ext G u) ≤
            (1 + lam) * covOpNorm (gibbsProb (hardcoreKernel d) G α) := by
          rw [← heq_gibbs]
          exact covOpNorm_le_of_density_le (isSpinPMF_hcPMF G hlam.le) hν_pmf h1lam.le hν_le
        have hcard_b : #(nbhdOrds G u) ≤ d ^ d := by
          have hsub : nbhdOrds G u ⊆ Fintype.piFinset (fun _ : Fin d => G.neighborFinset u) :=
            fun b hb => Fintype.mem_piFinset.mpr fun i =>
              (G.mem_neighborFinset u (b i)).mpr
                ((Finset.mem_filter.mp hb).2.2 (b i) |>.mpr ⟨i, rfl⟩)
          calc #(nbhdOrds G u) ≤ #(Fintype.piFinset (fun _ : Fin d => G.neighborFinset u)) :=
                Finset.card_le_card hsub
            _ = d ^ d := by
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  mem_regGraphs_iff_card.mp hG u]
        have hb_bd : ∀ b ∈ nbhdOrds G u,
            (1 / (n : ℝ)) * ∑ v : Fin n, |spinCovFn (ν_ext G u) (g_b b) (v, true)| ≤
            Real.sqrt (1 + lam) *
              Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := fun b _ => by
          have hvar : spinVar (ν_ext G u) (g_b b) ≤ 1 := by
            have hE0 : 0 ≤ spinExpect (ν_ext G u) (g_b b) :=
              Finset.sum_nonneg fun σ _ =>
                mul_nonneg (hν_pmf.1 σ) (by dsimp [g_b]; split_ifs <;> norm_num)
            have hE1 : spinExpect (ν_ext G u) (g_b b) ≤ 1 :=
              (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
                (show g_b b σ ≤ 1 by dsimp [g_b]; split_ifs <;> norm_num) (hν_pmf.1 σ)).trans_eq
                (by simp [hν_pmf.2])
            calc spinVar (ν_ext G u) (g_b b)
                ≤ ∑ σ : Fin n → Bool, ν_ext G u σ * 1 := Finset.sum_le_sum fun σ _ =>
                  mul_le_mul_of_nonneg_left (by
                    have hg0 : 0 ≤ g_b b σ := by dsimp [g_b]; split_ifs <;> norm_num
                    have hg1 : g_b b σ ≤ 1 := by dsimp [g_b]; split_ifs <;> norm_num
                    nlinarith) (hν_pmf.1 σ)
              _ = 1 := by simp [hν_pmf.2]
          have hsum_sq : ∑ v : Fin n, (spinCovFn (ν_ext G u) (g_b b) (v, true)) ^ 2 ≤
              (1 + lam) * covOpNorm (gibbsProb (hardcoreKernel d) G α) := by
            have h1 : ∑ v : Fin n, (spinCovFn (ν_ext G u) (g_b b) (v, true)) ^ 2 ≤
                ∑ q : Fin n × Bool, (spinCovFn (ν_ext G u) (g_b b) q) ^ 2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_le_sum fun v _ => ?_
              rw [Fintype.sum_bool]
              linarith [sq_nonneg (spinCovFn (ν_ext G u) (g_b b) (v, false))]
            calc _ ≤ spinVar (ν_ext G u) (g_b b) * covOpNorm (ν_ext G u) :=
                  h1.trans (sum_sq_spinCovFn_le hν_pmf (g_b b))
              _ ≤ 1 * ((1 + lam) * covOpNorm (gibbsProb (hardcoreKernel d) G α)) :=
                  mul_le_mul hvar hcov_le (covOpNorm_nonneg _) zero_le_one
              _ = _ := one_mul _
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun _ => (1 : ℝ)) (fun v => |spinCovFn (ν_ext G u) (g_b b) (v, true)|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, sq_abs] at hcs
          rw [← Real.sqrt_mul h1lam.le]
          refine Real.le_sqrt_of_sq_le ?_
          rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hn_pos 2)]
          calc (∑ v : Fin n, |spinCovFn (ν_ext G u) (g_b b) (v, true)|) ^ 2
              ≤ (n : ℝ) * ∑ v : Fin n, (spinCovFn (ν_ext G u) (g_b b) (v, true)) ^ 2 := hcs
            _ ≤ (n : ℝ) * ((1 + lam) * covOpNorm (gibbsProb (hardcoreKernel d) G α)) :=
                mul_le_mul_of_nonneg_left hsum_sq hn_pos.le
            _ = (1 + lam) * (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) *
                  (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
        dsimp only [F]
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / (n : ℝ)), mul_assoc,
          Finset.mul_sum]
        calc (1 / c2) * ∑ b ∈ nbhdOrds G u,
              (1 / (n : ℝ)) * ∑ v : Fin n, |spinCovFn (ν_ext G u) (g_b b) (v, true)|
            ≤ (1 / c2) * ∑ _b ∈ nbhdOrds G u,
                (Real.sqrt (1 + lam) *
                  Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb_bd) (by positivity)
          _ = ((#(nbhdOrds G u) : ℝ) / c2) * Real.sqrt (1 + lam) *
                Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (((d ^ d : ℕ) : ℝ) / c2) * Real.sqrt (1 + lam) *
                Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_b) hc2_pos.le)
                (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      calc (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, F G u v
          = (1 / (n : ℝ)) * ∑ u : Fin n, (1 / (n : ℝ)) * ∑ v : Fin n, F G u v := by
            rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div, sq]
        _ ≤ (1 / (n : ℝ)) * ∑ _u : Fin n, ((((d ^ d : ℕ) : ℝ) / c2) * Real.sqrt (1 + lam) *
              Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hu_bd u) (by positivity)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              one_div_mul_cancel hn_pos.ne', one_mul]
    set s := regGraphs d n
    have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
      (fun G => Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)))
    have hsq_rhs : ((1 / (#s : ℝ)) * ∑ G ∈ s,
        Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) ≤
        Real.sqrt ((1 / (#s : ℝ)) * ∑ G ∈ s,
          covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsq_sum : ∑ G ∈ s,
          (Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) ^ 2 =
          ∑ G ∈ s, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ) :=
        Finset.sum_congr rfl fun G _ => Real.sq_sqrt
          (div_nonneg (covOpNorm_nonneg _) (Nat.cast_nonneg n))
      rw [hsq_sum] at hcs
      rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hs_pos 2)]
      calc (∑ G ∈ s, Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) ^ 2
          ≤ (#s : ℝ) * ∑ G ∈ s, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ) := hcs
        _ = ((#s : ℝ)⁻¹ * ∑ G ∈ s, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) *
              (#s : ℝ) ^ 2 := by field_simp [hs_pos.ne']
    calc 2 * ((1 / (#s : ℝ)) * ∑ G ∈ s, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, F G u v)
        ≤ 2 * ((1 / (#s : ℝ)) * ∑ G ∈ s,
            ((((d ^ d : ℕ) : ℝ) / c2) * Real.sqrt (1 + lam) *
              Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hG_bd)
            (by positivity)) zero_le_two
      _ = K0 * ((1 / (#s : ℝ)) * ∑ G ∈ s,
            Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) := by
          rw [← Finset.mul_sum]; dsimp only [K0]; ring
      _ ≤ K0 * Real.sqrt ((1 / (#s : ℝ)) * ∑ G ∈ s,
            covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_rhs hK0_nn

end NeighborFactorization

end Papers.arxiv_2610_40510
