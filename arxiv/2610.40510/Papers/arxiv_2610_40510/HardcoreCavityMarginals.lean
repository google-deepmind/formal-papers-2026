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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardcore Cavity Marginal Estimates (Fact 4.8 and Eq. 16)

Formalizes reference endpoint uniformity, **Fact 4.8** (`fact:cavity-marginal-estimates`), and the
free-energy increment formula **Eq. (16)** (`eq:cavity-marginal-increment`) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 3. Reference Endpoint Uniformity, Fact 4.8, and Eq. (16) -/

section MarginalEstimates

private lemma cavRoot_ne' {n : ℕ} (hn : 2 ≤ n) : cavRoot1 hn ≠ cavRoot2 hn := fun h => by
  have := congrArg Fin.val h; simp [cavRoot1, cavRoot2] at this; omega

private lemma eq_cavRoot2' {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (hx : ¬ x.1 < n - 2)
    (hx1 : x ≠ cavRoot1 hn) : x = cavRoot2 hn := by
  apply Fin.ext; simp only [cavRoot2]
  have hlt : x.1 < n := x.2
  have hne : x.1 ≠ n - 2 := fun h => hx1 (Fin.ext h)
  omega

/-- Under `cavityRefExpect d m`, selecting one chosen endpoint `s i` (head or tail) from each of
the `d` independent uniform directed edges yields `d` independent uniform vertices of `H`. -/
theorem cavityRefExpect_select_endpoints {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hne : (regGraphs d m).Nonempty) (s : Fin d → Bool)
    (f : SimpleGraph (Fin m) → (Fin d → Fin m) → ℝ) :
    cavityRefExpect d m (fun H e => f H (fun i => if s i then (e i).1 else (e i).2)) =
      ∫ H, (1 / ((m : ℝ) ^ d)) * ∑ v : Fin d → Fin m, f H v ∂rrgMeasure d m := by
  classical
  rw [cavityRefExpect, integral_rrgMeasure_eq_avg hne, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (regGraphs d m))]
  · refine Finset.sum_congr rfl fun H hH => ?_
    let E : Finset (Fin d → Fin m × Fin m) := Fintype.piFinset fun _ : Fin d => dirEdges H
    have hsum : ∑ e : Fin d → Fin m × Fin m,
        cavityRefPMF d m H e * f H (fun i => if s i then (e i).1 else (e i).2) =
        (1 / ((#(regGraphs d m) : ℝ) * (((d : ℝ) * (m : ℝ)) ^ d))) *
          ∑ e ∈ E, f H (fun i => if s i then (e i).1 else (e i).2) := by
      rw [Finset.mul_sum]
      have hE_eq : E = Finset.univ.filter fun e : Fin d → Fin m × Fin m =>
          ∀ i : Fin d, H.Adj (e i).1 (e i).2 := by
        ext e; simp [E, dirEdges, Fintype.mem_piFinset]
      rw [hE_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [cavityRefPMF, hH, true_and]; split_ifs <;> simp
    let proj : (Fin d → Fin m × Fin m) → (Fin d → Fin m) :=
      fun e i => if s i then (e i).1 else (e i).2
    have hfib : ∑ e ∈ E, f H (proj e) = ((d : ℝ) ^ d) * ∑ v : Fin d → Fin m, f H v := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := proj)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcard_fib : #(E.filter fun e => proj e = v) = d ^ d := by
        let nbrs := Fintype.piFinset fun i : Fin d => H.neighborFinset (v i)
        have hbij : #(E.filter fun e => proj e = v) = #nbrs :=
          Finset.card_nbij (fun e i => if s i then (e i).2 else (e i).1)
            (fun e he => by
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heE, hproj⟩
              refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
                (H.mem_neighborFinset _ _).mpr ?_)
              have hadj := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp heE i)).2
              have hvi := congrFun hproj i; dsimp only [proj] at hvi
              cases hsi : s i <;> simp only [hsi, ↓reduceIte] at hvi ⊢
              · rw [← hvi]; exact hadj.symm
              · rw [← hvi]; exact hadj)
            (fun e₁ he₁ e₂ he₂ heq => funext fun i => by
              have h1 := congrFun (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2 i
              have h2 := congrFun (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2 i
              have h3 := congrFun heq i
              dsimp only [proj] at h1 h2
              cases hsi : s i <;> simp only [hsi, ↓reduceIte] at h1 h2 h3
              · exact Prod.ext h3 (h1.trans h2.symm)
              · exact Prod.ext (h1.trans h2.symm) h3)
            (fun w hw => ⟨fun i => if s i then (v i, w i) else (w i, v i),
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hadj := (H.mem_neighborFinset (v i) (w i)).mp
                    (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hw) i)
                  cases hsi : s i <;> simp [hadj, hadj.symm]⟩,
                funext fun i => by cases hsi : s i <;> simp [proj, hsi]⟩),
              funext fun i => by cases hsi : s i <;> simp [hsi]⟩)
        rw [hbij, Fintype.card_piFinset,
          Finset.prod_congr rfl fun i _ => mem_regGraphs_iff_card.mp hH (v i),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
        Finset.sum_const, hcard_fib, nsmul_eq_mul, Nat.cast_pow]
    rw [hsum, hfib]
    have hd0 : (d : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hm0 : (m : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hG0 : (#(regGraphs d m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    rw [mul_pow]; field_simp [hd0, hm0, hG0]
  · intro H _ hH
    exact Finset.sum_eq_zero fun e _ => by simp [cavityRefPMF, hH]

/-- Elementary Lipschitz bound for `Real.log` on `[c, ∞)` (`c > 0`):
`|log x - log y| ≤ c⁻¹ * |x - y|`. -/
private lemma abs_log_sub_log_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ (1 / c) * |x - y| := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hy0 : 0 < y := lt_of_lt_of_le hc hy
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x]
    exact this hy hx hy0 hx0 (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx0 hle)),
    abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub, ← Real.log_div hy0.ne' hx0.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h2 : y / x - 1 = (y - x) / x := by field_simp [hx0.ne']
  rw [h2] at h1
  exact h1.trans (by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc hx) (sub_nonneg.mpr hle))

/-- Part 1 of Fact 4.8 (`fact:cavity-marginal-estimates`). -/
private lemma hc_cavity_marginal_est1 {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ)) -
        (d : ℝ) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v)
          ∂rrgMeasure d n
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  have hw_nn : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Bool),
      0 ≤ (normConfigWeight (hardcoreKernel d) G (α : ℂ) σ).re :=
    Filter.Eventually.of_forall fun _ G σ => hc_normConfigWeight_re_nonneg d G hα hα2 σ
  obtain ⟨K_c, hKc_pos, hcomp⟩ := cavity_increment_comparison hd
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, max 4 (2 * (1 + d + d ^ 2 + d ^ 3)) ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨max 4 (2 * (1 + d + d ^ 2 + d ^ 3)), fun _ h => h⟩)
  have hkpt := (isReplicaSymmetric_kPoint_factorization (hardcoreKernel d) hd α hw_nn hrs
    (k := d) (by omega)).comp (tendsto_sub_two_admissibleFilter hd)
  have hocc := hc_cavity_switch_occ_stability hd hα hα2 hrs
  set c1 : ℝ := 1 / (1 + lam) ^ d
  have hc1_pos : 0 < c1 := by positivity
  set M1 : ℝ := (d : ℝ) * Real.log (1 + lam)
  have hM1_nn : 0 ≤ M1 := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  have hbound_log : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) (C : Fin d → Fin m),
      c1 ≤ ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool => ∀ i : Fin d, ρ (C i) = false),
        hcPMF H lam ρ ∧
      |Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
          ∀ i : Fin d, ρ (C i) = false), hcPMF H lam ρ)| ≤ M1 := by
    intro m H C
    have hge := hcPMF_vacant_set_ge H hlam.le (Finset.univ.image C)
    have hcard : (Finset.univ.image C).card ≤ d := Finset.card_image_le.trans_eq (by simp)
    have hlo : c1 ≤ ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
        ∀ i : Fin d, ρ (C i) = false), hcPMF H lam ρ := by
      refine (div_le_div_of_nonneg_left zero_le_one (pow_pos h1lam _)
        (pow_le_pow_right₀ (by linarith) hcard)).trans (hge.trans_eq ?_)
      exact Finset.sum_congr (by ext ρ; simp) fun _ _ => rfl
    have hhi : ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin m → Bool =>
        ∀ i : Fin d, ρ (C i) = false), hcPMF H lam ρ ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => (isSpinPMF_hcPMF H hlam.le).1 _).trans_eq (isSpinPMF_hcPMF H hlam.le).2
    refine ⟨hlo, ?_⟩
    rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le hc1_pos hlo).le hhi), neg_le]
    have hlog_c1 : Real.log c1 = -M1 := by
      dsimp only [c1, M1]; rw [one_div, Real.log_inv, Real.log_pow]
    linarith [Real.log_le_log hc1_pos hlo]
  -- Show `|diff_n| ≤ err1_n + err2_n + err3_n + err4_n → 0`.
  have hlim : Tendsto (fun n : ℕ =>
      (4 * K_c * M1 + 4 * M1) / (n : ℝ) +
      (2 * (1 + lam) ^ d) * ∫ H, avgKPointTV (gibbsProb (hardcoreKernel d) H α) d
        ∂rrgMeasure d (n - 2) +
      (2 * (d : ℝ) * (1 + lam)) * (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn
        (fun G τ B C => (1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ B C) lam u|) else 0))
      (admissibleFilter d) (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (4 * K_c * M1 + 4 * M1) / (n : ℝ))
        (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (4 * K_c * M1 + 4 * M1)).mono_left
        (inf_le_left : admissibleFilter d ≤ Filter.atTop)
    have hb : Tendsto (fun n : ℕ => (2 * (1 + lam) ^ d) *
        ∫ H, avgKPointTV (gibbsProb (hardcoreKernel d) H α) d ∂rrgMeasure d (n - 2))
        (admissibleFilter d) (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using hkpt.const_mul (2 * (1 + lam) ^ d)
    have hc : Tendsto (fun n : ℕ => (2 * (d : ℝ) * (1 + lam)) *
        (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
          (1 / (n : ℝ)) * ∑ u : Fin (n - 2),
            |hcOccProb G lam (τ (cavEmb n u)) -
              hcOccProb (cavityGraph G τ B C) lam u|) else 0))
        (admissibleFilter d) (𝓝 0) := by
      simpa only [mul_zero] using hocc.const_mul (2 * (d : ℝ) * (1 + lam))
    simpa only [add_zero] using (ha.add hb).add hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [hcomp, hmrn_ev, hbig] with n hcomp_n hmrn hn_big
  have hn : 2 ≤ n := by omega
  simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
  rcases hcomp_n hn with ⟨hK_supp, hK_mass, hK_rn⟩
  rcases hmrn hn with ⟨hne, hne2, hvp, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - 2) by omega)
  let Ψ : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ := fun H e =>
    Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
      ∀ i : Fin d, ρ (e i).2 = false), hcPMF H lam ρ)
  -- Step 1a: `𝕄_n` to `ℝ_{n-2}` via Lemma 4.7.
  have h1 := cavity_expect_diff_le hn K_c M1 hM1_nn hK_supp hK_mass hK_rn
    (by omega) (by omega) hne2 (Ψ := Ψ) fun H e => (hbound_log H (fun i => (e i).2)).2
  -- Step 1b: under `ℝ_{n-2}`, `c_1, …, c_d` are uniform; replace joint via `avgKPointTV`.
  have href_eq : cavityRefExpect d (n - 2) Ψ =
      ∫ H, (1 / (((n - 2 : ℕ) : ℝ) ^ d)) * ∑ v : Fin d → Fin (n - 2),
        Real.log (marginalK (hcPMF H lam) v (fun _ => false)) ∂rrgMeasure d (n - 2) :=
    cavityRefExpect_select_endpoints (by omega) (by omega) hne2 (fun _ => false)
      (fun H v => Real.log (marginalK (hcPMF H lam) v (fun _ => false)))
  have hprod_avg : (d : ℝ) * ∫ H, (1 / ((n - 2 : ℕ) : ℝ)) *
      ∑ u : Fin (n - 2), Real.log (1 - hcOccProb H lam u) ∂rrgMeasure d (n - 2) =
      ∫ H, (1 / (((n - 2 : ℕ) : ℝ) ^ d)) * ∑ v : Fin d → Fin (n - 2),
        Real.log (prodMarginal1 (hcPMF H lam) v (fun _ => false)) ∂rrgMeasure d (n - 2) := by
    rw [integral_rrgMeasure_eq_avg hne2, integral_rrgMeasure_eq_avg hne2, mul_left_comm,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun H _ => ?_
    have h1m : ∀ u : Fin (n - 2), marginal1 (hcPMF H lam) u false = 1 - hcOccProb H lam u := by
      intro u
      have hsum : ∑ a : Bool, marginal1 (hcPMF H lam) u a = 1 := by
        simp only [marginal1]
        rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin (n - 2) → Bool => σ u)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _), (isSpinPMF_hcPMF H hlam.le).2]
      rw [Fintype.sum_bool] at hsum; rw [hcOccProb]; linarith
    have hlog_prod : ∀ v : Fin d → Fin (n - 2),
        Real.log (prodMarginal1 (hcPMF H lam) v (fun _ => false)) =
          ∑ i : Fin d, Real.log (1 - hcOccProb H lam (v i)) := fun v => by
      rw [prodMarginal1, Real.log_prod fun i _ => by
        rw [h1m]; have := hcOccProb_le H hlam.le (v i)
        have : 1 / (1 + lam) ≤ 1 - hcOccProb H lam (v i) := by
          have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
          linarith
        exact (lt_of_lt_of_le (by positivity) this).ne']
      exact Finset.sum_congr rfl fun i _ => by rw [h1m]
    simp_rw [hlog_prod]; rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin d, ∑ v : Fin d → Fin (n - 2), Real.log (1 - hcOccProb H lam (v i)) =
        ((n - 2 : ℕ) : ℝ) ^ (d - 1) * ∑ u : Fin (n - 2), Real.log (1 - hcOccProb H lam u) := by
      intro i
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun v : Fin d → Fin (n - 2) => v i) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfib : #((Finset.univ : Finset (Fin d → Fin (n - 2))).filter fun v => v i = u) =
          (n - 2) ^ (d - 1) := by
        let rest := (Finset.univ : Finset ({j : Fin d // j ≠ i} → Fin (n - 2)))
        have hbij := Finset.card_nbij
          (s := (Finset.univ : Finset (Fin d → Fin (n - 2))).filter fun v => v i = u)
          (t := rest) (fun v (j : {j : Fin d // j ≠ i}) => v j.1)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          (fun v₁ hv₁ v₂ hv₂ heq => funext fun j => by
            by_cases hj : j = i
            · exact hj ▸ ((Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2.symm)
            · exact congrFun heq ⟨j, hj⟩)
          (fun r _ => ⟨fun j => if h : j = i then u else r ⟨j, h⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩),
            funext fun ⟨j, hj⟩ => by simp [hj]⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
        Finset.sum_const, hfib, nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : ((n - 2 : ℕ) : ℝ) ^ d = ((n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hpow]; field_simp [hn2_pos.ne', (pow_pos hn2_pos (d - 1)).ne']
  have h2 : |cavityRefExpect d (n - 2) Ψ - (d : ℝ) * ∫ H, (1 / ((n - 2 : ℕ) : ℝ)) *
      ∑ u : Fin (n - 2), Real.log (1 - hcOccProb H lam u) ∂rrgMeasure d (n - 2)| ≤
      (2 * (1 + lam) ^ d) * ∫ H, avgKPointTV (gibbsProb (hardcoreKernel d) H α) d
        ∂rrgMeasure d (n - 2) := by
    rw [href_eq, hprod_avg, integral_rrgMeasure_eq_avg hne2, integral_rrgMeasure_eq_avg hne2,
      integral_rrgMeasure_eq_avg hne2, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity), mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun H hH => ?_)) (by positivity)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    have heq_gibbs : hcPMF H lam = gibbsProb (hardcoreKernel d) H α :=
      (hcPMF_eq_gibbsProb (by omega : 1 ≤ d) (mem_regGraphs.mp hH) hα hα2).2
    rw [avgKPointTV, ← heq_gibbs, Fintype.card_fin, mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v _ => ?_)) (by positivity)
    have hlo1 : c1 ≤ marginalK (hcPMF H lam) v (fun _ => false) := (hbound_log H v).1
    have hlo2 : c1 ≤ prodMarginal1 (hcPMF H lam) v (fun _ => false) := by
      dsimp only [c1, prodMarginal1]
      have h1f : ∀ i : Fin d, 1 / (1 + lam) ≤ marginal1 (hcPMF H lam) (v i) false := fun i => by
        have := hcPMF_vacant_set_ge H hlam.le {v i}
        simpa [marginal1] using this
      calc 1 / (1 + lam) ^ d = ∏ _i : Fin d, (1 / (1 + lam)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
        _ ≤ ∏ i : Fin d, marginal1 (hcPMF H lam) (v i) false :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h1f i
    have hlog_lip := abs_log_sub_log_le hc1_pos hlo1 hlo2
    have htv_le : |marginalK (hcPMF H lam) v (fun _ => false) -
        prodMarginal1 (hcPMF H lam) v (fun _ => false)| ≤
        2 * tvDist (marginalK (hcPMF H lam) v) (prodMarginal1 (hcPMF H lam) v) := by
      rw [tvDist, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      exact Finset.single_le_sum
        (f := fun a : Fin d → Bool =>
          |marginalK (hcPMF H lam) v a - prodMarginal1 (hcPMF H lam) v a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have hinv_c1 : 1 / c1 = (1 + lam) ^ d := by dsimp only [c1]; rw [one_div_one_div]
    rw [hinv_c1] at hlog_lip
    exact hlog_lip.trans ((mul_le_mul_of_nonneg_left htv_le (by positivity)).trans_eq (by ring))
  -- Step 1c: switch `d * 𝔼_{H ∼ 𝒢_{n-2,d}}[avg log(1 - p_H)]` to `d * 𝔼_G[avg log(1 - p_G)]`.
  let g1 : SimpleGraph (Fin (n - 2)) → ℝ := fun H =>
    (d : ℝ) * ((1 / ((n - 2 : ℕ) : ℝ)) * ∑ u : Fin (n - 2), Real.log (1 - hcOccProb H lam u))
  have hg1_bd : ∀ H, |g1 H| ≤ M1 := fun H => by
    dsimp only [g1]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_mul, abs_of_pos (one_div_pos.mpr hn2_pos)]
    have hpt_bd : ∀ u : Fin (n - 2), |Real.log (1 - hcOccProb H lam u)| ≤ Real.log (1 + lam) :=
      fun u => by
        have hlo : 1 / (1 + lam) ≤ 1 - hcOccProb H lam u := by
          have := hcOccProb_le H hlam.le u
          have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
          linarith
        have hhi : 1 - hcOccProb H lam u ≤ 1 := by
          have : 0 ≤ hcOccProb H lam u :=
            Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF H hlam.le).1 _
          linarith
        rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le (by positivity) hlo).le hhi), neg_le]
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (1 + lam)) hlo
        rw [one_div, Real.log_inv] at h1; linarith
    calc (d : ℝ) * ((1 / ((n - 2 : ℕ) : ℝ)) * |∑ u : Fin (n - 2), _| )
        ≤ (d : ℝ) * ((1 / ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * Real.log (1 + lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun u _ => hpt_bd u).trans_eq (by simp))) (by positivity))
            (Nat.cast_nonneg d)
      _ = M1 := by dsimp only [M1]; field_simp [hn2_pos.ne']
  have h3 : |cavityCoupledExpect (d := d) hn (fun G τ B C => g1 (cavityGraph G τ B C)) -
      (d : ℝ) * ∫ H, (1 / ((n - 2 : ℕ) : ℝ)) *
        ∑ u : Fin (n - 2), Real.log (1 - hcOccProb H lam u) ∂rrgMeasure d (n - 2)| ≤
      2 * K_c * M1 / (n : ℝ) := by
    have hce := cavity_expect_diff_le hn K_c M1 hM1_nn hK_supp hK_mass hK_rn
      (by omega) (by omega) hne2 (Ψ := fun H _ => g1 H) fun H _ => hg1_bd H
    rwa [cavityRefExpect_graph_only (by omega) (by omega) hne2 g1, integral_const_mul] at hce
  -- Step 1d: compare `g1 G'` with `d * (1/n) ∑_v log(1 - p_{v,G})` via Fact A.2(i).
  have h4 : |cavityCoupledExpect (d := d) hn (fun G τ B C => g1 (cavityGraph G τ B C)) -
      (d : ℝ) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v)
        ∂rrgMeasure d n| ≤
      4 * M1 / (n : ℝ) + (2 * (d : ℝ) * (1 + lam)) * cavityCoupledExpect (d := d) hn
        (fun G τ B C => (1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ B C) lam u|) := by
    rw [← integral_const_mul, ← cavityCoupledExpect_graph_only hn hne hvp,
      ← cavityCoupledExpect_sub]
    refine (abs_cavityCoupledExpect_le hn _).trans ?_
    have hpt4 : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
        |g1 (cavityGraph G τ p.1 p.2) -
          (d : ℝ) * ((1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v))| ≤
        4 * M1 / (n : ℝ) + (2 * (d : ℝ) * (1 + lam)) * ((1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ p.1 p.2) lam u|) := by
      intro G _ τ _ p _
      set G' := cavityGraph G τ p.1 p.2
      have hpt_bd : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) (v : Fin m),
          |Real.log (1 - hcOccProb H lam v)| ≤ Real.log (1 + lam) := fun H v => by
        have hlo : 1 / (1 + lam) ≤ 1 - hcOccProb H lam v := by
          have := hcOccProb_le H hlam.le v
          have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
          linarith
        have hhi : 1 - hcOccProb H lam v ≤ 1 := by
          have : 0 ≤ hcOccProb H lam v :=
            Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF H hlam.le).1 _
          linarith
        rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le (by positivity) hlo).le hhi), neg_le]
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (1 + lam)) hlo
        rw [one_div, Real.log_inv] at h1; linarith
      have hsum_G : ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) =
          (∑ u : Fin (n - 2), Real.log (1 - hcOccProb G lam (τ (cavEmb n u)))) +
          (Real.log (1 - hcOccProb G lam (τ (cavRoot1 hn))) +
           Real.log (1 - hcOccProb G lam (τ (cavRoot2 hn)))) := by
        let S_emb := Finset.univ.image (cavVertexEmb τ)
        rw [← Finset.sum_sdiff (Finset.subset_univ S_emb), add_comm,
          Finset.sum_image (fun _ _ _ _ he => (cavVertexEmb τ).injective he)]
        congr 1
        have hcompl : Finset.univ \ S_emb = {τ (cavRoot1 hn), τ (cavRoot2 hn)} := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_insert, Finset.mem_singleton, S_emb, cavVertexEmb,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          constructor
          · intro hnot
            have hge : ¬ (τ.symm v).1 < n - 2 := fun hlt => hnot ⟨⟨(τ.symm v).1, hlt⟩, by
              have : cavEmb n ⟨(τ.symm v).1, hlt⟩ = τ.symm v := Fin.ext rfl
              rw [this, τ.apply_symm_apply]⟩
            by_cases h1 : τ.symm v = cavRoot1 hn
            · left; rw [← h1, τ.apply_symm_apply]
            · right
              have h2 : τ.symm v = cavRoot2 hn := eq_cavRoot2' hn hge h1
              rw [← h2, τ.apply_symm_apply]
          · rintro (rfl | rfl) ⟨u, hu⟩
            · have hu2 : u.1 < n - 2 := u.2
              have hval : u.1 = (cavRoot1 hn).1 := congrArg Fin.val (τ.injective hu)
              simp only [cavRoot1] at hval; omega
            · have hu2 : u.1 < n - 2 := u.2
              have hval : u.1 = (cavRoot2 hn).1 := congrArg Fin.val (τ.injective hu)
              simp only [cavRoot2] at hval; omega
        rw [hcompl, Finset.sum_pair (fun h => cavRoot_ne' hn (τ.injective h))]
      set SG0 := ∑ u : Fin (n - 2), Real.log (1 - hcOccProb G lam (τ (cavEmb n u)))
      set SG' := ∑ u : Fin (n - 2), Real.log (1 - hcOccProb G' lam u)
      set R2 := Real.log (1 - hcOccProb G lam (τ (cavRoot1 hn))) +
        Real.log (1 - hcOccProb G lam (τ (cavRoot2 hn)))
      dsimp only [g1]
      rw [hsum_G]
      have hrew : (d : ℝ) * ((1 / ((n - 2 : ℕ) : ℝ)) * SG') -
          (d : ℝ) * ((1 / (n : ℝ)) * (SG0 + R2)) =
          (d : ℝ) * ((1 / ((n - 2 : ℕ) : ℝ)) * (SG' - SG0) +
            (1 / ((n - 2 : ℕ) : ℝ) - 1 / (n : ℝ)) * SG0 - (1 / (n : ℝ)) * R2) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      have hSdiff : |SG' - SG0| ≤ (1 + lam) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u| := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        have hlo1 : 1 / (1 + lam) ≤ 1 - hcOccProb G' lam u := by
          have := hcOccProb_le G' hlam.le u
          have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
          linarith
        have hlo2 : 1 / (1 + lam) ≤ 1 - hcOccProb G lam (τ (cavEmb n u)) := by
          have := hcOccProb_le G hlam.le (τ (cavEmb n u))
          have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
          linarith
        have hlip := abs_log_sub_log_le (by positivity) hlo1 hlo2
        rw [one_div_one_div, show (1 - hcOccProb G' lam u) -
          (1 - hcOccProb G lam (τ (cavEmb n u))) =
          hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u by ring] at hlip
        exact hlip
      have hSG0_bd : |SG0| ≤ ((n - 2 : ℕ) : ℝ) * Real.log (1 + lam) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ =>
          hpt_bd G (τ (cavEmb n u))).trans_eq (by simp))
      have hR2_bd : |R2| ≤ 2 * Real.log (1 + lam) :=
        (abs_add_le _ _).trans
          (by linarith [hpt_bd G (τ (cavRoot1 hn)), hpt_bd G (τ (cavRoot2 hn))])
      have hcoeff_nn : 0 ≤ 1 / ((n - 2 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hn2_pos (Nat.cast_le.mpr (Nat.sub_le n 2))
      have hcoeff_eq : (1 / ((n - 2 : ℕ) : ℝ) - 1 / (n : ℝ)) * ((n - 2 : ℕ) : ℝ) =
          2 / (n : ℝ) := by
        have hn_eq : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
        rw [hn_eq]; field_simp [hn_pos.ne', (show (n : ℝ) - 2 ≠ 0 by linarith)]; ring
      have htri := (abs_sub ((1 / ((n - 2 : ℕ) : ℝ)) * (SG' - SG0) +
          (1 / ((n - 2 : ℕ) : ℝ) - 1 / (n : ℝ)) * SG0) ((1 / (n : ℝ)) * R2)).trans
        (add_le_add (abs_add_le ((1 / ((n - 2 : ℕ) : ℝ)) * (SG' - SG0))
          ((1 / ((n - 2 : ℕ) : ℝ) - 1 / (n : ℝ)) * SG0)) le_rfl)
      have ha1 : |(1 / ((n - 2 : ℕ) : ℝ)) * (SG' - SG0)| ≤
          2 * (1 + lam) * ((1 / (n : ℝ)) * ∑ u : Fin (n - 2),
            |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u|) := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hn2_pos)]
        have hinv : 1 / ((n - 2 : ℕ) : ℝ) ≤ 2 * (1 / (n : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ hn2_pos hn_pos]; linarith
        have hnn : 0 ≤ ∑ u : Fin (n - 2),
            |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        calc (1 / ((n - 2 : ℕ) : ℝ)) * |SG' - SG0|
            ≤ (2 * (1 / (n : ℝ))) * ((1 + lam) * ∑ u : Fin (n - 2), _) :=
              mul_le_mul hinv hSdiff (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have ha2 : |(1 / ((n - 2 : ℕ) : ℝ) - 1 / (n : ℝ)) * SG0| ≤
          2 * Real.log (1 + lam) / (n : ℝ) := by
        rw [abs_mul, abs_of_nonneg hcoeff_nn]
        calc _ ≤ (1 / ((n - 2 : ℕ) : ℝ) - 1 / (n : ℝ)) *
              (((n - 2 : ℕ) : ℝ) * Real.log (1 + lam)) :=
              mul_le_mul_of_nonneg_left hSG0_bd hcoeff_nn
          _ = 2 * Real.log (1 + lam) / (n : ℝ) := by
              rw [← mul_assoc, hcoeff_eq]; ring
      have ha3 : |(1 / (n : ℝ)) * R2| ≤ 2 * Real.log (1 + lam) / (n : ℝ) := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
        calc _ ≤ (1 / (n : ℝ)) * (2 * Real.log (1 + lam)) :=
              mul_le_mul_of_nonneg_left hR2_bd (by positivity)
          _ = 2 * Real.log (1 + lam) / (n : ℝ) := by ring
      have hM1_eq : (d : ℝ) * (2 * Real.log (1 + lam) / (n : ℝ) +
          2 * Real.log (1 + lam) / (n : ℝ)) = 4 * M1 / (n : ℝ) := by dsimp only [M1]; ring
      calc (d : ℝ) * |_|
          ≤ (d : ℝ) * (2 * (1 + lam) * ((1 / (n : ℝ)) * ∑ u : Fin (n - 2), _) +
              2 * Real.log (1 + lam) / (n : ℝ) + 2 * Real.log (1 + lam) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (htri.trans (add_le_add (add_le_add ha1 ha2) ha3))
              (Nat.cast_nonneg d)
        _ = _ := by rw [← hM1_eq]; ring
    refine (cavityCoupledExpect_mono hn
      (Φ₂ := fun G τ B C => 4 * M1 / (n : ℝ) +
        (2 * (d : ℝ) * (1 + lam)) * ((1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) -
            hcOccProb (cavityGraph G τ B C) lam u|)) hpt4).trans ?_
    have hconst : cavityCoupledExpect (d := d) hn (fun _ _ _ _ => 4 * M1 / (n : ℝ)) =
        4 * M1 / (n : ℝ) := by
      rw [cavityCoupledExpect_graph_only hn hne hvp, integral_rrgMeasure_eq_avg hne,
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'), one_mul]
    rw [cavityCoupledExpect_add, hconst, cavityCoupledExpect_const_mul]
  -- Combine h1, h2, h3, h4 via triangle inequality.
  have htri1 := abs_sub_le
    (cavityCoupledExpect (d := d) hn (fun G τ B C =>
      Ψ (cavityGraph G τ B C) (fun i => (B i, C i))))
    (cavityRefExpect d (n - 2) Ψ)
    ((d : ℝ) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) ∂rrgMeasure d n)
  have htri2 := abs_sub_le (cavityRefExpect d (n - 2) Ψ)
    ((d : ℝ) * ∫ H, (1 / ((n - 2 : ℕ) : ℝ)) * ∑ u : Fin (n - 2), Real.log (1 - hcOccProb H lam u)
      ∂rrgMeasure d (n - 2))
    ((d : ℝ) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) ∂rrgMeasure d n)
  have htri3 := abs_sub_le
    ((d : ℝ) * ∫ H, (1 / ((n - 2 : ℕ) : ℝ)) * ∑ u : Fin (n - 2), Real.log (1 - hcOccProb H lam u)
      ∂rrgMeasure d (n - 2))
    (cavityCoupledExpect (d := d) hn (fun G τ B C => g1 (cavityGraph G τ B C)))
    ((d : ℝ) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) ∂rrgMeasure d n)
  rw [abs_sub_comm] at h3
  have hadd : (4 * K_c * M1 + 4 * M1) / (n : ℝ) =
      2 * K_c * M1 / (n : ℝ) + 2 * K_c * M1 / (n : ℝ) + 4 * M1 / (n : ℝ) := by ring
  dsimp only [Ψ] at htri1 h1
  linarith

/-- Single-graph pair-log comparison bound for Part 2 of Fact 4.8. -/
private lemma hc_pair_log_diff_le {d n : ℕ} (hd : 3 ≤ d) (hn_pos : (0 : ℝ) < (n : ℝ))
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n)
    {c2 M2 : ℝ} (hc2_eq : c2 = (hardcoreFugacity d (α : ℂ)).re /
      (1 + (hardcoreFugacity d (α : ℂ)).re) ^ (d + 2))
    (hc2_pos : 0 < c2) (hM2_nn : 0 ≤ M2) (hM2_eq : M2 = -Real.log c2)
    {g : Fin n → Fin n → ℝ}
    (hg_eq : ∀ u w, g u w =
      Real.log (max c2 (marginal2 (hcPMF G (hardcoreFugacity d (α : ℂ)).re) u w false true)))
    (hg_bd : ∀ u w, |g u w| ≤ M2) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    |(1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n, g u w -
      (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n,
        Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w)| ≤
    4 * M2 / (n : ℝ) + (4 / c2) * avgPairTVOf (gibbsProb (hardcoreKernel d) G α) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
  have heq_gibbs : hcPMF G lam = gibbsProb (hardcoreKernel d) G α :=
    (hcPMF_eq_gibbsProb (by omega : 1 ≤ d) (mem_regGraphs.mp hG) hα hα2).2
  have hpt_uw : ∀ u w : Fin n,
      |g u w - Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w)| ≤
      if u = w then 2 * M2
      else (2 / c2) * pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w := by
    intro u w
    have hpu_lo : lam / (1 + lam) ^ (d + 1) ≤ hcOccProb G lam w := by
      have := hcOccProb_ge G hlam w; rwa [mem_regGraphs_iff_card.mp hG w] at this
    have h1pu_lo : 1 / (1 + lam) ≤ 1 - hcOccProb G lam u := by
      have := hcOccProb_le G hlam.le u
      have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
      linarith
    have hprod_lo : c2 ≤ (1 - hcOccProb G lam u) * hcOccProb G lam w := by
      have h1pu_nn : 0 ≤ 1 - hcOccProb G lam u :=
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (1 + lam)) h1pu_lo).le
      calc c2 = (1 / (1 + lam)) * (lam / (1 + lam) ^ (d + 1)) := by
            rw [hc2_eq, pow_succ]; dsimp only [lam]; field_simp [h1lam.ne']
        _ ≤ _ := mul_le_mul h1pu_lo hpu_lo (by positivity) h1pu_nn
    have hprod_hi : (1 - hcOccProb G lam u) * hcOccProb G lam w ≤ 1 := by
      have h1 : 0 ≤ hcOccProb G lam u :=
        Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF G hlam.le).1 _
      have h2 : hcOccProb G lam w ≤ 1 := (hcOccProb_le G hlam.le w).trans
        ((div_le_one h1lam).mpr (by linarith))
      have h3 : 0 ≤ hcOccProb G lam w :=
        Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF G hlam.le).1 _
      nlinarith
    split_ifs with huw
    · have hbd2 : |Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w)| ≤ M2 := by
        rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le hc2_pos hprod_lo).le hprod_hi),
          hM2_eq]
        linarith only [Real.log_le_log hc2_pos hprod_lo]
      exact (abs_sub _ _).trans (by linarith only [hg_bd u w, hbd2])
    · have hlip := abs_log_sub_log_le hc2_pos
        (le_max_left c2 (marginal2 (hcPMF G lam) u w false true)) hprod_lo
      have hmax_le : |max c2 (marginal2 (hcPMF G lam) u w false true) -
          (1 - hcOccProb G lam u) * hcOccProb G lam w| ≤
          |marginal2 (hcPMF G lam) u w false true -
            (1 - hcOccProb G lam u) * hcOccProb G lam w| := by
        rcases le_total c2 (marginal2 (hcPMF G lam) u w false true) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr hprod_lo),
            abs_of_nonpos (sub_nonpos.mpr (h.trans hprod_lo))]; linarith
      have hm1f : marginal1 (hcPMF G lam) u false = 1 - hcOccProb G lam u := by
        have hsum : ∑ a : Bool, marginal1 (hcPMF G lam) u a = 1 := by
          simp only [marginal1]
          rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n → Bool => σ u)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _), (isSpinPMF_hcPMF G hlam.le).2]
        rw [Fintype.sum_bool] at hsum; rw [hcOccProb]; linarith
      have htv_le : |marginal2 (hcPMF G lam) u w false true -
          (1 - hcOccProb G lam u) * hcOccProb G lam w| ≤
          2 * pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w := by
        rw [← heq_gibbs, pairCorrelationTV, tvDist, ← mul_assoc,
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← hm1f, hcOccProb]
        exact Finset.single_le_sum (f := fun p : Bool × Bool =>
            |marginal2 (hcPMF G lam) u w p.1 p.2 -
              marginal1 (hcPMF G lam) u p.1 * marginal1 (hcPMF G lam) w p.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (false, true))
      rw [hg_eq u w]
      calc |Real.log (max c2 (marginal2 (hcPMF G lam) u w false true)) -
              Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w)|
          ≤ (1 / c2) * |max c2 (marginal2 (hcPMF G lam) u w false true) -
              (1 - hcOccProb G lam u) * hcOccProb G lam w| := hlip
        _ ≤ (1 / c2) * |marginal2 (hcPMF G lam) u w false true -
              (1 - hcOccProb G lam u) * hcOccProb G lam w| :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ ≤ (1 / c2) * (2 * pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w) :=
            mul_le_mul_of_nonneg_left htv_le (by positivity)
        _ = (2 / c2) * pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w := by ring
  have hsum_le : |∑ u : Fin n, (∑ w : Fin n, g u w -
      ∑ w : Fin n, Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w))| ≤
      (n : ℝ) * (2 * M2) + (4 / c2) * ((n : ℝ) ^ 2 *
        avgPairTVOf (gibbsProb (hardcoreKernel d) G α)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun w _ => hpt_uw u w)).trans ?_)
    have hsym : ∀ u w : Fin n, pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w =
        pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) w u := fun u w => by
      simp only [pairCorrelationTV, tvDist]; congr 1
      refine Finset.sum_nbij Prod.swap (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun p _ => ⟨p.swap, Finset.mem_univ _, Prod.swap_swap p⟩) fun p _ => ?_
      have hm2 : marginal2 (gibbsProb (hardcoreKernel d) G α) u w p.1 p.2 =
          marginal2 (gibbsProb (hardcoreKernel d) G α) w u p.2 p.1 :=
        Finset.sum_congr (by ext σ; simp [and_comm]) fun _ _ => rfl
      rw [hm2, mul_comm]; rfl
    have hsplit_sum : ∑ u : Fin n, ∑ w : Fin n,
        (if u = w then 2 * M2
          else (2 / c2) * pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w) =
        (n : ℝ) * (2 * M2) + (4 / c2) * ∑ u : Fin n,
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => u < w),
            pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w := by
      have h1 : ∀ u : Fin n, ∑ w : Fin n, (if u = w then 2 * M2 else
          (2 / c2) * pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w) =
          2 * M2 + (2 / c2) * (∑ w ∈ Finset.univ.filter (fun w : Fin n => u < w),
            pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w +
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => w < u),
            pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w) := fun u => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin n => u = w)]
        have heq1 : ∑ w ∈ Finset.univ.filter (fun w : Fin n => u = w),
            (if u = w then 2 * M2
              else (2 / c2) * pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w) =
            2 * M2 := by
          rw [show Finset.univ.filter (fun w : Fin n => u = w) = {u} by ext w; simp [eq_comm],
            Finset.sum_singleton]
          simp only [↓reduceIte]
        rw [heq1]; congr 1
        have hne : Finset.univ.filter (fun w : Fin n => ¬ u = w) =
            (Finset.univ.filter (fun w : Fin n => u < w)) ∪
            (Finset.univ.filter (fun w : Fin n => w < u)) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ne_iff_lt_or_gt
        have hdisj : Disjoint (Finset.univ.filter (fun w : Fin n => u < w))
            (Finset.univ.filter (fun w : Fin n => w < u)) :=
          Finset.disjoint_left.mpr fun w h1 h2 =>
            lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [hne, Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun w hw => by
            simp only [ne_of_lt (Finset.mem_filter.mp hw).2, ↓reduceIte]
        · exact Finset.sum_congr rfl fun w hw => by
            simp only [ne_of_gt (Finset.mem_filter.mp hw).2, ↓reduceIte]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hswap_lt : ∑ u : Fin n, ∑ w ∈ Finset.univ.filter (fun w : Fin n => w < u),
          pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w =
          ∑ u : Fin n, ∑ w ∈ Finset.univ.filter (fun w : Fin n => u < w),
            pairCorrelationTV (gibbsProb (hardcoreKernel d) G α) u w := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
          split_ifs <;> [exact hsym w u; rfl]
      rw [Finset.sum_add_distrib, hswap_lt]; ring
    rw [hsplit_sum, avgPairTVOf]
    exact le_of_eq (by field_simp [hn_pos.ne'])
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  have heq1 : (1 / ((n : ℝ) ^ 2)) * ((n : ℝ) * (2 * M2) + (4 / c2) * ((n : ℝ) ^ 2 *
      avgPairTVOf (gibbsProb (hardcoreKernel d) G α))) =
      2 * M2 / (n : ℝ) + (4 / c2) * avgPairTVOf (gibbsProb (hardcoreKernel d) G α) := by
    field_simp [hn_pos.ne']
  rw [heq1]
  have hnn : 0 ≤ 2 * M2 / (n : ℝ) := by positivity
  have h4 : 4 * M2 / (n : ℝ) = 2 * (2 * M2 / (n : ℝ)) := by ring
  exact add_le_add (by rw [h4]; linarith only [hnn]) le_rfl

/-- Part 2 of Fact 4.8 (`fact:cavity-marginal-estimates`). -/
private lemma hc_cavity_marginal_est2 {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
          Real.log (marginal2 (hcPMF G lam) (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) false true)) -
        ((∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) ∂rrgMeasure d n) +
         (∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (hcOccProb G lam v) ∂rrgMeasure d n))
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, max 4 (2 * (1 + d + d ^ 2 + d ^ 3)) ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨max 4 (2 * (1 + d + d ^ 2 + d ^ 3)), fun _ h => h⟩)
  set c2 : ℝ := lam / (1 + lam) ^ (d + 2)
  have hc2_pos : 0 < c2 := by positivity
  set M2 : ℝ := |Real.log c2|
  have hM2_nn : 0 ≤ M2 := abs_nonneg _
  have hc2_le1 : c2 ≤ 1 := by
    dsimp only [c2]; rw [div_le_one (pow_pos h1lam _)]
    have h1 : lam ≤ 1 + lam := by linarith
    have h2 : 1 + lam ≤ (1 + lam) ^ (d + 2) := le_self_pow₀ (by linarith) (by omega)
    linarith
  have hlog_c2_neg : Real.log c2 ≤ 0 := Real.log_nonpos hc2_pos.le hc2_le1
  have hM2_eq : M2 = -Real.log c2 := abs_of_nonpos hlog_c2_neg
  have hpair_tendsto : Tendsto (fun n : ℕ =>
      ∫ G, avgPairTVOf (gibbsProb (hardcoreKernel d) G α) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) :=
    ((isReplicaSymmetric_iff_hasPairwiseDecorrelation (hardcoreKernel d) d α).mp hrs).2
  let D : ℕ := 1 + d + d ^ 2 + d ^ 3
  have hlim2 : Tendsto (fun n : ℕ =>
      (4 * (D : ℝ) * M2 + 4 * M2) / (n : ℝ) +
      (4 / c2) * ∫ G, avgPairTVOf (gibbsProb (hardcoreKernel d) G α) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (4 * (D : ℝ) * M2 + 4 * M2) / (n : ℝ))
        (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (4 * (D : ℝ) * M2 + 4 * M2)).mono_left
        (inf_le_left : admissibleFilter d ≤ Filter.atTop)
    have hb : Tendsto (fun n : ℕ => (4 / c2) *
        ∫ G, avgPairTVOf (gibbsProb (hardcoreKernel d) G α) ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) := by
      simpa only [mul_zero] using hpair_tendsto.const_mul (4 / c2)
    simpa only [add_zero] using ha.add hb
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim2)
  filter_upwards [hmrn_ev, hbig] with n hmrn hn_big
  have hn : 2 ≤ n := by omega
  simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
  rcases hmrn hn with ⟨hne, _, hvp, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Define clipped version `g(G, u, w) = log(max c2 (μ_G(σ_u = 0, σ_w = 1)))` matching exact
  -- value whenever `DistGeFour G u w` (so `u ≠ w`, `¬ G.Adj u w`) and bounded by `M2` everywhere.
  let g : SimpleGraph (Fin n) → Fin n → Fin n → ℝ := fun G u w =>
    Real.log (max c2 (marginal2 (hcPMF G lam) u w false true))
  have hg_bd : ∀ G u w, |g G u w| ≤ M2 := fun G u w => by
    have hlo : c2 ≤ max c2 (marginal2 (hcPMF G lam) u w false true) := le_max_left _ _
    have hhi : max c2 (marginal2 (hcPMF G lam) u w false true) ≤ 1 := max_le hc2_le1
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => (isSpinPMF_hcPMF G hlam.le).1 _).trans_eq (isSpinPMF_hcPMF G hlam.le).2)
    dsimp only [g]
    rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le hc2_pos hlo).le hhi), hM2_eq]
    linarith [Real.log_le_log hc2_pos hlo]
  have hEq_cav : cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
      Real.log (marginal2 (hcPMF G lam) (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) false true)) =
      cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
        g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn))) := by
    simp only [cavityCoupledExpect]
    congr 1; refine Finset.sum_congr rfl fun G hG => ?_
    congr 1; refine Finset.sum_congr rfl fun τ hτ => ?_
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    have hdist : DistGeFour G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) := (Finset.mem_filter.mp hτ).2
    have hge := hcPMF_vacant_occ_ge G hlam hdist.1 (le_of_eq (mem_regGraphs_iff_card.mp hG _))
    dsimp only [g]; rw [max_eq_right hge]
  rw [hEq_cav]
  have hdiff_rp := cavityCoupledExpect_root_pair_diff (d := d) hn hne (by omega) hM2_nn hg_bd
  -- Rewrite `(𝔼[log(1-p)] + 𝔼[log p])` as pair average of `log((1 - p_u) * p_w)`.
  have hpair_prod :
      (∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) ∂rrgMeasure d n) +
      (∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (hcOccProb G lam v) ∂rrgMeasure d n) =
      ∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n,
        Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w) ∂rrgMeasure d n := by
    rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne,
      integral_rrgMeasure_eq_avg hne, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun G hG => ?_
    have hp_pos : ∀ v : Fin n, 0 < hcOccProb G lam v ∧ 0 < 1 - hcOccProb G lam v := fun v => by
      have hlo := hcOccProb_ge G hlam v
      have hhi := hcOccProb_le G hlam.le v
      have h1 : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
      have hpos1 : (0 : ℝ) < 1 / (1 + lam) := by positivity
      exact ⟨lt_of_lt_of_le (by positivity) hlo, lt_of_lt_of_le hpos1 (by linarith)⟩
    have hlog : ∀ u w : Fin n, Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w) =
        Real.log (1 - hcOccProb G lam u) + Real.log (hcOccProb G lam w) := fun u w =>
      Real.log_mul (hp_pos u).2.ne' (hp_pos w).1.ne'
    simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hn_pos.ne']
  -- Compare uniform pair average of `g` with `log((1 - p_u) * p_w)` via `avgPairTVOf`.
  have hpair_diff :
      |∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n, g G u w ∂rrgMeasure d n -
        ∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n,
          Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w) ∂rrgMeasure d n| ≤
      4 * M2 / (n : ℝ) + (4 / c2) * ∫ G, avgPairTVOf (gibbsProb (hardcoreKernel d) G α)
        ∂rrgMeasure d n := by
    rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne,
      integral_rrgMeasure_eq_avg hne, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity)]
    have hterm : ∀ G ∈ regGraphs d n,
        |(1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n, g G u w -
          (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n,
            Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w)| ≤
        4 * M2 / (n : ℝ) + (4 / c2) * avgPairTVOf (gibbsProb (hardcoreKernel d) G α) :=
      fun G hG => hc_pair_log_diff_le hd hn_pos hα hα2 hG rfl hc2_pos hM2_nn hM2_eq
        (fun _ _ => rfl) (hg_bd G)
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hterm)) (by positivity)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      mul_add, ← mul_assoc, one_div_mul_cancel
        (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'), one_mul]
    ring
  rw [hpair_prod]
  have htri := abs_sub_le
    (cavityCoupledExpect (d := d) hn (fun G τ _ _ => g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn))))
    (∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n, g G u w ∂rrgMeasure d n)
    (∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n,
      Real.log ((1 - hcOccProb G lam u) * hcOccProb G lam w) ∂rrgMeasure d n)
  have hD_le : 2 * (D : ℝ) * M2 / (n : ℝ) ≤ 4 * (D : ℝ) * M2 / (n : ℝ) := by
    have hnn : 0 ≤ 2 * (D : ℝ) * M2 / (n : ℝ) := by positivity
    have h4 : 4 * (D : ℝ) * M2 / (n : ℝ) = 2 * (2 * (D : ℝ) * M2 / (n : ℝ)) := by ring
    linarith
  have hadd : (4 * (D : ℝ) * M2 + 4 * M2) / (n : ℝ) =
      4 * (D : ℝ) * M2 / (n : ℝ) + 4 * M2 / (n : ℝ) := by ring
  dsimp only [D] at hD_le hadd
  exact htri.trans ((add_le_add (hdiff_rp.trans hD_le) hpair_diff).trans_eq (by rw [hadd]; ring))

/-- **Fact 4.8 (`fact:cavity-marginal-estimates`)**: under replica symmetry and the two-root
cavity coupling,
1. `𝔼_{𝕄_n}[log μ_{G'}(σ_C = 0)] - d · 𝔼_{G,v}[log(1 - p_{v,G})] → 0`,
2. `𝔼_{𝕄_n}[log μ_G(σ_a = 0, σ_{a'} = 1)] - (𝔼_{G,v}[log(1 - p_{v,G})] + 𝔼_{G,v}[log p_{v,G}]) → 0`.
-/
theorem hc_cavity_marginal_estimates {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    (Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ)) -
        (d : ℝ) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v)
          ∂rrgMeasure d n
      else 0) (admissibleFilter d) (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
          Real.log (marginal2 (hcPMF G lam) (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) false true)) -
        ((∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) ∂rrgMeasure d n) +
         (∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (hcOccProb G lam v) ∂rrgMeasure d n))
      else 0) (admissibleFilter d) (𝓝 0)) :=
  ⟨hc_cavity_marginal_est1 hd hα hα2 hrs, hc_cavity_marginal_est2 hd hα hα2 hrs⟩

/-- **Eq. (16) (`eq:cavity-marginal-increment`)**: under replica symmetry,
`F̄_n - F̄_{n-2} = log λ + (d - 1) 𝔼_{G,v}[log(1 - p_v)] - 𝔼_{G,v}[log p_v] + o(1)`. -/
theorem hc_cavity_marginal_increment {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ =>
        (∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n -
          ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d (n - 2)) -
        (Real.log lam +
          ((d : ℝ) - 1) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v)
            ∂rrgMeasure d n -
          ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (hcOccProb G lam v) ∂rrgMeasure d n))
      (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  obtain ⟨C, hC_pos, hdiff_ev⟩ := cavity_free_energy_diff_coupling hd hlam
  obtain ⟨hm1, hm2⟩ := hc_cavity_marginal_estimates hd hα hα2 hrs
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hsqrt : Tendsto (fun n : ℕ => C / Real.sqrt (n : ℝ)) (admissibleFilter d) (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.div_atTop h0).mono_left
      (inf_le_left : admissibleFilter d ≤ Filter.atTop)
  have hdiff_t : Tendsto (fun n : ℕ => if hn : 2 ≤ n then
      (∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n -
        ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d (n - 2)) -
      cavityCoupledExpect (d := d) hn (fun G τ B C =>
        Real.log (hcZ G lam) - Real.log (hcZ (cavityGraph G τ B C) lam)) else 0)
      (admissibleFilter d) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hsqrt)
    filter_upwards [hdiff_ev] with n hdn
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte, Real.norm_eq_abs]; exact hdn hn
    · simp only [hn, ↓reduceDIte, norm_zero]; positivity
  have hcomb : Tendsto (fun n : ℕ =>
      (if hn : 2 ≤ n then
        (∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n -
          ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d (n - 2)) -
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          Real.log (hcZ G lam) - Real.log (hcZ (cavityGraph G τ B C) lam)) else 0) +
      (if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ)) -
        (d : ℝ) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v)
          ∂rrgMeasure d n else 0) -
      (if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
          Real.log (marginal2 (hcPMF G lam) (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) false true)) -
        ((∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v) ∂rrgMeasure d n) +
         (∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (hcOccProb G lam v) ∂rrgMeasure d n))
      else 0)) (admissibleFilter d) (𝓝 0) := by
    simpa only [add_zero, sub_zero] using (hdiff_t.add hm1).sub hm2
  refine hcomb.congr' ?_
  have hge2 : ∀ᶠ n : ℕ in admissibleFilter d, 2 ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩)
  filter_upwards [hmrn_ev, hge2] with n hmrn hn
  rcases hmrn hn with ⟨hne, _, hvp, _, _⟩
  simp only [hn, ↓reduceDIte]
  have hlog_eq : cavityCoupledExpect (d := d) hn (fun G τ B C =>
      Real.log (hcZ G lam) - Real.log (hcZ (cavityGraph G τ B C) lam)) =
      Real.log lam +
      cavityCoupledExpect (d := d) hn (fun G τ B C =>
        Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ)) -
      cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
        Real.log (marginal2 (hcPMF G lam) (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) false true)) := by
    have hcongr : cavityCoupledExpect (d := d) hn (fun G τ B C =>
        Real.log (hcZ G lam) - Real.log (hcZ (cavityGraph G τ B C) lam)) =
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          Real.log lam +
          Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ) -
          Real.log (marginal2 (hcPMF G lam) (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) false true)) := by
      simp only [cavityCoupledExpect]; congr 1
      refine Finset.sum_congr rfl fun G hG => congrArg _ (Finset.sum_congr rfl fun τ hτ =>
        congrArg _ (Finset.sum_congr rfl fun p hp => log_hcZ_cavity_sub hn hG hτ hp hlam))
    rw [hcongr, cavityCoupledExpect_sub, cavityCoupledExpect_add,
      cavityCoupledExpect_graph_only hn hne hvp, integral_rrgMeasure_eq_avg hne,
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'), one_mul]
  rw [hlog_eq]; ring

end MarginalEstimates


end Papers.arxiv_2610_40510
