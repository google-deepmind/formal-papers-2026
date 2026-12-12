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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardcore Cavity Root Approximations and Fact 4.9

Formalizes the root occupation and BP message approximations (`hc_root_occ_approx`,
`hc_root_msg_approx`) and **Fact 4.9** (`fact:cavity-prob` and empirical free-energy increment
formula `hc_cavity_increment_empirical`) of Chen–Wang–Zhang, *Zero-freeness for Random Regular
Graphs up to the Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

section RootApprox

/-- Helper connecting `μ_{G - a}(σ_B = x)` (in `G.induce {v | v ≠ a}`) to `μ_G(σ_a = 0, σ_B = x) /
(1 - p_{a, G})` for any valid cavity tuple. -/
private lemma hc_delete_root_prob_eq {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {τ : Equiv.Perm (Fin n)} {B C : Fin d → Fin (n - 2)} (hBC : (B, C) ∈ validBC hn G τ)
    {lam : ℝ} (hlam : 0 < lam) (x : Fin d → Bool) :
    open scoped Classical in
    let a := τ (cavRoot1 hn)
    let Ha := G.induce {v : Fin n | v ≠ a}
    (∑ ρ ∈ Finset.univ.filter (fun ρ : {v : Fin n // v ≠ a} → Bool =>
        ∀ i : Fin d, ρ ⟨τ (cavEmb n (B i)),
          (G.ne_of_adj (((Finset.mem_filter.mp hBC).2.2.1 (B i)).mpr ⟨i, rfl⟩)).symm⟩ = x i),
      hcPMF Ha lam ρ) =
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (B i))) = x i), hcPMF G lam σ) /
      (1 - hcOccProb G lam a) := by
  classical
  intro a Ha
  obtain ⟨_, hpmf_a, hpa, _, _, _⟩ := hc_delete_vertex_identities G hlam a
  set A := ∑ σ ∈ Finset.univ.filter (fun σ : {v : Fin n // v ≠ a} → Bool =>
      ∀ w : {v : Fin n // v ≠ a}, G.Adj a w.1 → σ w = false), hcPMF Ha lam σ
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF Ha hlam.le).1 _
  have h1lamA : 0 < 1 + lam * A := by positivity
  have h1pa : 1 - hcOccProb G lam a = 1 / (1 + lam * A) := by
    rw [hpa]; field_simp [h1lamA.ne']; ring
  rw [h1pa, div_div_eq_mul_div, div_one, mul_comm, Finset.mul_sum]
  let ext (ρ : {v : Fin n // v ≠ a} → Bool) : Fin n → Bool :=
    fun v => if h : v = a then false else ρ ⟨v, h⟩
  refine Finset.sum_nbij ext ?_ ?_ ?_ ?_
  · intro ρ hρ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ext], fun i => ?_⟩
    have hne : τ (cavEmb n (B i)) ≠ a :=
      (G.ne_of_adj (((Finset.mem_filter.mp hBC).2.2.1 (B i)).mpr ⟨i, rfl⟩)).symm
    simp only [ext, hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp hρ).2 i
  · intro ρ₁ _ ρ₂ _ heq
    funext ⟨v, hv⟩
    have := congrFun heq v; simp only [ext, hv, ↓reduceDIte] at this; exact this
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hsa, hsb⟩
    refine ⟨fun v => σ v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hsb i⟩,
      funext fun v => ?_⟩
    dsimp only [ext]; split_ifs with hv
    · rw [hv, hsa]
    · rfl
  · intro ρ _
    rw [hpmf_a ρ, mul_div_cancel₀ _ h1lamA.ne']

/-- **Root occupation approximation**: `𝔼_{𝕄_n}[|p_{a, G} - 𝒰(Q_1, …, Q_d)|] → 0`. -/
theorem hc_root_occ_approx {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcOccProb G lam (τ (cavRoot1 hn)) -
            hcRootMap d lam (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  have hcond := hc_cavity_cond_C_product hd hα hα2 hrs (fun _ => false)
  have hdel := hc_delete_root_cond_a'_approx hd hα hα2 hrs (fun _ => false)
  have hlim : Tendsto (fun n : ℕ => lam *
      ((if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
          let a := τ (cavRoot1 hn); let G' := cavityGraph G τ B C
          let pGa := (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
            σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (B i))) = false), hcPMF G lam σ) /
            (1 - hcOccProb G lam a)
          let pG' := (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            (∀ i : Fin d, ρ (B i) = false) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ) /
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ)
          |pGa - pG'|) else 0) +
       (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
          let G' := cavityGraph G τ B C
          let num := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            (∀ i : Fin d, ρ (B i) = false) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
          let den := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
          |num / den - ∏ i : Fin d, (if false = true then hcMsg G' lam (B i) (C i)
            else 1 - hcMsg G' lam (B i) (C i))|) else 0)))
      (admissibleFilter d) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hdel.add hcond).const_mul lam
  refine squeeze_zero' ?_ ?_ hlim
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact cavityCoupledExpect_nonneg hn fun _ _ _ _ _ _ => abs_nonneg _
    · simp [hn]
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      have hpt : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
          |hcOccProb G lam (τ (cavRoot1 hn)) -
            hcRootMap d lam (fun i => hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 i) (p.2 i))| ≤
          lam * (|(∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
              σ (τ (cavRoot1 hn)) = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (p.1 i))) = false),
              hcPMF G lam σ) / (1 - hcOccProb G lam (τ (cavRoot1 hn))) -
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              (∀ i : Fin d, ρ (p.1 i) = false) ∧ ∀ i : Fin d, ρ (p.2 i) = false),
              hcPMF (cavityGraph G τ p.1 p.2) lam ρ) /
              (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (p.2 i) = false), hcPMF (cavityGraph G τ p.1 p.2) lam ρ)| +
            |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              (∀ i : Fin d, ρ (p.1 i) = false) ∧ ∀ i : Fin d, ρ (p.2 i) = false),
              hcPMF (cavityGraph G τ p.1 p.2) lam ρ) /
              (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (p.2 i) = false), hcPMF (cavityGraph G τ p.1 p.2) lam ρ) -
              ∏ i : Fin d, (if false = true then hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 i) (p.2 i)
                else 1 - hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 i) (p.2 i))|) := by
        intro G hG τ hτ p hp
        set a := τ (cavRoot1 hn); set G' := cavityGraph G τ p.1 p.2
        set Ha := G.induce {v : Fin n | v ≠ a}
        obtain ⟨_, _, hpa, _, _, _⟩ := hc_delete_vertex_identities G hlam a
        set A := ∑ σ ∈ Finset.univ.filter (fun σ : {v : Fin n // v ≠ a} → Bool =>
            ∀ w : {v : Fin n // v ≠ a}, G.Adj a w.1 → σ w = false), hcPMF Ha lam σ
        have hA_eq : A = (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
            σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (p.1 i))) = false), hcPMF G lam σ) /
            (1 - hcOccProb G lam a) := by
          rw [← hc_delete_root_prob_eq hn hp hlam (fun _ => false)]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          have hdist : DistGeFour G a (τ (cavRoot2 hn)) := (Finset.mem_filter.mp hτ).2
          have hBiff := (Finset.mem_filter.mp hp).2.2.1
          ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h i; exact h _ ((hBiff (p.1 i)).mpr ⟨i, rfl⟩)
          · intro h ⟨w, hwa⟩ haw
            have hne_r1 : τ.symm w ≠ cavRoot1 hn := fun h1 =>
              hwa (by rw [← τ.apply_symm_apply w, h1])
            have hne_r2 : τ.symm w ≠ cavRoot2 hn := fun h2 => by
              have hw : w = τ (cavRoot2 hn) := by rw [← τ.apply_symm_apply w, h2]
              exact hdist.2.1 (hw ▸ haw)
            have hlt : (τ.symm w).1 < n - 2 := by
              have h1 := (τ.symm w).2
              have h2 : (τ.symm w).1 ≠ n - 2 := fun h' => hne_r1 (Fin.ext h')
              have h3 : (τ.symm w).1 ≠ n - 1 := fun h' => hne_r2 (Fin.ext h')
              omega
            have hw_eq : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
              rw [show cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w from Fin.ext rfl, τ.apply_symm_apply]
            have haw' : G.Adj a (τ (cavEmb n ⟨(τ.symm w).1, hlt⟩)) := hw_eq.symm ▸ haw
            rcases (hBiff ⟨(τ.symm w).1, hlt⟩).mp haw' with ⟨i, hi⟩
            have hsub : (⟨τ (cavEmb n (p.1 i)),
                (G.ne_of_adj ((hBiff (p.1 i)).mpr ⟨i, rfl⟩)).symm⟩ : {v : Fin n // v ≠ a}) =
                ⟨w, hwa⟩ := Subtype.ext (by dsimp only; rw [hi, hw_eq])
            simpa only [hsub] using h i
        set P := ∏ i : Fin d, (1 - hcMsg G' lam (p.1 i) (p.2 i))
        have hM := isCavityMarked_of_valid hn hG hτ hp
        have hdegG' : ∀ u : Fin (n - 2), (G'.neighborFinset u).card ≤ d := fun u =>
          le_of_eq (mem_regGraphs_iff_card.mp (mem_regGraphs.mpr hM.1) u)
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => by
          have hmem := hcMsg_mem_interval G' hdegG' hlam (hM.2.1 i)
          have h1 : lam / (1 + lam) ≤ 1 := (div_le_one h1lam).mpr (by linarith)
          linarith [hmem.2]
        have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF Ha hlam.le).1 _
        have h1A : 1 ≤ 1 + lam * A := by nlinarith
        have h1P : 1 ≤ 1 + lam * P := by nlinarith
        have hlip : |lam * A / (1 + lam * A) - lam * P / (1 + lam * P)| ≤ lam * |A - P| := by
          have hdiff : lam * A / (1 + lam * A) - lam * P / (1 + lam * P) =
              lam * (A - P) / ((1 + lam * A) * (1 + lam * P)) := by
            field_simp [(show 0 < 1 + lam * A by linarith).ne',
              (show 0 < 1 + lam * P by linarith).ne']; ring
          rw [hdiff, abs_div, abs_mul, abs_of_pos hlam,
            abs_of_pos (mul_pos (show 0 < 1 + lam * A by linarith)
              (show 0 < 1 + lam * P by linarith))]
          exact div_le_self (mul_nonneg hlam.le (abs_nonneg _))
            (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith))
        conv_lhs => rw [hpa, hcRootMap]
        refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hlam.le)
        rw [hA_eq]; dsimp only [P]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact abs_sub_le _
          ((∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              (∀ i : Fin d, ρ (p.1 i) = false) ∧ ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ) /
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ)) _
      refine (cavityCoupledExpect_mono hn (Φ₂ := fun G τ B C =>
        lam * (|(∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
            σ (τ (cavRoot1 hn)) = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (B i))) = false),
            hcPMF G lam σ) / (1 - hcOccProb G lam (τ (cavRoot1 hn))) -
          (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            (∀ i : Fin d, ρ (B i) = false) ∧ ∀ i : Fin d, ρ (C i) = false),
            hcPMF (cavityGraph G τ B C) lam ρ) /
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ)| +
          |(∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            (∀ i : Fin d, ρ (B i) = false) ∧ ∀ i : Fin d, ρ (C i) = false),
            hcPMF (cavityGraph G τ B C) lam ρ) /
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
              ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ) -
            ∏ i : Fin d, (if false = true then hcMsg (cavityGraph G τ B C) lam (B i) (C i)
              else 1 - hcMsg (cavityGraph G τ B C) lam (B i) (C i))|)) hpt).trans ?_
      rw [cavityCoupledExpect_const_mul, cavityCoupledExpect_add]
    · simp [hn]

/-- **Root BP message approximation**: `𝔼_{𝕄_n}[|m_{a → b_0, G} - 𝒯(Q_1, …, Q_{d-1})|] → 0`. -/
theorem hc_root_msg_approx {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (B ⟨0, by omega⟩))) -
            hcBPMap d lam (fun j : Fin (d - 1) =>
              hcMsg (cavityGraph G τ B C) lam (B ⟨j.1 + 1, by omega⟩) (C ⟨j.1 + 1, by omega⟩))|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  let i0 : Fin d := ⟨0, by omega⟩
  let S1 : Finset (Fin d → Bool) := Finset.univ.filter fun x => x i0 = true
  let err_x (x : Fin d → Bool) (n : ℕ) : ℝ := if hn : 2 ≤ n then
    cavityCoupledExpect (d := d) hn (fun G τ B C =>
      let a := τ (cavRoot1 hn); let G' := cavityGraph G τ B C
      let pGa := (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (B i))) = x i), hcPMF G lam σ) /
        (1 - hcOccProb G lam a)
      let pG' := (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        (∀ i : Fin d, ρ (B i) = x i) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ) /
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ)
      |pGa - pG'|) +
    cavityCoupledExpect (d := d) hn (fun G τ B C =>
      let G' := cavityGraph G τ B C
      let num := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        (∀ i : Fin d, ρ (B i) = x i) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
      let den := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
      |num / den - ∏ i : Fin d, if x i then hcMsg G' lam (B i) (C i)
        else 1 - hcMsg G' lam (B i) (C i)|) else 0
  have herr_tend : ∀ x : Fin d → Bool, Tendsto (err_x x) (admissibleFilter d) (𝓝 0) := fun x => by
    have h1 := hc_delete_root_cond_a'_approx hd hα hα2 hrs x
    have h2 := hc_cavity_cond_C_product hd hα hα2 hrs x
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine hadd.congr fun n => ?_
    dsimp only [err_x]; split_ifs <;> ring
  have hlim : Tendsto (fun n : ℕ =>
      lam * (1 + lam) ^ 2 * (err_x (fun _ => false) n + ∑ x ∈ S1, err_x x n))
      (admissibleFilter d) (𝓝 0) := by
    have hs : Tendsto (fun n => ∑ x ∈ S1, err_x x n) (admissibleFilter d) (𝓝 0) := by
      have hfs : ∀ t : Finset (Fin d → Bool), Tendsto (fun n : ℕ => ∑ x ∈ t, err_x x n)
          (admissibleFilter d) (𝓝 0) := by
        intro t
        refine Finset.induction_on t (by simpa using tendsto_const_nhds) fun x t hx ih => ?_
        simp_rw [Finset.sum_insert hx]; simpa only [add_zero] using (herr_tend x).add ih
      exact hfs S1
    simpa only [add_zero, mul_zero] using ((herr_tend (fun _ => false)).add hs).const_mul
      (lam * (1 + lam) ^ 2)
  refine squeeze_zero' ?_ ?_ hlim
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact cavityCoupledExpect_nonneg hn fun _ _ _ _ _ _ => abs_nonneg _
    · simp [hn]
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      let term_x (x : Fin d → Bool) (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
          (B C : Fin d → Fin (n - 2)) : ℝ :=
        let a := τ (cavRoot1 hn); let G' := cavityGraph G τ B C
        let pGa := (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
          σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (B i))) = x i), hcPMF G lam σ) /
          (1 - hcOccProb G lam a)
        let pG' := (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
          (∀ i : Fin d, ρ (B i) = x i) ∧ ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ) /
          (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ)
        |pGa - pG'| + |pG' - ∏ i : Fin d, if x i then hcMsg G' lam (B i) (C i)
          else 1 - hcMsg G' lam (B i) (C i)|
      have hpt : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
          |hcMsg G lam (τ (cavRoot1 hn)) (τ (cavEmb n (p.1 i0))) -
            hcBPMap d lam (fun j : Fin (d - 1) =>
              hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 ⟨j.1 + 1, by omega⟩)
                (p.2 ⟨j.1 + 1, by omega⟩))| ≤
          lam * (1 + lam) ^ 2 *
            (term_x (fun _ => false) G τ p.1 p.2 + ∑ x ∈ S1, term_x x G τ p.1 p.2) := by
        intro G hG τ hτ p hp
        set a := τ (cavRoot1 hn); set G' := cavityGraph G τ p.1 p.2
        set Ha := G.induce {v : Fin n | v ≠ a}
        have hadj0 : G.Adj a (τ (cavEmb n (p.1 i0))) :=
          ((Finset.mem_filter.mp hp).2.2.1 (p.1 i0)).mpr ⟨i0, rfl⟩
        obtain ⟨_, _, _, _, _, hmsg_id⟩ := hc_delete_vertex_identities G hlam a
        have hm_eq := hmsg_id (τ (cavEmb n (p.1 i0))) hadj0
        set A := ∑ σ ∈ Finset.univ.filter (fun σ : {v : Fin n // v ≠ a} → Bool =>
            ∀ w : {v : Fin n // v ≠ a}, G.Adj a w.1 → σ w = false), hcPMF Ha lam σ
        set r0 := hcOccProb Ha lam ⟨τ (cavEmb n (p.1 i0)), (G.ne_of_adj hadj0).symm⟩
        set Q : Fin d → ℝ := fun i => hcMsg G' lam (p.1 i) (p.2 i)
        set P := ∏ i : Fin d, (1 - Q i)
        set P' := ∏ j : Fin (d - 1), (1 - Q ⟨j.1 + 1, by omega⟩)
        have hM := isCavityMarked_of_valid hn hG hτ hp
        have hdegG' : ∀ u : Fin (n - 2), (G'.neighborFinset u).card ≤ d := fun u =>
          le_of_eq (mem_regGraphs_iff_card.mp (mem_regGraphs.mpr hM.1) u)
        have hQ_mem : ∀ i : Fin d, Q i ∈ hcMsgInterval d lam := fun i =>
          hcMsg_mem_interval G' hdegG' hlam (hM.2.1 i)
        have h1Q0 : 1 / (1 + lam) ≤ 1 - Q i0 := by
          have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
          linarith [(hQ_mem i0).2]
        have h1Q0_pos : 0 < 1 - Q i0 := lt_of_lt_of_le (by positivity) h1Q0
        have hP_split : P = (1 - Q i0) * P' := by
          dsimp only [P, P']
          have hcast : ∀ (k : ℕ) (hk : k + 1 = d) (f : Fin d → ℝ),
              ∏ i : Fin d, f i = f ⟨0, by omega⟩ * ∏ j : Fin k, f ⟨j.1 + 1, by omega⟩ := by
            intro k hk f; subst hk; rw [Fin.prod_univ_succ]; rfl
          exact hcast (d - 1) (Nat.sub_add_cancel (by omega)) (fun i => 1 - Q i)
        have hBP_eq : hcBPMap d lam (fun j : Fin (d - 1) => Q ⟨j.1 + 1, by omega⟩) =
            lam * P / (1 + lam * P - Q i0) := by
          dsimp only [hcBPMap]
          have hP'_nn : 0 ≤ P' := Finset.prod_nonneg fun j _ => by
            have h1 : lam / (1 + lam) ≤ 1 := (div_le_one h1lam).mpr (by linarith)
            linarith [(hQ_mem ⟨j.1 + 1, by omega⟩).2]
          have hden1 : 0 < 1 + lam * P' := by positivity
          have hden2 : 1 + lam * P - Q i0 = (1 - Q i0) * (1 + lam * P') := by
            rw [hP_split]; ring
          rw [hden2]
          change lam * P' / (1 + lam * P') = lam * P / ((1 - Q i0) * (1 + lam * P'))
          rw [hP_split]
          field_simp [h1Q0_pos.ne', hden1.ne']
        -- Bound `|lam * A / (1 + lam * A - r0) - lam * P / (1 + lam * P - Q i0)|`.
        have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF Ha hlam.le).1 _
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => by
          have h1 : lam / (1 + lam) ≤ 1 := (div_le_one h1lam).mpr (by linarith)
          linarith [(hQ_mem i).2]
        have hP_le1 : P ≤ 1 := (Finset.prod_le_prod₀ (fun i _ => by
          have h1 : lam / (1 + lam) ≤ 1 := (div_le_one h1lam).mpr (by linarith)
          linarith [(hQ_mem i).2]) fun i _ => by
          have h0 : 0 ≤ Q i := le_trans (by positivity) (hQ_mem i).1
          linarith).trans_eq Finset.prod_const_one
        have hr0_le : r0 ≤ lam / (1 + lam) := hcOccProb_le Ha hlam.le _
        have h1r0 : 1 / (1 + lam) ≤ 1 - r0 := by
          have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
          linarith
        have hD1_ge : 1 / (1 + lam) ≤ 1 + lam * A - r0 := by nlinarith
        have hD2_ge : 1 / (1 + lam) ≤ 1 + lam * P - Q i0 := by nlinarith
        have hD1_pos : 0 < 1 + lam * A - r0 := lt_of_lt_of_le (by positivity) hD1_ge
        have hD2_pos : 0 < 1 + lam * P - Q i0 := lt_of_lt_of_le (by positivity) hD2_ge
        have hinv_D : 1 / ((1 + lam * A - r0) * (1 + lam * P - Q i0)) ≤ (1 + lam) ^ 2 := by
          rw [div_le_iff₀ (mul_pos hD1_pos hD2_pos)]
          have h1 : 1 / (1 + lam) ^ 2 ≤ (1 + lam * A - r0) * (1 + lam * P - Q i0) := by
            rw [show 1 / (1 + lam) ^ 2 = (1 / (1 + lam)) * (1 / (1 + lam)) by
              field_simp [h1lam.ne']]
            exact mul_le_mul hD1_ge hD2_ge (by positivity) hD1_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos h1lam 2).le
          rwa [mul_one_div_cancel (pow_pos h1lam 2).ne'] at h2
        have hlip : |lam * A / (1 + lam * A - r0) - lam * P / (1 + lam * P - Q i0)| ≤
            lam * (1 + lam) ^ 2 * (|A - P| + |r0 - Q i0|) := by
          have hdiff : lam * A / (1 + lam * A - r0) - lam * P / (1 + lam * P - Q i0) =
              lam * ((A - P) * (1 - Q i0) + P * (r0 - Q i0)) /
                ((1 + lam * A - r0) * (1 + lam * P - Q i0)) := by
            field_simp [hD1_pos.ne', hD2_pos.ne']; ring
          have hQ0_nn : 0 ≤ Q i0 := le_trans (by positivity) (hQ_mem i0).1
          have h1Q0_le1 : 1 - Q i0 ≤ 1 := by linarith
          rw [hdiff, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (mul_pos hD1_pos hD2_pos),
            div_eq_mul_one_div]
          calc lam * |(A - P) * (1 - Q i0) + P * (r0 - Q i0)| *
                (1 / ((1 + lam * A - r0) * (1 + lam * P - Q i0)))
              ≤ lam * (|A - P| * (1 - Q i0) + P * |r0 - Q i0|) * (1 + lam) ^ 2 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hlam.le) hinv_D (by positivity)
                  (by positivity)
                calc |(A - P) * (1 - Q i0) + P * (r0 - Q i0)|
                    ≤ |(A - P) * (1 - Q i0)| + |P * (r0 - Q i0)| := abs_add_le _ _
                  _ = |A - P| * (1 - Q i0) + P * |r0 - Q i0| := by
                      rw [abs_mul, abs_mul, abs_of_pos h1Q0_pos, abs_of_nonneg hP_nn]
            _ ≤ lam * (|A - P| + |r0 - Q i0|) * (1 + lam) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (add_le_add ((mul_le_mul_of_nonneg_left h1Q0_le1 (abs_nonneg _)).trans_eq
                    (mul_one _))
                    ((mul_le_mul_of_nonneg_right hP_le1 (abs_nonneg _)).trans_eq (one_mul _)))
                  hlam.le) (by positivity)
            _ = _ := by ring
        -- Express `A` via `x = fun _ => false`, and `r0`, `Q i0` via sums over `S1`.
        have hAP : |A - P| ≤ term_x (fun _ => false) G τ p.1 p.2 := by
          have hA_eq : A = (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
              σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (p.1 i))) = false), hcPMF G lam σ) /
              (1 - hcOccProb G lam a) := by
            rw [← hc_delete_root_prob_eq hn hp hlam (fun _ => false)]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            have hdist : DistGeFour G a (τ (cavRoot2 hn)) := (Finset.mem_filter.mp hτ).2
            have hBiff := (Finset.mem_filter.mp hp).2.2.1
            ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h i; exact h _ ((hBiff (p.1 i)).mpr ⟨i, rfl⟩)
            · intro h ⟨w, hwa⟩ haw
              have hne_r1 : τ.symm w ≠ cavRoot1 hn := fun h1 =>
                hwa (by rw [← τ.apply_symm_apply w, h1])
              have hne_r2 : τ.symm w ≠ cavRoot2 hn := fun h2 => by
                have hw : w = τ (cavRoot2 hn) := by rw [← τ.apply_symm_apply w, h2]
                exact hdist.2.1 (hw ▸ haw)
              have hlt : (τ.symm w).1 < n - 2 := by
                have h1 := (τ.symm w).2
                have h2 : (τ.symm w).1 ≠ n - 2 := fun h' => hne_r1 (Fin.ext h')
                have h3 : (τ.symm w).1 ≠ n - 1 := fun h' => hne_r2 (Fin.ext h')
                omega
              have hw_eq : τ (cavEmb n ⟨(τ.symm w).1, hlt⟩) = w := by
                rw [show cavEmb n ⟨(τ.symm w).1, hlt⟩ = τ.symm w from Fin.ext rfl,
                  τ.apply_symm_apply]
              have haw' : G.Adj a (τ (cavEmb n ⟨(τ.symm w).1, hlt⟩)) := hw_eq.symm ▸ haw
              rcases (hBiff ⟨(τ.symm w).1, hlt⟩).mp haw' with ⟨i, hi⟩
              have hsub : (⟨τ (cavEmb n (p.1 i)),
                  (G.ne_of_adj ((hBiff (p.1 i)).mpr ⟨i, rfl⟩)).symm⟩ : {v : Fin n // v ≠ a}) =
                  ⟨w, hwa⟩ := Subtype.ext (by dsimp only; rw [hi, hw_eq])
              simpa only [hsub] using h i
          dsimp only [term_x]; rw [hA_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact abs_sub_le _
            ((∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                (∀ i : Fin d, ρ (p.1 i) = false) ∧ ∀ i : Fin d, ρ (p.2 i) = false),
                hcPMF G' lam ρ) /
              (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ)) _
        have hrQ : |r0 - Q i0| ≤ ∑ x ∈ S1, term_x x G τ p.1 p.2 := by
          let b_sub (i : Fin d) : {v : Fin n // v ≠ a} :=
            ⟨τ (cavEmb n (p.1 i)),
              (G.ne_of_adj (((Finset.mem_filter.mp hp).2.2.1 (p.1 i)).mpr ⟨i, rfl⟩)).symm⟩
          have hr0_sum : r0 = ∑ x ∈ S1,
              (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
                σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (p.1 i))) = x i), hcPMF G lam σ) /
              (1 - hcOccProb G lam a) := by
            have hdel_eq : ∀ x : Fin d → Bool,
                (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
                  σ a = false ∧ ∀ i : Fin d, σ (τ (cavEmb n (p.1 i))) = x i), hcPMF G lam σ) /
                  (1 - hcOccProb G lam a) =
                ∑ ρ ∈ Finset.univ.filter (fun ρ : {v : Fin n // v ≠ a} → Bool =>
                  ∀ i : Fin d, ρ (b_sub i) = x i), hcPMF Ha lam ρ :=
              fun x => (hc_delete_root_prob_eq hn hp hlam x).symm
            simp_rw [hdel_eq]
            dsimp only [r0, hcOccProb, marginal1]
            change ∑ σ ∈ Finset.univ.filter (fun σ : {v : Fin n // v ≠ a} → Bool =>
                σ (b_sub i0) = true), hcPMF Ha lam σ = _
            rw [← Finset.sum_fiberwise_of_maps_to
              (s := Finset.univ.filter fun ρ : {v : Fin n // v ≠ a} → Bool => ρ (b_sub i0) = true)
              (t := S1) (g := fun ρ i => ρ (b_sub i))
              (fun ρ hρ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2⟩)]
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr ?_ fun _ _ => rfl
            ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
            exact ⟨fun ⟨_, h⟩ i => h i,
              fun h => ⟨by rw [h i0]; exact (Finset.mem_filter.mp hx).2, h⟩⟩
          have hQ0_sum : Q i0 = ∑ x ∈ S1, ∏ i : Fin d, if x i then Q i else 1 - Q i := by
            have htot : ∀ f : Fin d → Bool → ℝ,
                ∑ x ∈ S1, ∏ i : Fin d, f i (x i) =
                  f i0 true * ∏ i ∈ Finset.univ.erase i0, (f i true + f i false) := fun f => by
              let rest : Finset ({i : Fin d // i ≠ i0} → Bool) := Finset.univ
              have hbij : ∑ x ∈ S1, ∏ i : Fin d, f i (x i) =
                  ∑ r ∈ rest, f i0 true * ∏ i : {i : Fin d // i ≠ i0}, f i.1 (r i) :=
                Finset.sum_nbij (fun x (i : {i : Fin d // i ≠ i0}) => x i.1)
                  (fun _ _ => Finset.mem_univ _)
                  (fun x₁ hx₁ x₂ hx₂ heq => funext fun i => by
                    by_cases hi : i = i0
                    · exact hi ▸ ((Finset.mem_filter.mp hx₁).2.trans
                        (Finset.mem_filter.mp hx₂).2.symm)
                    · exact congrFun heq ⟨i, hi⟩)
                  (fun r _ => ⟨fun i => if h : i = i0 then true else r ⟨i, h⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
                    funext fun ⟨i, hi⟩ => by simp [hi]⟩)
                  (fun x hx => by
                    rw [← Finset.mul_prod_erase Finset.univ
                      (fun i => f i (x i)) (Finset.mem_univ i0),
                      (Finset.mem_filter.mp hx).2]
                    congr 1
                    exact (Finset.prod_coe_sort (Finset.univ.erase i0)
                      (fun i => f i (x i))).symm.trans
                      (Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp)
                        (fun i : Finset.univ.erase i0 => f i.1 (x i.1))
                        (fun i : {i : Fin d // i ≠ i0} => f i.1 (x i.1))
                        fun _ => rfl))
              rw [hbij, ← Finset.mul_sum, ← Fintype.prod_sum]
              congr 1
              simp_rw [Fintype.sum_bool]
              exact (Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp)
                (fun i : Finset.univ.erase i0 => f i.1 true + f i.1 false)
                (fun i : {i : Fin d // i ≠ i0} => f i.1 true + f i.1 false)
                fun _ => rfl).symm.trans
                (Finset.prod_coe_sort (Finset.univ.erase i0) (fun i => f i true + f i false))
            rw [htot (fun i b => if b then Q i else 1 - Q i)]
            simp
          rw [hr0_sum, hQ0_sum, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          exact abs_sub_le _
            ((∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                (∀ i : Fin d, ρ (p.1 i) = x i) ∧ ∀ i : Fin d, ρ (p.2 i) = false),
                hcPMF G' lam ρ) /
              (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
                ∀ i : Fin d, ρ (p.2 i) = false), hcPMF G' lam ρ)) _
        rw [hm_eq, hBP_eq]
        exact hlip.trans (mul_le_mul_of_nonneg_left (add_le_add hAP hrQ) (by positivity))
      refine (cavityCoupledExpect_mono hn
        (Φ₂ := fun G τ B C => lam * (1 + lam) ^ 2 *
          (term_x (fun _ => false) G τ B C + ∑ x ∈ S1, term_x x G τ B C)) hpt).trans ?_
      rw [cavityCoupledExpect_const_mul, cavityCoupledExpect_add]
      have hsum_ce : cavityCoupledExpect (d := d) hn (fun G τ B C => ∑ x ∈ S1, term_x x G τ B C) =
          ∑ x ∈ S1, cavityCoupledExpect (d := d) hn (fun G τ B C => term_x x G τ B C) := by
        refine Finset.induction_on S1 (by simp [cavityCoupledExpect]) fun x t hx ih => ?_
        simp_rw [Finset.sum_insert hx]
        rw [cavityCoupledExpect_add, ih]
      have hterm_eq : ∀ x : Fin d → Bool,
          cavityCoupledExpect (d := d) hn (fun G τ B C => term_x x G τ B C) = err_x x n :=
        fun x => by
          dsimp only [err_x, term_x]; simp only [hn, ↓reduceDIte]
          exact cavityCoupledExpect_add hn _ _
      rw [hsum_ce, hterm_eq (fun _ => false)]
      exact le_of_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ => hterm_eq x)))
    · simp only [hn, ↓reduceDIte]
      simp [err_x, hn]

end RootApprox

/-! ### 5. Fact 4.9 (`fact:cavity-prob`) and Fact 4.10 (`fact:fixed-point`) -/

section CavityFacts49And410

/-- Coordinatewise Lipschitz bound for `hcRootMap d lam` and `hcBPMap d lam` on `hcMsgInterval`. -/
private lemma hcRootMap_lip {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (q : Fin d → ℝ) (i : Fin d) (x y : ℝ)
    (hq : ∀ j, q j ∈ hcMsgInterval d lam) (hx : x ∈ hcMsgInterval d lam)
    (hy : y ∈ hcMsgInterval d lam) :
    |hcRootMap d lam (Function.update q i x) - hcRootMap d lam (Function.update q i y)| ≤
      lam * |x - y| := by
  have h1lam : 0 < 1 + lam := by linarith
  have hmem_bd : ∀ z ∈ hcMsgInterval d lam, 0 ≤ 1 - z ∧ 1 - z ≤ 1 := fun z hz => by
    have h1 : lam / (1 + lam) ≤ 1 := (div_le_one h1lam).mpr (by linarith)
    exact ⟨by linarith [hz.2], by linarith [le_trans (by positivity) hz.1]⟩
  set Px := ∏ j : Fin d, (1 - Function.update q i x j)
  set Py := ∏ j : Fin d, (1 - Function.update q i y j)
  have hPx_nn : 0 ≤ Px := Finset.prod_nonneg fun j _ => by
    by_cases hj : j = i
    · subst hj; simp [(hmem_bd x hx).1]
    · simp [hj, (hmem_bd _ (hq j)).1]
  have hPy_nn : 0 ≤ Py := Finset.prod_nonneg fun j _ => by
    by_cases hj : j = i
    · subst hj; simp [(hmem_bd y hy).1]
    · simp [hj, (hmem_bd _ (hq j)).1]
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
    have hsplit : ∀ z : ℝ, (∏ j : Fin d, (1 - Function.update q i z j)) =
        (1 - z) * ∏ j ∈ Finset.univ.erase i, (1 - q j) := fun z => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    dsimp only [Px, Py]; rw [hsplit x, hsplit y, ← sub_mul, abs_mul,
      show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
    have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, (1 - q j) :=
      Finset.prod_nonneg fun j _ => (hmem_bd _ (hq j)).1
    have hrest_le : ∏ j ∈ Finset.univ.erase i, (1 - q j) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun j _ => (hmem_bd _ (hq j)).1)
        fun j _ => (hmem_bd _ (hq j)).2).trans_eq Finset.prod_const_one
    rw [abs_of_nonneg hrest_nn]
    exact (mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)).trans_eq (mul_one _)
  exact hlip1.trans (mul_le_mul_of_nonneg_left hP_diff hlam.le)

/-- `hcRootMap d lam q` lies in `[λ/(1+λ)^{d+1}, λ/(1+λ)]` whenever `∀ i, q i ∈ hcMsgInterval`. -/
private lemma hcRootMap_mem_occ_interval {d : ℕ} {lam : ℝ} (hlam : 0 < lam) {q : Fin d → ℝ}
    (hq : ∀ i, q i ∈ hcMsgInterval d lam) :
    hcRootMap d lam q ∈ Set.Icc (lam / (1 + lam) ^ (d + 1)) (lam / (1 + lam)) := by
  have h1lam : 0 < 1 + lam := by linarith
  set P := ∏ i : Fin d, (1 - q i)
  have h1q : ∀ i, 1 / (1 + lam) ≤ 1 - q i ∧ 1 - q i ≤ 1 := fun i => by
    have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
    exact ⟨by linarith [(hq i).2], by linarith [le_trans (by positivity) (hq i).1]⟩
  have hP_lo : 1 / (1 + lam) ^ d ≤ P := by
    calc 1 / (1 + lam) ^ d = ∏ _i : Fin d, (1 / (1 + lam)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (h1q i).1
  have hP_hi : P ≤ 1 := (Finset.prod_le_prod₀ (fun i _ => le_trans (by positivity) (h1q i).1)
    fun i _ => (h1q i).2).trans_eq Finset.prod_const_one
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_lo
  constructor
  · dsimp only [hcRootMap]
    rw [div_le_div_iff₀ (pow_pos h1lam (d + 1)) (by positivity)]
    have h1 : lam * (1 + lam * P) ≤ lam * (1 + lam) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hlam.le
    have h3 : 1 ≤ (1 + lam) ^ d * P := by
      have := mul_le_mul_of_nonneg_left hP_lo (pow_pos h1lam d).le
      rwa [mul_one_div_cancel (pow_pos h1lam d).ne'] at this
    calc lam * (1 + lam * P) ≤ lam * (1 + lam) := h1
      _ = lam * (1 + lam) * 1 := (mul_one _).symm
      _ ≤ lam * (1 + lam) * ((1 + lam) ^ d * P) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = lam * P * (1 + lam) ^ (d + 1) := by rw [pow_succ]; ring
  · dsimp only [hcRootMap]
    rw [div_le_div_iff₀ (by positivity) h1lam]; nlinarith

/-- **Fact 4.9 (`fact:cavity-prob`)**: for every bounded Lipschitz test function `φ` on the
occupation interval `[λ/(1+λ)^{d+1}, λ/(1+λ)]`,
`𝔼_{G ∼ 𝒢_{n,d}}[(1/n) ∑_v φ(p_{v,G})] - 𝔼_{G ∼ 𝒢_{n,d}}[∫ φ(𝒰(q)) dη_G^{\otimes d}(q)] → 0`. -/
theorem hc_cavity_prob_expect_tendsto {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    {φ : ℝ → ℝ}
    (hφ_bd : ∀ p ∈ Set.Icc ((hardcoreFugacity d (α : ℂ)).re /
        (1 + (hardcoreFugacity d (α : ℂ)).re) ^ (d + 1))
        ((hardcoreFugacity d (α : ℂ)).re / (1 + (hardcoreFugacity d (α : ℂ)).re)), |φ p| ≤ M)
    (hφ_lip : ∀ p ∈ Set.Icc ((hardcoreFugacity d (α : ℂ)).re /
        (1 + (hardcoreFugacity d (α : ℂ)).re) ^ (d + 1))
        ((hardcoreFugacity d (α : ℂ)).re / (1 + (hardcoreFugacity d (α : ℂ)).re)),
      ∀ q ∈ Set.Icc ((hardcoreFugacity d (α : ℂ)).re /
        (1 + (hardcoreFugacity d (α : ℂ)).re) ^ (d + 1))
        ((hardcoreFugacity d (α : ℂ)).re / (1 + (hardcoreFugacity d (α : ℂ)).re)),
      |φ p - φ q| ≤ L * |p - q|) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ =>
        (∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, φ (hcOccProb G lam v) ∂rrgMeasure d n) -
        ∫ G, hcMsgProdAvg d d G lam (fun q => φ (hcRootMap d lam q)) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  set Ip := Set.Icc (lam / (1 + lam) ^ (d + 1)) (lam / (1 + lam))
  let F : (Fin d → ℝ) → ℝ := fun q => φ (hcRootMap d lam q)
  have hF_bd : ∀ q : Fin d → ℝ, (∀ i, q i ∈ hcMsgInterval d lam) → |F q| ≤ M :=
    fun q hq => hφ_bd _ (hcRootMap_mem_occ_interval hlam hq)
  have hF_lip : ∀ (q : Fin d → ℝ) (i : Fin d) (x y : ℝ),
      (∀ j, q j ∈ hcMsgInterval d lam) → x ∈ hcMsgInterval d lam → y ∈ hcMsgInterval d lam →
      |F (Function.update q i x) - F (Function.update q i y)| ≤ (L * lam) * |x - y| :=
    fun q i x y hq hx hy => by
      have hqx : ∀ j, Function.update q i x j ∈ hcMsgInterval d lam := fun j => by
        by_cases hj : j = i
        · subst hj; simpa using hx
        · simpa [hj] using hq j
      have hqy : ∀ j, Function.update q i y j ∈ hcMsgInterval d lam := fun j => by
        by_cases hj : j = i
        · subst hj; simpa using hy
        · simpa [hj] using hq j
      exact (hφ_lip _ (hcRootMap_mem_occ_interval hlam hqx) _
        (hcRootMap_mem_occ_interval hlam hqy)).trans
        ((mul_le_mul_of_nonneg_left (hcRootMap_lip hlam q i x y hq hx hy) hL).trans_eq
          (by ring))
  obtain ⟨K_c, hKc_pos, hcomp⟩ := cavity_increment_comparison hd
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hocc_ap := hc_root_occ_approx hd hα hα2 hrs
  have hstab := hc_cavity_switch_prod_msg_stability d hd hα hα2 hrs hM (by positivity) hF_bd hF_lip
  let D : ℕ := 1 + d + d ^ 2 + d ^ 3
  have hlim : Tendsto (fun n : ℕ =>
      (2 * (D : ℝ) * M + 4 * K_c * M) / (n : ℝ) +
      L * (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
        |hcOccProb G lam (τ (cavRoot1 hn)) -
          hcRootMap d lam (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))|) else 0) +
      (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
        |hcMsgProdAvg d d G lam F - hcMsgProdAvg d d (cavityGraph G τ B C) lam F|) else 0))
      (admissibleFilter d) (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (2 * (D : ℝ) * M + 4 * K_c * M) / (n : ℝ))
        (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (D : ℝ) * M + 4 * K_c * M)).mono_left
        (inf_le_left : admissibleFilter d ≤ Filter.atTop)
    have hb := hocc_ap.const_mul L
    rw [mul_zero] at hb
    simpa only [add_zero] using (ha.add hb).add hstab
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, max 4 (2 * (1 + d + d ^ 2 + d ^ 3)) ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨max 4 (2 * (1 + d + d ^ 2 + d ^ 3)), fun _ h => h⟩)
  filter_upwards [hcomp, hmrn_ev, hbig] with n hcomp_n hmrn hn_big
  have hn : 2 ≤ n := by omega
  simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
  rcases hcomp_n hn with ⟨hK_supp, hK_mass, hK_rn⟩
  rcases hmrn hn with ⟨hne, hne2, hvp, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Step 1: `𝔼_G[(1/n) ∑_v φ(p_v)]` vs `𝔼_{𝕄_n}[φ(p_a)]`.
  let g_u : SimpleGraph (Fin n) → Fin n → Fin n → ℝ := fun G u _ =>
    if G ∈ regGraphs d n then φ (hcOccProb G lam u) else 0
  have hgu_bd : ∀ G u v, |g_u G u v| ≤ M := fun G u _ => by
    dsimp only [g_u]; split_ifs with hG
    · refine hφ_bd _ ⟨?_, hcOccProb_le G hlam.le u⟩
      have := hcOccProb_ge G hlam u; rwa [mem_regGraphs_iff_card.mp hG u] at this
    · rwa [abs_zero]
  have h1 : |cavityCoupledExpect (d := d) hn
      (fun G τ _ _ => φ (hcOccProb G lam (τ (cavRoot1 hn)))) -
      ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, φ (hcOccProb G lam v) ∂rrgMeasure d n| ≤
      2 * (D : ℝ) * M / (n : ℝ) := by
    have hrp := cavityCoupledExpect_root_pair_diff (d := d) hn hne (by omega) hM hgu_bd
    have hL : cavityCoupledExpect (d := d) hn (fun G τ _ _ => g_u G (τ (cavRoot1 hn))
        (τ (cavRoot2 hn))) = cavityCoupledExpect (d := d) hn (fun G τ _ _ =>
        φ (hcOccProb G lam (τ (cavRoot1 hn)))) := by
      simp only [cavityCoupledExpect]; congr 1
      refine Finset.sum_congr rfl fun G hG => congrArg _ (Finset.sum_congr rfl fun _ _ =>
        congrArg _ (Finset.sum_congr rfl fun _ _ => by
          dsimp only [g_u]; simp only [hG, ↓reduceIte]))
    have hR : ∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, g_u G u v ∂rrgMeasure d n =
        ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, φ (hcOccProb G lam v) ∂rrgMeasure d n := by
      rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne]; congr 1
      refine Finset.sum_congr rfl fun G hG => ?_
      dsimp only [g_u]; simp only [hG, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hn_pos.ne']
    rwa [hL, hR] at hrp
  -- Step 2: `𝔼_{𝕄_n}[φ(p_a)]` vs `𝔼_{𝕄_n}[F(Q)]`.
  have h2 : |cavityCoupledExpect (d := d) hn
      (fun G τ _ _ => φ (hcOccProb G lam (τ (cavRoot1 hn)))) -
      cavityCoupledExpect (d := d) hn (fun G τ B C =>
        F (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i)))| ≤
      L * cavityCoupledExpect (d := d) hn (fun G τ B C =>
        |hcOccProb G lam (τ (cavRoot1 hn)) -
          hcRootMap d lam (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))|) := by
    rw [← cavityCoupledExpect_sub]
    refine (abs_cavityCoupledExpect_le hn _).trans ?_
    have hpt2 : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
        |φ (hcOccProb G lam (τ (cavRoot1 hn))) -
          F (fun i => hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 i) (p.2 i))| ≤
        L * |hcOccProb G lam (τ (cavRoot1 hn)) -
          hcRootMap d lam (fun i => hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 i) (p.2 i))| := by
      intro G hG τ hτ p hp
      have hM_v := isCavityMarked_of_valid hn hG hτ hp
      have hdegG' : ∀ u : Fin (n - 2), ((cavityGraph G τ p.1 p.2).neighborFinset u).card ≤ d :=
        fun u => le_of_eq (mem_regGraphs_iff_card.mp (mem_regGraphs.mpr hM_v.1) u)
      have hp_mem : hcOccProb G lam (τ (cavRoot1 hn)) ∈ Ip :=
        ⟨by have := hcOccProb_ge G hlam (τ (cavRoot1 hn))
            rwa [mem_regGraphs_iff_card.mp hG _] at this, hcOccProb_le G hlam.le _⟩
      have hU_mem : hcRootMap d lam (fun i => hcMsg (cavityGraph G τ p.1 p.2) lam (p.1 i) (p.2 i)) ∈
          Ip := hcRootMap_mem_occ_interval hlam fun i =>
        hcMsg_mem_interval _ hdegG' hlam (hM_v.2.1 i)
      exact hφ_lip _ hp_mem _ hU_mem
    refine (cavityCoupledExpect_mono hn
      (Φ₂ := fun G τ B C => L * |hcOccProb G lam (τ (cavRoot1 hn)) -
        hcRootMap d lam (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))|) hpt2).trans ?_
    rw [cavityCoupledExpect_const_mul]
  -- Step 3: `𝔼_{𝕄_n}[F(Q)]` vs `𝔼_{H ∼ 𝒢_{n-2,d}}[hcMsgProdAvg d d H lam F]`.
  let Ψ : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ := fun H e =>
    if H ∈ regGraphs d (n - 2) ∧ ∀ i : Fin d, H.Adj (e i).1 (e i).2 then
      F (fun i => hcMsg H lam (e i).1 (e i).2) else 0
  have hΨ_bd : ∀ H e, |Ψ H e| ≤ M := fun H e => by
    dsimp only [Ψ]; split_ifs with hv
    · have hdegH : ∀ u : Fin (n - 2), (H.neighborFinset u).card ≤ d := fun u =>
        le_of_eq (mem_regGraphs_iff_card.mp hv.1 u)
      exact hF_bd _ fun i => hcMsg_mem_interval H hdegH hlam (hv.2 i)
    · rwa [abs_zero]
  have href_eq : cavityRefExpect d (n - 2) Ψ =
      ∫ H, hcMsgProdAvg d d H lam F ∂rrgMeasure d (n - 2) := by
    rw [cavityRefExpect, integral_rrgMeasure_eq_avg hne2, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (regGraphs d (n - 2)))]
    · refine Finset.sum_congr rfl fun H hH => ?_
      dsimp only [hcMsgProdAvg, Ψ]
      have hE_eq : Fintype.piFinset (fun _ : Fin d => dirEdges H) =
          Finset.univ.filter fun e : Fin d → Fin (n - 2) × Fin (n - 2) =>
            ∀ i : Fin d, H.Adj (e i).1 (e i).2 := by
        ext e; simp [Fintype.mem_piFinset, dirEdges]
      rw [hE_eq, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hadj : ∀ i : Fin d, H.Adj (e i).1 (e i).2
      · simp only [cavityRefPMF, hH, eq_true hadj, and_self, ↓reduceIte]; ring
      · simp only [cavityRefPMF, hH, eq_false hadj, and_false, ↓reduceIte, mul_zero]
    · intro H _ hH; exact Finset.sum_eq_zero fun e _ => by simp [cavityRefPMF, hH]
  have h3 : |cavityCoupledExpect (d := d) hn (fun G τ B C =>
        F (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))) -
      ∫ H, hcMsgProdAvg d d H lam F ∂rrgMeasure d (n - 2)| ≤ 2 * K_c * M / (n : ℝ) := by
    have hce := cavity_expect_diff_le hn K_c M hM hK_supp hK_mass hK_rn
      (by omega) (by omega) hne2 hΨ_bd
    have hL : cavityCoupledExpect (d := d) hn (fun G τ B C =>
        Ψ (cavityGraph G τ B C) (fun i => (B i, C i))) =
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          F (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))) := by
      simp only [cavityCoupledExpect]
      refine congrArg _ (Finset.sum_congr rfl fun G hG =>
        congrArg _ (Finset.sum_congr rfl fun τ hτ =>
          congrArg _ (Finset.sum_congr rfl fun p hp => ?_)))
      have hM_v := isCavityMarked_of_valid hn hG hτ hp
      have hG' : cavityGraph G τ p.1 p.2 ∈ regGraphs d (n - 2) := mem_regGraphs.mpr hM_v.1
      dsimp only [Ψ]; simp only [hG', eq_true hM_v.2.1, and_self, ↓reduceIte]
    rwa [hL, href_eq] at hce
  -- Step 4: `𝔼_{H ∼ 𝒢_{n-2,d}}[hcMsgProdAvg d d H lam F]` vs `𝔼_G[hcMsgProdAvg d d G lam F]`.
  let gF : SimpleGraph (Fin (n - 2)) → ℝ := fun H =>
    if H ∈ regGraphs d (n - 2) then hcMsgProdAvg d d H lam F else 0
  have hgF_bd : ∀ H, |gF H| ≤ M := fun H => by
    dsimp only [gF]; split_ifs with hH
    · have hdegH : ∀ u : Fin (n - 2), (H.neighborFinset u).card ≤ d := fun u =>
        le_of_eq (mem_regGraphs_iff_card.mp hH u)
      have hdn2_pos : (0 : ℝ) < ((d : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ d :=
        pow_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) d
      dsimp only [hcMsgProdAvg]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hdn2_pos)]
      calc _ ≤ (1 / (((d : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ d)) *
            ∑ _e ∈ Fintype.piFinset (fun _ : Fin d => dirEdges H), M :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e he => hF_bd _ fun i => hcMsg_mem_interval H hdegH hlam
                (Finset.mem_filter.mp (Fintype.mem_piFinset.mp he i)).2)) (by positivity)
        _ = M := by
            rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, card_dirEdges_eq hH, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
              ← mul_assoc, one_div_mul_cancel hdn2_pos.ne', one_mul]
    · rwa [abs_zero]
  have h4 : |cavityCoupledExpect (d := d) hn (fun G τ B C =>
        hcMsgProdAvg d d (cavityGraph G τ B C) lam F) -
      ∫ H, hcMsgProdAvg d d H lam F ∂rrgMeasure d (n - 2)| ≤ 2 * K_c * M / (n : ℝ) := by
    have hce := cavity_expect_diff_le hn K_c M hM hK_supp hK_mass hK_rn
      (by omega) (by omega) hne2 (Ψ := fun H _ => gF H) fun H _ => hgF_bd H
    have hL : cavityCoupledExpect (d := d) hn (fun G τ B C => gF (cavityGraph G τ B C)) =
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          hcMsgProdAvg d d (cavityGraph G τ B C) lam F) := by
      simp only [cavityCoupledExpect]
      refine congrArg _ (Finset.sum_congr rfl fun G hG =>
        congrArg _ (Finset.sum_congr rfl fun τ hτ =>
          congrArg _ (Finset.sum_congr rfl fun p hp => by
            have hG' : cavityGraph G τ p.1 p.2 ∈ regGraphs d (n - 2) :=
              mem_regGraphs.mpr (isCavityMarked_of_valid hn hG hτ hp).1
            dsimp only [gF]; simp only [hG', ↓reduceIte])))
    have hR : cavityRefExpect d (n - 2) (fun H _ => gF H) =
        ∫ H, hcMsgProdAvg d d H lam F ∂rrgMeasure d (n - 2) := by
      rw [cavityRefExpect_graph_only (by omega) (by omega) hne2 gF,
        integral_rrgMeasure_eq_avg hne2, integral_rrgMeasure_eq_avg hne2]
      congr 1; exact Finset.sum_congr rfl fun H hH => by dsimp only [gF]; simp only [hH, ↓reduceIte]
    rwa [hL, hR] at hce
  have h5 : |cavityCoupledExpect (d := d) hn (fun G τ B C =>
        hcMsgProdAvg d d (cavityGraph G τ B C) lam F) -
      ∫ G, hcMsgProdAvg d d G lam F ∂rrgMeasure d n| ≤
      cavityCoupledExpect (d := d) hn (fun G τ B C =>
        |hcMsgProdAvg d d G lam F - hcMsgProdAvg d d (cavityGraph G τ B C) lam F|) := by
    rw [abs_sub_comm, ← cavityCoupledExpect_graph_only hn hne hvp, ← cavityCoupledExpect_sub]
    exact abs_cavityCoupledExpect_le hn _
  -- Combine Steps 1–5 by triangle inequality.
  have ht1 := abs_sub_le
    (∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, φ (hcOccProb G lam v) ∂rrgMeasure d n)
    (cavityCoupledExpect (d := d) hn (fun G τ _ _ => φ (hcOccProb G lam (τ (cavRoot1 hn)))))
    (∫ G, hcMsgProdAvg d d G lam F ∂rrgMeasure d n)
  have ht2 := abs_sub_le
    (cavityCoupledExpect (d := d) hn (fun G τ _ _ => φ (hcOccProb G lam (τ (cavRoot1 hn)))))
    (cavityCoupledExpect (d := d) hn (fun G τ B C =>
      F (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))))
    (∫ G, hcMsgProdAvg d d G lam F ∂rrgMeasure d n)
  have ht3 := abs_sub_le
    (cavityCoupledExpect (d := d) hn (fun G τ B C =>
      F (fun i => hcMsg (cavityGraph G τ B C) lam (B i) (C i))))
    (∫ H, hcMsgProdAvg d d H lam F ∂rrgMeasure d (n - 2))
    (∫ G, hcMsgProdAvg d d G lam F ∂rrgMeasure d n)
  have ht4 := abs_sub_le
    (∫ H, hcMsgProdAvg d d H lam F ∂rrgMeasure d (n - 2))
    (cavityCoupledExpect (d := d) hn (fun G τ B C =>
      hcMsgProdAvg d d (cavityGraph G τ B C) lam F))
    (∫ G, hcMsgProdAvg d d G lam F ∂rrgMeasure d n)
  rw [abs_sub_comm] at h1 h4
  have hadd : (2 * (D : ℝ) * M + 4 * K_c * M) / (n : ℝ) =
      2 * (D : ℝ) * M / (n : ℝ) + 2 * K_c * M / (n : ℝ) + 2 * K_c * M / (n : ℝ) := by ring
  dsimp only [D] at hadd
  exact ht1.trans ((add_le_add h1 (ht2.trans (add_le_add h2
    (ht3.trans (add_le_add h3 (ht4.trans (add_le_add h4 h5))))))).trans_eq
    (by rw [hadd]; ring))

/-- **Empirical cavity free-energy increment formula** (combining Eq. 16 and Fact 4.9):
`F̄_n - F̄_{n-2} - 𝔼_G[(2 - d) ∫ log(1 + λ ∏(1 - q_i)) dη_G^d - d ∫ log(1 - q) dη_G] → 0`. -/
theorem hc_cavity_increment_empirical {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ =>
        (∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n -
          ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d (n - 2)) -
        ∫ G, ((2 - (d : ℝ)) *
            hcMsgProdAvg d d G lam (fun q => Real.log (1 + lam * ∏ i : Fin d, (1 - q i))) -
          (d : ℝ) * hcMsgAvg d G lam (fun q => Real.log (1 - q))) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  have hinc := hc_cavity_marginal_increment hd hα hα2 hrs
  set c0 : ℝ := lam / (1 + lam) ^ (d + 1)
  have hc0_pos : 0 < c0 := by positivity
  have hlog_lip : ∀ {c x y : ℝ}, 0 < c → c ≤ x → c ≤ y →
      |Real.log x - Real.log y| ≤ (1 / c) * |x - y| := fun {c x y} hc hx hy => by
    have hstep : ∀ {a b : ℝ}, c ≤ a → a ≤ b → Real.log b - Real.log a ≤ (1 / c) * (b - a) :=
      fun {a b} ha hab => by
        have ha_pos : 0 < a := lt_of_lt_of_le hc ha
        rw [← Real.log_div (lt_of_lt_of_le ha_pos hab).ne' ha_pos.ne']
        calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos
              (lt_of_lt_of_le ha_pos hab) ha_pos)
          _ = (b - a) / a := by field_simp [ha_pos.ne']
          _ ≤ (b - a) / c := div_le_div_of_nonneg_left (by linarith) hc ha
          _ = (1 / c) * (b - a) := by ring
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (lt_of_lt_of_le hc hx) hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
      exact hstep hx hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc hy) hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hstep hy hyx
  -- Apply Fact 4.9 to `φ₁(p) = log(1 - p)` and `φ₂(p) = log p`.
  have hφ1 := hc_cavity_prob_expect_tendsto hd hα hα2 hrs
    (M := Real.log (1 + lam)) (L := 1 + lam) (Real.log_nonneg (by linarith)) h1lam.le
    (φ := fun p => Real.log (1 - p))
    (fun p hp => by
      have hlo : 1 / (1 + lam) ≤ 1 - p := by
        have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
        linarith [hp.2]
      have hhi : 1 - p ≤ 1 := by linarith [le_trans hc0_pos.le hp.1]
      rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le (by positivity) hlo).le hhi), neg_le]
      have := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (1 + lam)) hlo
      rw [one_div, Real.log_inv] at this; linarith)
    (fun p hp q hq => by
      have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
      have h1 := hlog_lip (x := 1 - p) (y := 1 - q) (by positivity : (0 : ℝ) < 1 / (1 + lam))
        (by linarith [hp.2]) (by linarith [hq.2])
      rwa [one_div_one_div, show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg] at h1)
  have hφ2 := hc_cavity_prob_expect_tendsto hd hα hα2 hrs
    (M := |Real.log c0|) (L := 1 / c0) (abs_nonneg _) (by positivity)
    (φ := fun p => Real.log p)
    (fun p hp => by
      have hc0_le1 : c0 ≤ 1 := by
        dsimp only [c0]; rw [div_le_one (pow_pos h1lam _)]
        have h1 : lam ≤ 1 + lam := by linarith
        have h2 : 1 + lam ≤ (1 + lam) ^ (d + 1) := le_self_pow₀ (by linarith) (by omega)
        linarith
      have hp_le1 : p ≤ 1 := hp.2.trans ((div_le_one h1lam).mpr (by linarith))
      rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le hc0_pos hp.1).le hp_le1),
        abs_of_nonpos (Real.log_nonpos hc0_pos.le hc0_le1)]
      linarith [Real.log_le_log hc0_pos hp.1])
    (fun p hp q hq => hlog_lip hc0_pos hp.1 hq.1)
  have hcomb : Tendsto (fun n : ℕ =>
      ((∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n -
          ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d (n - 2)) -
        (Real.log lam +
          ((d : ℝ) - 1) * ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v)
            ∂rrgMeasure d n -
          ∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (hcOccProb G lam v) ∂rrgMeasure d n)) +
      ((d : ℝ) - 1) * ((∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (1 - hcOccProb G lam v)
          ∂rrgMeasure d n) -
        ∫ G, hcMsgProdAvg d d G lam (fun q => Real.log (1 - hcRootMap d lam q)) ∂rrgMeasure d n) -
      ((∫ G, (1 / (n : ℝ)) * ∑ v : Fin n, Real.log (hcOccProb G lam v) ∂rrgMeasure d n) -
        ∫ G, hcMsgProdAvg d d G lam (fun q => Real.log (hcRootMap d lam q)) ∂rrgMeasure d n))
      (admissibleFilter d) (𝓝 0) := by
    have h1 := hφ1.const_mul ((d : ℝ) - 1)
    rw [mul_zero] at h1
    simpa only [add_zero, sub_zero] using (hinc.add h1).sub hφ2
  refine hcomb.congr' ?_
  obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hge2 : ∀ᶠ n : ℕ in admissibleFilter d, 2 ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩)
  filter_upwards [hmrn_ev, hge2] with n hmrn hn
  rcases hmrn hn with ⟨hne, _, _, _, _⟩
  have hdn_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  -- Identify the empirical integral on every `G ∈ regGraphs d n`.
  have halg : ∀ G ∈ regGraphs d n,
      Real.log lam + ((d : ℝ) - 1) *
          hcMsgProdAvg d d G lam (fun q => Real.log (1 - hcRootMap d lam q)) -
        hcMsgProdAvg d d G lam (fun q => Real.log (hcRootMap d lam q)) =
      (2 - (d : ℝ)) *
          hcMsgProdAvg d d G lam (fun q => Real.log (1 + lam * ∏ i : Fin d, (1 - q i))) -
        (d : ℝ) * hcMsgAvg d G lam (fun q => Real.log (1 - q)) := by
    intro G hG
    have hdegG : ∀ v : Fin n, (G.neighborFinset v).card ≤ d := fun v =>
      le_of_eq (mem_regGraphs_iff_card.mp hG v)
    have hcard_E : #(Fintype.piFinset (fun _ : Fin d => dirEdges G)) = (d * n) ^ d := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        card_dirEdges_eq hG]
    have hconst_avg : Real.log lam = hcMsgProdAvg d d G lam (fun _ => Real.log lam) := by
      dsimp only [hcMsgProdAvg]
      rw [Finset.sum_const, hcard_E, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, ← mul_assoc,
        one_div_mul_cancel (pow_pos hdn_pos d).ne', one_mul]
    have hcoord_avg : hcMsgProdAvg d d G lam (fun q => ∑ i : Fin d, Real.log (1 - q i)) =
        (d : ℝ) * hcMsgAvg d G lam (fun q => Real.log (1 - q)) := by
      dsimp only [hcMsgProdAvg, hcMsgAvg]
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin d,
          ∑ e ∈ Fintype.piFinset (fun _ : Fin d => dirEdges G),
            Real.log (1 - hcMsg G lam (e i).1 (e i).2) =
          (((d : ℝ) * (n : ℝ)) ^ (d - 1)) *
            ∑ p ∈ dirEdges G, Real.log (1 - hcMsg G lam p.1 p.2) := by
        intro i
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Fintype.piFinset (fun _ : Fin d => dirEdges G))
          (t := dirEdges G) (g := fun e => e i) (fun e he => Fintype.mem_piFinset.mp he i),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hfib : #((Fintype.piFinset (fun _ : Fin d => dirEdges G)).filter fun e => e i = p) =
            (d * n) ^ (d - 1) := by
          let rest := Fintype.piFinset (fun _ : {j : Fin d // j ≠ i} => dirEdges G)
          have hbij := Finset.card_nbij
            (s := (Fintype.piFinset (fun _ : Fin d => dirEdges G)).filter fun e => e i = p)
            (t := rest) (fun e (j : {j : Fin d // j ≠ i}) => e j.1)
            (fun e he => Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j =>
              Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1 j.1))
            (fun e₁ he₁ e₂ he₂ heq => funext fun j => by
              by_cases hj : j = i
              · exact hj ▸ ((Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.trans
                  (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.symm)
              · exact congrFun heq ⟨j, hj⟩)
            (fun r hr => ⟨fun j => if h : j = i then p else r ⟨j, h⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => by
                split_ifs with hj
                · exact hp
                · exact Fintype.mem_piFinset.mp (Finset.mem_coe.mp hr) ⟨j, hj⟩, by simp⟩),
              funext fun ⟨j, hj⟩ => by simp [hj]⟩)
          rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, card_dirEdges_eq hG]
        rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
          Finset.sum_const, hfib, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow : ((d : ℝ) * (n : ℝ)) ^ d =
          ((d : ℝ) * (n : ℝ)) * ((d : ℝ) * (n : ℝ)) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [hpow]; field_simp [hdn_pos.ne', (pow_pos hdn_pos (d - 1)).ne']
    rw [hconst_avg, ← hcoord_avg]
    dsimp only [hcMsgProdAvg]
    rw [← mul_assoc, mul_comm ((d : ℝ) - 1), mul_assoc, ← mul_add, ← mul_sub,
      ← mul_assoc (2 - (d : ℝ)), mul_comm (2 - (d : ℝ)), mul_assoc, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    set q : Fin d → ℝ := fun i => hcMsg G lam (e i).1 (e i).2
    have hq_mem : ∀ i, q i ∈ hcMsgInterval d lam := fun i =>
      hcMsg_mem_interval G hdegG hlam (Finset.mem_filter.mp (Fintype.mem_piFinset.mp he i)).2
    set P := ∏ i : Fin d, (1 - q i)
    have h1q_pos : ∀ i, 0 < 1 - q i := fun i => by
      have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
      linarith [(hq_mem i).2, show (0 : ℝ) < 1 / (1 + lam) by positivity]
    have hP_pos : 0 < P := Finset.prod_pos fun i _ => h1q_pos i
    have hV_pos : 0 < 1 + lam * P := by positivity
    have h1U : 1 - hcRootMap d lam q = 1 / (1 + lam * P) := by
      change 1 - lam * P / (1 + lam * P) = 1 / (1 + lam * P)
      field_simp [hV_pos.ne']; ring
    rw [h1U, one_div, Real.log_inv, hcRootMap, Real.log_div (mul_pos hlam hP_pos).ne' hV_pos.ne',
      Real.log_mul hlam.ne' hP_pos.ne', Real.log_prod fun i _ => (h1q_pos i).ne']
    ring
  have hint_eq : Real.log lam +
      ((d : ℝ) - 1) * ∫ G, hcMsgProdAvg d d G lam (fun q => Real.log (1 - hcRootMap d lam q))
        ∂rrgMeasure d n -
      ∫ G, hcMsgProdAvg d d G lam (fun q => Real.log (hcRootMap d lam q)) ∂rrgMeasure d n =
      ∫ G, ((2 - (d : ℝ)) *
          hcMsgProdAvg d d G lam (fun q => Real.log (1 + lam * ∏ i : Fin d, (1 - q i))) -
        (d : ℝ) * hcMsgAvg d G lam (fun q => Real.log (1 - q))) ∂rrgMeasure d n := by
    rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne,
      integral_rrgMeasure_eq_avg hne]
    have h1 : Real.log lam = (1 / (#(regGraphs d n) : ℝ)) * ∑ _G ∈ regGraphs d n, Real.log lam := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'), one_mul]
    conv_lhs => rw [h1]
    rw [← mul_assoc, mul_comm ((d : ℝ) - 1), mul_assoc, ← mul_add, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun G hG => halg G hG
  rw [← hint_eq]; ring

end CavityFacts49And410

end Papers.arxiv_2610_40510
