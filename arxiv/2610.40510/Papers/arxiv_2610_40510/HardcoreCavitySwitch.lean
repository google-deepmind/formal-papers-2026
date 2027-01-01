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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardcore Cavity Identities and Switch Stability (Eq. 15 and Fact A.2)

Formalizes canonical weight positivity, the exact two-root cavity weight bijection and Eq. (15),
bounded density of the switched Gibbs law, and **Fact A.2** (`fact:cavity-switch-stability`) for
both single-site occupation probabilities and `k`-fold empirical BP cavity message averages of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Canonical Hardcore Weight Positivity & Cavity Weight Bijection (Eq. 15) -/

section CavityIdentities

/-- Every canonical hardcore configuration weight at real `α ∈ (0, 1/2)` has nonnegative real
part on any simple graph `G`. -/
theorem hc_normConfigWeight_re_nonneg {V : Type*} [Fintype V] (d : ℕ) (G : SimpleGraph V)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (σ : V → Bool) :
    0 ≤ (normConfigWeight (hardcoreKernel d) G (α : ℂ) σ).re := by
  classical
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  let πR : Bool → ℝ := fun b => if b then α else 1 - α
  have hπ_nn : ∀ b : Bool, 0 ≤ πR b := fun b => by cases b <;> dsimp [πR] <;> linarith
  have hπ_eq : ∀ b : Bool, (hardcoreKernel d).π (α : ℂ) b = (πR b : ℂ) := fun b => by
    cases b <;> simp [πR]
  let MR : Bool → Bool → ℝ := fun a b =>
    match a, b with
    | false, false => (1 - 2 * α) / (1 - α) ^ 2
    | true, true => 0
    | _, _ => 1 / (1 - α)
  have hM_nn : ∀ a b : Bool, 0 ≤ MR a b := fun a b => by
    cases a <;> cases b <;> dsimp [MR] <;> positivity
  have hM_symm : ∀ a b : Bool, MR a b = MR b a := fun a b => by cases a <;> cases b <;> rfl
  have hM_eq : ∀ a b : Bool, (hardcoreKernel d).M (α : ℂ) a b = (MR a b : ℂ) := fun a b => by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have h1αC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast h1α.ne'
    cases a <;> cases b
    · rw [BetheKernel.M, hardcoreKernel_π_false]; simp only [hardcoreKernel, MR]
      push_cast; field_simp [h1αC]
    · rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
      simp only [hardcoreKernel, MR]; push_cast; field_simp [hαC, h1αC]
    · rw [BetheKernel.M, hardcoreKernel_π_true, hardcoreKernel_π_false]
      simp only [hardcoreKernel, MR]; push_cast; field_simp [hαC, h1αC]
    · simp [BetheKernel.M, hardcoreKernel, MR]
  have hprod_eq : normConfigWeight (hardcoreKernel d) G (α : ℂ) σ =
      (((∏ v : V, πR (σ v)) *
        ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => MR (σ u) (σ v),
          fun _ _ => hM_symm _ _⟩ e : ℝ) : ℂ) := by
    simp only [normConfigWeight, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => hπ_eq (σ v)
    · refine Finset.prod_congr rfl fun e _ => ?_
      refine Sym2.ind (fun u v => ?_) e
      exact hM_eq (σ u) (σ v)
  rw [hprod_eq, Complex.ofReal_re]
  refine mul_nonneg (Finset.prod_nonneg fun v _ => hπ_nn (σ v)) (Finset.prod_nonneg fun e _ => ?_)
  refine Sym2.ind (fun u v => hM_nn (σ u) (σ v)) e

private lemma cavRoot_ne' {n : ℕ} (hn : 2 ≤ n) : cavRoot1 hn ≠ cavRoot2 hn := fun h => by
  have := congrArg Fin.val h; simp [cavRoot1, cavRoot2] at this; omega

private lemma eq_cavRoot2' {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (hx : ¬ x.1 < n - 2)
    (hx1 : x ≠ cavRoot1 hn) : x = cavRoot2 hn := by
  apply Fin.ext; simp only [cavRoot2]
  have hlt : x.1 < n := x.2
  have hne : x.1 ≠ n - 2 := fun h => hx1 (Fin.ext h)
  omega

/-- Helper embedding `Fin (n - 2) ↪ Fin n` sending `u ↦ τ (cavEmb n u)`. -/
@[expose] def cavVertexEmb {n : ℕ} (τ : Equiv.Perm (Fin n)) : Fin (n - 2) ↪ Fin n :=
  (cavEmb n).trans τ.toEmbedding

/-- Exact cavity weight bijection: for any valid `(G, τ, B, C)` and any predicate `P` on
configurations on `Fin (n - 2)`, summing `hcWeight G lam σ` over `{σ_a = 0, σ_{a'} = 1, P(σ|_H₀)}`
equals `lam` times the sum of `hcWeight G' lam ρ` over `{ρ_C = 0, P(ρ)}`. -/
theorem hc_cavity_weight_bijection {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G)
    {B C : Fin d → Fin (n - 2)} (hBC : (B, C) ∈ validBC hn G τ)
    {lam : ℝ} (P : (Fin (n - 2) → Bool) → Prop) :
    open scoped Classical in
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ (τ (cavRoot1 hn)) = false ∧ σ (τ (cavRoot2 hn)) = true ∧
        P (fun u => σ (τ (cavEmb n u)))), hcWeight G lam σ =
      lam * ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        (∀ i : Fin d, ρ (C i) = false) ∧ P ρ), hcWeight (cavityGraph G τ B C) lam ρ := by
  classical
  have hdist : DistGeFour G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) := (Finset.mem_filter.mp hτ).2
  have hBC' := (Finset.mem_filter.mp hBC).2
  have hCiff : ∀ x : Fin (n - 2),
      G.Adj (τ (cavRoot2 hn)) (τ (cavEmb n x)) ↔ ∃ i : Fin d, C i = x := hBC'.2.2.2
  let ext : (Fin (n - 2) → Bool) → (Fin n → Bool) := fun ρ v =>
    if hv : (τ.symm v).1 < n - 2 then ρ ⟨(τ.symm v).1, hv⟩
    else if τ.symm v = cavRoot1 hn then false else true
  have hext_r1 : ∀ ρ, ext ρ (τ (cavRoot1 hn)) = false := fun ρ => by
    have hlt : ¬ (cavRoot1 hn).1 < n - 2 := by simp [cavRoot1]
    simp only [ext, Equiv.symm_apply_apply, hlt, ↓reduceDIte, ↓reduceIte]
  have hext_r2 : ∀ ρ, ext ρ (τ (cavRoot2 hn)) = true := fun ρ => by
    have hlt : ¬ (cavRoot2 hn).1 < n - 2 := by simp [cavRoot2]; omega
    have hne : cavRoot2 hn ≠ cavRoot1 hn := (cavRoot_ne' hn).symm
    simp only [ext, Equiv.symm_apply_apply, hlt, hne, ↓reduceDIte, ↓reduceIte]
  have hext_emb : ∀ ρ (u : Fin (n - 2)), ext ρ (τ (cavEmb n u)) = ρ u := fun ρ u => by
    have hlt : (cavEmb n u).1 < n - 2 := u.2
    simp only [ext, Equiv.symm_apply_apply, hlt, ↓reduceDIte]
    exact congrArg ρ (Fin.ext rfl)
  let S_G := Finset.univ.filter (fun σ : Fin n → Bool =>
    σ (τ (cavRoot1 hn)) = false ∧ σ (τ (cavRoot2 hn)) = true ∧ P (fun u => σ (τ (cavEmb n u))))
  let S_G' := Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
    (∀ i : Fin d, ρ (C i) = false) ∧ P ρ)
  have hG_zero : ∀ σ ∈ S_G, (∃ i : Fin d, σ (τ (cavEmb n (C i))) = true) →
      hcWeight G lam σ = 0 := fun σ hσ ⟨i, hi⟩ => by
    have hσ' := (Finset.mem_filter.mp hσ).2
    have hadj : G.Adj (τ (cavRoot2 hn)) (τ (cavEmb n (C i))) := (hCiff (C i)).mpr ⟨i, rfl⟩
    simp only [hcWeight]; split_ifs with hind
    · exact False.elim (hind _ _ hadj ⟨hσ'.2.1, hi⟩)
    · rfl
  let S_G0 := S_G.filter (fun σ : Fin n → Bool => ∀ i : Fin d, σ (τ (cavEmb n (C i))) = false)
  have hSG_eq : ∑ σ ∈ S_G, hcWeight G lam σ = ∑ σ ∈ S_G0, hcWeight G lam σ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun σ hσ hnot => ?_).symm
    apply hG_zero σ hσ
    by_contra hall; push Not at hall
    exact hnot (Finset.mem_filter.mpr ⟨hσ, fun i => Bool.eq_false_iff.mpr (hall i)⟩)
  rw [hSG_eq, Finset.mul_sum]
  refine (Finset.sum_nbij ext ?_ ?_ ?_ ?_).symm
  · intro ρ hρ
    rcases (Finset.mem_filter.mp hρ).2 with ⟨hC0, hP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hext_r1 ρ, hext_r2 ρ, by simpa [hext_emb] using hP⟩, fun i => by rw [hext_emb, hC0 i]⟩
  · intro ρ₁ _ ρ₂ _ heq
    funext u; rw [← hext_emb ρ₁ u, ← hext_emb ρ₂ u, heq]
  · intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hS, hC0⟩
    rcases (Finset.mem_filter.mp hS).2 with ⟨hr1, hr2, hP⟩
    refine ⟨fun u => σ (τ (cavEmb n u)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0, hP⟩, funext fun v => ?_⟩
    dsimp only [ext]
    by_cases hv : (τ.symm v).1 < n - 2
    · simp only [hv, ↓reduceDIte]
      have : cavEmb n ⟨(τ.symm v).1, hv⟩ = τ.symm v := Fin.ext rfl
      rw [this, τ.apply_symm_apply]
    · simp only [hv, ↓reduceDIte]
      by_cases h1 : τ.symm v = cavRoot1 hn
      · simp only [h1, ↓reduceIte]; rw [← hr1, ← h1, τ.apply_symm_apply]
      · have h2 : τ.symm v = cavRoot2 hn := eq_cavRoot2' hn hv h1
        simp only [h1, ↓reduceIte]; rw [← hr2, ← h2, τ.apply_symm_apply]
  · intro ρ hρ
    have hC0 : ∀ i : Fin d, ρ (C i) = false := (Finset.mem_filter.mp hρ).2.1
    have hind_iff : (∀ u v : Fin n, G.Adj u v → ¬ (ext ρ u = true ∧ ext ρ v = true)) ↔
        (∀ x y : Fin (n - 2), (cavityGraph G τ B C).Adj x y → ¬ (ρ x = true ∧ ρ y = true)) := by
      constructor
      · intro h x y hxy ⟨hx, hy⟩
        rcases hxy.2 with hadj | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact h _ _ hadj ⟨by rwa [hext_emb], by rwa [hext_emb]⟩
        · rw [hC0 i] at hy; exact Bool.false_ne_true hy
        · rw [hC0 i] at hx; exact Bool.false_ne_true hx
      · intro h u v huv ⟨hu, hv⟩
        set x := τ.symm u; set y := τ.symm v
        have hu' : u = τ x := (τ.apply_symm_apply u).symm
        have hv' : v = τ y := (τ.apply_symm_apply v).symm
        rw [hu'] at huv hu; rw [hv'] at huv hv
        have hx1 : x ≠ cavRoot1 hn := fun hx1 => by
          rw [hx1, hext_r1] at hu; exact Bool.false_ne_true hu
        have hy1 : y ≠ cavRoot1 hn := fun hy1 => by
          rw [hy1, hext_r1] at hv; exact Bool.false_ne_true hv
        by_cases hx : x.1 < n - 2 <;> by_cases hy : y.1 < n - 2
        · have hx_eq : cavEmb n ⟨x.1, hx⟩ = x := Fin.ext rfl
          have hy_eq : cavEmb n ⟨y.1, hy⟩ = y := Fin.ext rfl
          rw [← hx_eq] at huv hu; rw [← hy_eq] at huv hv
          rw [hext_emb] at hu hv
          have hne : (⟨x.1, hx⟩ : Fin (n - 2)) ≠ ⟨y.1, hy⟩ := fun he =>
            G.loopless.irrefl _ (by rw [congrArg (cavEmb n) he] at huv; exact huv)
          exact h ⟨x.1, hx⟩ ⟨y.1, hy⟩ ⟨hne, .inl huv⟩ ⟨hu, hv⟩
        · have hy2 : y = cavRoot2 hn := eq_cavRoot2' hn hy hy1
          have hx_eq : cavEmb n ⟨x.1, hx⟩ = x := Fin.ext rfl
          rw [← hx_eq, hy2, G.adj_comm] at huv
          rcases (hCiff ⟨x.1, hx⟩).mp huv with ⟨i, hi⟩
          rw [← hx_eq, hext_emb, ← hi, hC0 i] at hu
          exact Bool.false_ne_true hu
        · have hx2 : x = cavRoot2 hn := eq_cavRoot2' hn hx hx1
          have hy_eq : cavEmb n ⟨y.1, hy⟩ = y := Fin.ext rfl
          rw [hx2, ← hy_eq] at huv
          rcases (hCiff ⟨y.1, hy⟩).mp huv with ⟨i, hi⟩
          rw [← hy_eq, hext_emb, ← hi, hC0 i] at hv
          exact Bool.false_ne_true hv
        · have hx2 : x = cavRoot2 hn := eq_cavRoot2' hn hx hx1
          have hy2 : y = cavRoot2 hn := eq_cavRoot2' hn hy hy1
          rw [hx2, hy2] at huv; exact G.loopless.irrefl _ huv
    have hcard : #(Finset.univ.filter fun v : Fin n => ext ρ v = true) =
        #(Finset.univ.filter fun u : Fin (n - 2) => ρ u = true) + 1 := by
      let S1 := Finset.univ.filter fun u : Fin (n - 2) => ρ u = true
      have hEq : (Finset.univ.filter fun v : Fin n => ext ρ v = true) =
          insert (τ (cavRoot2 hn)) (S1.image (cavVertexEmb τ)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, S1, cavVertexEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        constructor
        · intro hv
          by_cases hlt : (τ.symm v).1 < n - 2
          · right; refine ⟨⟨(τ.symm v).1, hlt⟩, ?_, ?_⟩
            · have heq_v : τ (cavEmb n ⟨(τ.symm v).1, hlt⟩) = v := by
                have : cavEmb n ⟨(τ.symm v).1, hlt⟩ = τ.symm v := Fin.ext rfl
                rw [this, τ.apply_symm_apply]
              rwa [← heq_v, hext_emb] at hv
            · have : cavEmb n ⟨(τ.symm v).1, hlt⟩ = τ.symm v := Fin.ext rfl
              rw [this, τ.apply_symm_apply]
          · left
            have hne1 : τ.symm v ≠ cavRoot1 hn := fun h1 => by
              have : v = τ (cavRoot1 hn) := by rw [← h1, τ.apply_symm_apply]
              rw [this, hext_r1] at hv; exact Bool.false_ne_true hv
            have h2 : τ.symm v = cavRoot2 hn := eq_cavRoot2' hn hlt hne1
            rw [← h2, τ.apply_symm_apply]
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · exact hext_r2 ρ
          · rwa [hext_emb]
      have hnotmem : τ (cavRoot2 hn) ∉ S1.image (cavVertexEmb τ) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
        have h1 : cavEmb n u = cavRoot2 hn := τ.injective hu
        have hu2 : u.1 < n - 2 := u.2
        have hval : u.1 = (cavRoot2 hn).1 := congrArg Fin.val h1
        simp only [cavRoot2] at hval; omega
      rw [hEq, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ (cavVertexEmb τ).injective]
    simp only [hcWeight]
    by_cases h1 : ∀ x y : Fin (n - 2),
        (cavityGraph G τ B C).Adj x y → ¬ (ρ x = true ∧ ρ y = true)
    · have h2 : ∀ u v : Fin n, G.Adj u v → ¬ (ext ρ u = true ∧ ext ρ v = true) := hind_iff.mpr h1
      simp only [eq_true h1, eq_true h2, ↓reduceIte, hcard, pow_succ, mul_comm]
    · have h2 : ¬ ∀ u v : Fin n, G.Adj u v → ¬ (ext ρ u = true ∧ ext ρ v = true) :=
        fun h' => h1 (hind_iff.mp h')
      simp only [eq_false h1, eq_false h2, ↓reduceIte, mul_zero]

/-- **Eq. (15) (`eq:diff-energy-2`)**: exact partition-function ratio identity
`Z_G / Z_{G'} = λ μ_{G'}(σ_C = 0) / μ_G(σ_a = 0, σ_{a'} = 1)` in log form. -/
theorem log_hcZ_cavity_sub {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms hn G)
    {B C : Fin d → Fin (n - 2)} (hBC : (B, C) ∈ validBC hn G τ) {lam : ℝ} (hlam : 0 < lam) :
    open scoped Classical in
    Real.log (hcZ G lam) - Real.log (hcZ (cavityGraph G τ B C) lam) =
      Real.log lam +
        Real.log (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
            ∀ i : Fin d, ρ (C i) = false), hcPMF (cavityGraph G τ B C) lam ρ) -
        Real.log (marginal2 (hcPMF G lam) (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) false true) := by
  classical
  set G' := cavityGraph G τ B C
  set a := τ (cavRoot1 hn); set a' := τ (cavRoot2 hn)
  set pC0 : ℝ := ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
      ∀ i : Fin d, ρ (C i) = false), hcPMF G' lam ρ
  set p01 : ℝ := marginal2 (hcPMF G lam) a a' false true
  have hZG : 0 < hcZ G lam := hcZ_pos G hlam.le
  have hZG' : 0 < hcZ G' lam := hcZ_pos G' hlam.le
  have hC0_pos : 0 < pC0 := by
    have hge := hcPMF_vacant_set_ge G' hlam.le (Finset.univ.image C)
    have h1lam : 0 < 1 + lam := by linarith
    have hge' : 1 / (1 + lam) ^ #(Finset.univ.image C) ≤ pC0 :=
      hge.trans_eq (Finset.sum_congr (by ext ρ; simp) fun _ _ => rfl)
    exact lt_of_lt_of_le (by positivity) hge'
  have hp01_pos : 0 < p01 := by
    have hdist : DistGeFour G a a' := (Finset.mem_filter.mp hτ).2
    have hdeg := (mem_regGraphs_iff_card.mp hG) a'
    have hge := hcPMF_vacant_occ_ge G hlam hdist.1 (le_of_eq hdeg)
    exact lt_of_lt_of_le (by positivity) hge
  have hbij := hc_cavity_weight_bijection hn hτ hBC (lam := lam) (fun _ => True)
  have hmul_eq : hcZ G lam * p01 = lam * hcZ G' lam * pC0 := by
    have hL : hcZ G lam * p01 = ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
        σ a = false ∧ σ a' = true ∧ True), hcWeight G lam σ := by
      simp only [p01, marginal2, hcPMF, ← Finset.sum_div, mul_div_cancel₀ _ hZG.ne', and_true]
    have hR : hcZ G' lam * pC0 = ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin (n - 2) → Bool =>
        (∀ i : Fin d, ρ (C i) = false) ∧ True), hcWeight G' lam ρ := by
      simp only [pC0, hcPMF, ← Finset.sum_div, mul_div_cancel₀ _ hZG'.ne', and_true]
    rw [hL, mul_assoc, hR]; convert hbij
  have hlog := congrArg Real.log hmul_eq
  rw [Real.log_mul hZG.ne' hp01_pos.ne', Real.log_mul (mul_pos hlam hZG').ne' hC0_pos.ne',
    Real.log_mul hlam.ne' hZG'.ne'] at hlog
  linarith

end CavityIdentities

/-! ### 2. Fact A.2: Cavity Switch Stability (`fact:cavity-switch-stability`) -/

section CavitySwitchStability

/-- **Density bound for Fact A.2**: on any valid cavity tuple `(G, τ, B, C)`, the hardcore PMF on
`G'` has density at most `(1 + λ)^{d + 2}` with respect to the restriction of `μ_G` to `H₀`. -/
theorem hcPMF_cavity_density_le {d n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {τ : Equiv.Perm (Fin n)} (_hτ : τ ∈ validPerms hn G)
    {B C : Fin d → Fin (n - 2)} (_hBC : (B, C) ∈ validBC hn G τ)
    {lam : ℝ} (hlam : 0 ≤ lam) (ρ : Fin (n - 2) → Bool) :
    hcPMF (cavityGraph G τ B C) lam ρ ≤
      (1 + lam) ^ (d + 2) * restrictSpinPMF (cavVertexEmb τ) (hcPMF G lam) ρ := by
  classical
  set G' := cavityGraph G τ B C
  let H₀ : SimpleGraph (Fin (n - 2)) := G.comap (cavVertexEmb τ)
  have h1lam : 0 < 1 + lam := by linarith
  have hZG : 0 < hcZ G lam := hcZ_pos G hlam
  have hZG' : 0 < hcZ G' lam := hcZ_pos G' hlam
  have hZH0 : 0 < hcZ H₀ lam := hcZ_pos H₀ hlam
  -- Step 1: `hcWeight G' lam ρ ≤ hcWeight H₀ lam ρ`.
  have hw_G'_le : hcWeight G' lam ρ ≤ hcWeight H₀ lam ρ := by
    simp only [hcWeight]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; intro x y hxy
      exact h1 x y ⟨H₀.ne_of_adj hxy, .inl hxy⟩
    · exact pow_nonneg hlam _
    · exact le_rfl
  -- Step 2: `hcZ H₀ lam ≤ (1 + lam)^d * hcZ G' lam` via `σ_B = 0`.
  have hZH0_le : hcZ H₀ lam ≤ (1 + lam) ^ d * hcZ G' lam := by
    have hvac := hcPMF_vacant_set_ge H₀ hlam (Finset.univ.image B)
    have hcardB : (Finset.univ.image B).card ≤ d :=
      (Finset.card_image_le).trans_eq (by simp)
    have hvac' : 1 / (1 + lam) ^ d ≤
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin (n - 2) → Bool => ∀ i : Fin d, σ (B i) = false),
          hcPMF H₀ lam σ := by
      refine (div_le_div_of_nonneg_left zero_le_one (pow_pos h1lam _)
        (pow_le_pow_right₀ (by linarith) hcardB)).trans (hvac.trans_eq ?_)
      exact Finset.sum_congr (by ext σ; simp) fun _ _ => rfl
    have hsum_le : ∑ σ ∈ Finset.univ.filter (fun σ : Fin (n - 2) → Bool =>
        ∀ i : Fin d, σ (B i) = false), hcWeight H₀ lam σ ≤ hcZ G' lam := by
      refine (Finset.sum_le_sum fun σ hσ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          hcWeight_nonneg G' hlam _)
      have hB0 : ∀ i : Fin d, σ (B i) = false := (Finset.mem_filter.mp hσ).2
      simp only [hcWeight]; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; intro x y hxy ⟨hx, hy⟩
        rcases hxy.2 with hadj | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact h1 x y hadj ⟨hx, hy⟩
        · rw [hB0 i] at hx; exact Bool.false_ne_true hx
        · rw [hB0 i] at hy; exact Bool.false_ne_true hy
      · exact pow_nonneg hlam _
      · exact le_rfl
    simp only [hcPMF, ← Finset.sum_div] at hvac'
    rw [div_le_div_iff₀ (pow_pos h1lam d) hZH0, one_mul] at hvac'
    calc hcZ H₀ lam ≤ (∑ σ ∈ Finset.univ.filter (fun σ : Fin (n - 2) → Bool =>
          ∀ i : Fin d, σ (B i) = false), hcWeight H₀ lam σ) * (1 + lam) ^ d := hvac'
      _ ≤ hcZ G' lam * (1 + lam) ^ d := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (1 + lam) ^ d * hcZ G' lam := mul_comm _ _
  -- Step 3: `hcWeight H₀ lam ρ ≤ hcZ G lam * restrictSpinPMF (cavVertexEmb τ) (hcPMF G lam) ρ`
  -- and `hcZ G lam ≤ (1 + lam)^2 * hcZ H₀ lam`.
  let ext00 : (Fin (n - 2) → Bool) → (Fin n → Bool) := fun σ v =>
    if hv : (τ.symm v).1 < n - 2 then σ ⟨(τ.symm v).1, hv⟩ else false
  have hext00_emb : ∀ σ (u : Fin (n - 2)), ext00 σ (cavVertexEmb τ u) = σ u := fun σ u => by
    have hlt : (cavEmb n u).1 < n - 2 := u.2
    simp only [ext00, cavVertexEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply, hlt, ↓reduceDIte]
    exact congrArg σ (Fin.ext rfl)
  have hw00_eq : ∀ σ : Fin (n - 2) → Bool, hcWeight G lam (ext00 σ) = hcWeight H₀ lam σ := by
    intro σ
    have hind : (∀ u v : Fin n, G.Adj u v → ¬ (ext00 σ u = true ∧ ext00 σ v = true)) ↔
        (∀ x y : Fin (n - 2), H₀.Adj x y → ¬ (σ x = true ∧ σ y = true)) := by
      constructor
      · intro h x y hxy ⟨hx, hy⟩
        exact h _ _ hxy ⟨by rwa [hext00_emb], by rwa [hext00_emb]⟩
      · intro h u v huv ⟨hu, hv⟩
        have hx : (τ.symm u).1 < n - 2 := by
          by_contra hge; simp [ext00, hge] at hu
        have hy : (τ.symm v).1 < n - 2 := by
          by_contra hge; simp [ext00, hge] at hv
        have hu' : cavVertexEmb τ ⟨(τ.symm u).1, hx⟩ = u := by
          change τ (cavEmb n ⟨(τ.symm u).1, hx⟩) = u
          rw [show cavEmb n ⟨(τ.symm u).1, hx⟩ = τ.symm u from Fin.ext rfl, τ.apply_symm_apply]
        have hv' : cavVertexEmb τ ⟨(τ.symm v).1, hy⟩ = v := by
          change τ (cavEmb n ⟨(τ.symm v).1, hy⟩) = v
          rw [show cavEmb n ⟨(τ.symm v).1, hy⟩ = τ.symm v from Fin.ext rfl, τ.apply_symm_apply]
        rw [← hu'] at huv hu; rw [← hv'] at huv hv; rw [hext00_emb] at hu hv
        exact h ⟨(τ.symm u).1, hx⟩ ⟨(τ.symm v).1, hy⟩ huv ⟨hu, hv⟩
    have hcard : #(Finset.univ.filter fun v : Fin n => ext00 σ v = true) =
        #(Finset.univ.filter fun u : Fin (n - 2) => σ u = true) :=
      (Finset.card_nbij (cavVertexEmb τ)
        (fun u hu => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hext00_emb]; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2⟩))
        (fun _ _ _ _ h => (cavVertexEmb τ).injective h)
        (fun v hv => by
          have hv' : ext00 σ v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          have hlt : (τ.symm v).1 < n - 2 := by by_contra hge; simp [ext00, hge] at hv'
          have hv_eq : cavVertexEmb τ ⟨(τ.symm v).1, hlt⟩ = v := by
            change τ (cavEmb n ⟨(τ.symm v).1, hlt⟩) = v
            rw [show cavEmb n ⟨(τ.symm v).1, hlt⟩ = τ.symm v from Fin.ext rfl, τ.apply_symm_apply]
          exact ⟨⟨(τ.symm v).1, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rwa [← hv_eq, hext00_emb] at hv'⟩), hv_eq⟩)).symm
    simp only [hcWeight]
    by_cases h : ∀ x y : Fin (n - 2), H₀.Adj x y → ¬ (σ x = true ∧ σ y = true)
    · have h' : ∀ u v : Fin n, G.Adj u v → ¬ (ext00 σ u = true ∧ ext00 σ v = true) := hind.mpr h
      simp only [eq_true h, eq_true h', ↓reduceIte, hcard]
    · have h' : ¬ ∀ u v : Fin n, G.Adj u v → ¬ (ext00 σ u = true ∧ ext00 σ v = true) :=
        fun h1 => h (hind.mp h1)
      simp only [eq_false h, eq_false h', ↓reduceIte]
  have hfib_lb : hcWeight H₀ lam ρ ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => σ ∘ cavVertexEmb τ = ρ),
        hcWeight G lam σ := by
    rw [← hw00_eq ρ]
    exact Finset.single_le_sum (fun σ _ => hcWeight_nonneg G hlam σ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun u => hext00_emb ρ u⟩)
  have hZG_le : hcZ G lam ≤ (1 + lam) ^ 2 * hcZ H₀ lam := by
    rw [hcZ, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Fin n → Bool => σ ∘ cavVertexEmb τ) (fun _ _ => Finset.mem_univ _),
      hcZ, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    let ext2 : Bool × Bool → Fin n → Bool := fun p v =>
      if hv : (τ.symm v).1 < n - 2 then σ ⟨(τ.symm v).1, hv⟩
      else if τ.symm v = cavRoot1 hn then p.1 else p.2
    have hsub : Finset.univ.filter (fun s : Fin n → Bool => s ∘ cavVertexEmb τ = σ) ⊆
        Finset.univ.image ext2 := fun s hs => by
      have hs' : s ∘ cavVertexEmb τ = σ := (Finset.mem_filter.mp hs).2
      refine Finset.mem_image.mpr ⟨(s (τ (cavRoot1 hn)), s (τ (cavRoot2 hn))),
        Finset.mem_univ _, funext fun v => ?_⟩
      dsimp only [ext2]
      by_cases hv : (τ.symm v).1 < n - 2
      · simp only [hv, ↓reduceDIte]
        have hv_eq : cavVertexEmb τ ⟨(τ.symm v).1, hv⟩ = v := by
          change τ (cavEmb n ⟨(τ.symm v).1, hv⟩) = v
          rw [show cavEmb n ⟨(τ.symm v).1, hv⟩ = τ.symm v from Fin.ext rfl, τ.apply_symm_apply]
        rw [← congrFun hs' ⟨(τ.symm v).1, hv⟩, Function.comp_apply, hv_eq]
      · simp only [hv, ↓reduceDIte]
        by_cases h1 : τ.symm v = cavRoot1 hn
        · simp only [h1, ↓reduceIte]; rw [← h1, τ.apply_symm_apply]
        · have h2 : τ.symm v = cavRoot2 hn := eq_cavRoot2' hn hv h1
          simp only [h1, ↓reduceIte]; rw [← h2, τ.apply_symm_apply]
    have hterm_le : ∀ p : Bool × Bool, hcWeight G lam (ext2 p) ≤
        (if p.1 then lam else 1) * (if p.2 then lam else 1) * hcWeight H₀ lam σ := fun p => by
      have hcard_le : #(Finset.univ.filter fun v : Fin n => ext2 p v = true) =
          #(Finset.univ.filter fun u : Fin (n - 2) => σ u = true) +
            (if p.1 then 1 else 0) + (if p.2 then 1 else 0) := by
        let S0 := (Finset.univ.filter fun u : Fin (n - 2) => σ u = true).image (cavVertexEmb τ)
        let S1 : Finset (Fin n) := if p.1 then {τ (cavRoot1 hn)} else ∅
        let S2 : Finset (Fin n) := if p.2 then {τ (cavRoot2 hn)} else ∅
        have hEq : (Finset.univ.filter fun v : Fin n => ext2 p v = true) = S0 ∪ S1 ∪ S2 := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, S0, S1, S2]
          by_cases hv : (τ.symm v).1 < n - 2
          · have hv_eq : cavVertexEmb τ ⟨(τ.symm v).1, hv⟩ = v := by
              change τ (cavEmb n ⟨(τ.symm v).1, hv⟩) = v
              rw [show cavEmb n ⟨(τ.symm v).1, hv⟩ = τ.symm v from Fin.ext rfl, τ.apply_symm_apply]
            have hne1 : v ≠ τ (cavRoot1 hn) := fun h => by
              have := congrArg (fun w => (τ.symm w).1) h
              simp [cavRoot1] at this; omega
            have hne2 : v ≠ τ (cavRoot2 hn) := fun h => by
              have := congrArg (fun w => (τ.symm w).1) h
              simp [cavRoot2] at this; omega
            simp only [ext2, hv, ↓reduceDIte]
            constructor
            · intro hσ; left; left; exact ⟨⟨(τ.symm v).1, hv⟩, hσ, hv_eq⟩
            · rintro ((⟨u, hu, rfl⟩ | h1) | h2)
              · have hu_eq : (⟨(τ.symm (cavVertexEmb τ u)).1, hv⟩ : Fin (n - 2)) = u :=
                  Fin.ext (by
                    simp only [cavVertexEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
                      Equiv.symm_apply_apply]; rfl)
                rwa [hu_eq]
              · split_ifs at h1 <;> simp_all
              · split_ifs at h2 <;> simp_all
          · have hnot0 : ∀ u : Fin (n - 2), σ u = true → cavVertexEmb τ u ≠ v := by
              intro u _ heq
              have hsymm : τ.symm v = cavEmb n u := by
                rw [← heq]; exact τ.symm_apply_apply (cavEmb n u)
              have hlt : (τ.symm v).1 < n - 2 := by rw [hsymm]; exact u.2
              exact hv hlt
            by_cases h1 : τ.symm v = cavRoot1 hn
            · have hv1 : v = τ (cavRoot1 hn) := by rw [← h1, τ.apply_symm_apply]
              have hne2 : v ≠ τ (cavRoot2 hn) := by
                rw [hv1]; exact fun h => cavRoot_ne' hn (τ.injective h)
              have hext_v : ext2 p v = p.1 := by
                simp only [ext2, hv, ↓reduceDIte]; simp only [h1, ↓reduceIte]
              rw [hext_v]
              cases hp1 : p.1 <;> cases hp2 : p.2 <;> simp_all
            · have h2 : τ.symm v = cavRoot2 hn := eq_cavRoot2' hn hv h1
              have hv2 : v = τ (cavRoot2 hn) := by rw [← h2, τ.apply_symm_apply]
              have hne1 : v ≠ τ (cavRoot1 hn) := by
                rw [hv2]; exact fun h => cavRoot_ne' hn (τ.injective h).symm
              have hext_v : ext2 p v = p.2 := by
                simp only [ext2, hv, ↓reduceDIte]; simp only [h1, ↓reduceIte]
              rw [hext_v]
              cases hp1 : p.1 <;> cases hp2 : p.2 <;> simp_all
        have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun v hv0 hv1 => by
          rcases Finset.mem_image.mp hv0 with ⟨u, _, rfl⟩
          dsimp only [S1] at hv1; split_ifs at hv1
          · rw [Finset.mem_singleton] at hv1
            have hu2 : u.1 < n - 2 := u.2
            have h1 : cavEmb n u = cavRoot1 hn := τ.injective hv1
            have hval : u.1 = (cavRoot1 hn).1 := congrArg Fin.val h1
            simp only [cavRoot1] at hval; omega
          · exact False.elim (Finset.notMem_empty _ hv1)
        have hdisj012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun v hv01 hv2 => by
          dsimp only [S2] at hv2; split_ifs at hv2
          · rw [Finset.mem_singleton] at hv2; subst hv2
            rcases Finset.mem_union.mp hv01 with hv0 | hv1
            · rcases Finset.mem_image.mp hv0 with ⟨u, _, hu⟩
              have hu2 : u.1 < n - 2 := u.2
              have h1 : cavEmb n u = cavRoot2 hn := τ.injective hu
              have hval : u.1 = (cavRoot2 hn).1 := congrArg Fin.val h1
              simp only [cavRoot2] at hval; omega
            · dsimp only [S1] at hv1; split_ifs at hv1
              · rw [Finset.mem_singleton] at hv1; exact cavRoot_ne' hn (τ.injective hv1).symm
              · exact False.elim (Finset.notMem_empty _ hv1)
          · exact False.elim (Finset.notMem_empty _ hv2)
        rw [hEq, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
          Finset.card_image_of_injective _ (cavVertexEmb τ).injective]
        dsimp only [S1, S2]; cases p.1 <;> cases p.2 <;> simp
      by_cases h1 : ∀ u v : Fin n, G.Adj u v → ¬ (ext2 p u = true ∧ ext2 p v = true)
      · have h2 : ∀ x y : Fin (n - 2), H₀.Adj x y → ¬ (σ x = true ∧ σ y = true) := by
          intro x y hxy ⟨hx, hy⟩
          have hlt_x : (cavEmb n x).1 < n - 2 := x.2
          have hlt_y : (cavEmb n y).1 < n - 2 := y.2
          have hx' : ext2 p (cavVertexEmb τ x) = σ x := by
            simp only [ext2, cavVertexEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
              Equiv.symm_apply_apply, hlt_x, ↓reduceDIte]; exact congrArg σ (Fin.ext rfl)
          have hy' : ext2 p (cavVertexEmb τ y) = σ y := by
            simp only [ext2, cavVertexEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
              Equiv.symm_apply_apply, hlt_y, ↓reduceDIte]; exact congrArg σ (Fin.ext rfl)
          exact h1 _ _ hxy ⟨hx'.trans hx, hy'.trans hy⟩
        simp only [hcWeight, eq_true h1, eq_true h2, ↓reduceIte, hcard_le, pow_add]
        cases hp1 : p.1 <;> cases hp2 : p.2 <;>
          simp only [↓reduceIte, Bool.false_eq_true, pow_zero, pow_one] <;>
          exact le_of_eq (by ring)
      · simp only [hcWeight, eq_false h1, ↓reduceIte]
        refine mul_nonneg (mul_nonneg ?_ ?_) (hcWeight_nonneg H₀ hlam σ)
        · cases p.1 <;> simp [hlam]
        · cases p.2 <;> simp [hlam]
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool => s ∘ cavVertexEmb τ = σ),
            hcWeight G lam s
        ≤ ∑ s ∈ Finset.univ.image ext2, hcWeight G lam s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hcWeight_nonneg G hlam _
      _ ≤ ∑ p : Bool × Bool, hcWeight G lam (ext2 p) :=
          Finset.sum_image_le_of_nonneg fun _ _ => hcWeight_nonneg G hlam _
      _ ≤ ∑ p : Bool × Bool,
            (if p.1 then lam else 1) * (if p.2 then lam else 1) * hcWeight H₀ lam σ :=
          Finset.sum_le_sum fun p _ => hterm_le p
      _ = (1 + lam) ^ 2 * hcWeight H₀ lam σ := by
          rw [Fintype.sum_prod_type]; simp; ring
  -- Combine Steps 1–3.
  have hnu_eq : restrictSpinPMF (cavVertexEmb τ) (hcPMF G lam) ρ =
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => σ ∘ cavVertexEmb τ = ρ),
        hcWeight G lam σ) / hcZ G lam := by
    simp only [restrictSpinPMF, hcPMF, ← Finset.sum_div]
  rw [hcPMF, hnu_eq, ← mul_div_assoc, div_le_div_iff₀ hZG' hZG]
  calc hcWeight G' lam ρ * hcZ G lam
      ≤ hcWeight H₀ lam ρ * ((1 + lam) ^ 2 * hcZ H₀ lam) :=
        mul_le_mul hw_G'_le hZG_le hZG.le (hcWeight_nonneg H₀ hlam ρ)
    _ ≤ hcWeight H₀ lam ρ * ((1 + lam) ^ 2 * ((1 + lam) ^ d * hcZ G' lam)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZH0_le (by positivity)) (hcWeight_nonneg H₀ hlam ρ)
    _ = (1 + lam) ^ (d + 2) * hcWeight H₀ lam ρ * hcZ G' lam := by rw [pow_add]; ring
    _ ≤ (1 + lam) ^ (d + 2) *
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool => σ ∘ cavVertexEmb τ = ρ),
            hcWeight G lam σ) * hcZ G' lam :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfib_lb (by positivity)) hZG'.le

/-- **Fact A.2(i) (`fact:cavity-switch-stability`, occupation probabilities)**: under geometric
replica symmetry, the two-root cavity switch perturbs single-site occupation probabilities by
`o(1)` on average. -/
theorem hc_cavity_switch_occ_stability {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2) (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          (1 / (n : ℝ)) * ∑ u : Fin (n - 2),
            |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ B C) lam u|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have hw_nn : ∀ᶠ n in admissibleFilter d, ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Bool),
      0 ≤ (normConfigWeight (hardcoreKernel d) G (α : ℂ) σ).re :=
    Filter.Eventually.of_forall fun _ G σ => hc_normConfigWeight_re_nonneg d G hα hα2 σ
  have hop := isReplicaSymmetric_implies_covOpNorm (hardcoreKernel d) hd α hw_nn hrs
  set C0 : ℝ := Real.sqrt (2 * ((1 + lam) ^ (d + 2) - 1))
  have hC0_nn : 0 ≤ C0 := Real.sqrt_nonneg _
  have h1lam_ge : (1 : ℝ) ≤ (1 + lam) ^ (d + 2) := one_le_pow₀ (by linarith)
  have hlim_rhs : Tendsto (fun n : ℕ =>
      C0 * Real.sqrt (∫ G, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)
        ∂rrgMeasure d n)) (admissibleFilter d) (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ =>
        Real.sqrt (∫ G, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)
          ∂rrgMeasure d n)) (admissibleFilter d) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hop
    simpa [Real.sqrt_zero] using hsq.const_mul C0
  refine squeeze_zero' ?_ ?_ hlim_rhs
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact cavityCoupledExpect_nonneg hn fun _ _ _ _ _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp [hn]
  · obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
    have hbig : ∀ᶠ n : ℕ in admissibleFilter d, 4 ≤ n :=
      (inf_le_left : admissibleFilter d ≤ Filter.atTop)
        (Filter.eventually_atTop.mpr ⟨4, fun _ h => h⟩)
    filter_upwards [hmrn_ev, hbig] with n hmrn hn4
    have hn : 2 ≤ n := by omega
    simp only [hn, ↓reduceDIte]
    rcases hmrn hn with ⟨hne, _, hvp, _, _⟩
    have hpt : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
        (1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ p.1 p.2) lam u| ≤
        C0 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
      intro G hG τ hτ p hp
      set G' := cavityGraph G τ p.1 p.2
      set ν := restrictSpinPMF (cavVertexEmb τ) (hcPMF G lam)
      have hν_pmf : IsSpinPMF ν := isSpinPMF_restrictSpinPMF _ (isSpinPMF_hcPMF G hlam.le)
      have hG'_pmf : IsSpinPMF (hcPMF G' lam) := isSpinPMF_hcPMF G' hlam.le
      have htv := avgMarginalTV_le_of_density_le (by simp; omega) hν_pmf hG'_pmf h1lam_ge
        (hcPMF_cavity_density_le hn hτ hp hlam.le)
      have hcov_le : covOpNorm ν ≤ covOpNorm (gibbsProb (hardcoreKernel d) G α) := by
        have heq := (hcPMF_eq_gibbsProb (by omega : 1 ≤ d) (mem_regGraphs.mp hG) hα hα2).2
        rw [← heq]; exact covOpNorm_restrict_le (cavVertexEmb τ) (hcPMF G lam)
      have hterm_eq : ∀ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u| =
          tvDist (marginal1 (hcPMF G' lam) u) (marginal1 ν u) := fun u => by
        have hm1 : marginal1 ν u true = hcOccProb G lam (τ (cavEmb n u)) := by
          simp only [ν, marginal1, restrictSpinPMF, hcOccProb]
          have heq_u : τ (cavEmb n u) = cavVertexEmb τ u := rfl
          rw [heq_u, ← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n → Bool =>
              σ ∘ cavVertexEmb τ)
            (s := Finset.univ.filter (fun σ : Fin n → Bool => σ (cavVertexEmb τ u) = true))
            (t := Finset.univ.filter (fun ρ : Fin (n - 2) → Bool => ρ u = true))
            (fun _ hσ => by simpa using hσ)]
          exact Finset.sum_congr rfl fun ρ hρ => Finset.sum_congr (by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
            exact ⟨fun h => ⟨by rw [← Function.comp_apply (f := σ), h, hρ], h⟩, fun h => h.2⟩)
            fun _ _ => rfl
        have hsum_bool : ∀ (μ : (Fin (n - 2) → Bool) → ℝ), IsSpinPMF μ →
            marginal1 μ u false = 1 - marginal1 μ u true := fun μ hμ => by
          have h1 : ∑ a : Bool, marginal1 μ u a = 1 := by
            simp only [marginal1]
            rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin (n - 2) → Bool => σ u)
              (t := Finset.univ) (fun _ _ => Finset.mem_univ _), hμ.2]
          rw [Fintype.sum_bool] at h1; linarith
        simp only [tvDist, Fintype.sum_bool, hsum_bool _ hG'_pmf, hsum_bool _ hν_pmf, hm1,
          hcOccProb]
        have : |1 - marginal1 (hcPMF G' lam) u true - (1 - marginal1 (hcPMF G lam) (τ (cavEmb n u))
            true)| = |marginal1 (hcPMF G lam) (τ (cavEmb n u)) true -
              marginal1 (hcPMF G' lam) u true| := by
          rw [show 1 - marginal1 (hcPMF G' lam) u true -
              (1 - marginal1 (hcPMF G lam) (τ (cavEmb n u)) true) =
              marginal1 (hcPMF G lam) (τ (cavEmb n u)) true -
              marginal1 (hcPMF G' lam) u true by ring]
        rw [this, abs_sub_comm (marginal1 (hcPMF G' lam) u true)]; ring
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 2)
      have hcard_eq : (Fintype.card (Fin (n - 2)) : ℝ) = ((n - 2 : ℕ) : ℝ) := by simp
      have havg_le : (1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u| ≤
          ((n - 2 : ℕ) : ℝ) / (n : ℝ) * avgMarginalTV (hcPMF G' lam) ν := by
        simp_rw [hterm_eq, avgMarginalTV, hcard_eq]
        exact le_of_eq (by field_simp [hn_pos.ne', hn2_pos.ne'])
      refine havg_le.trans ?_
      have htv' : avgMarginalTV (hcPMF G' lam) ν ≤
          (1 / 2 : ℝ) * C0 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) /
            ((n - 2 : ℕ) : ℝ)) := by
        rw [hcard_eq, Fintype.card_bool, Nat.cast_ofNat] at htv
        have hsqrt_eq : Real.sqrt (2 * ((1 + lam) ^ (d + 2) - 1) *
            (covOpNorm ν / ((n - 2 : ℕ) : ℝ))) =
            C0 * Real.sqrt (covOpNorm ν / ((n - 2 : ℕ) : ℝ)) :=
          Real.sqrt_mul (by nlinarith) _
        rw [hsqrt_eq] at htv
        have hmono : Real.sqrt (covOpNorm ν / ((n - 2 : ℕ) : ℝ)) ≤
            Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / ((n - 2 : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcov_le hn2_pos.le)
        calc avgMarginalTV (hcPMF G' lam) ν
            ≤ (1 / 2 : ℝ) * (C0 * Real.sqrt (covOpNorm ν / ((n - 2 : ℕ) : ℝ))) := htv
          _ = (1 / 2 : ℝ) * C0 * Real.sqrt (covOpNorm ν / ((n - 2 : ℕ) : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * C0 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) /
                ((n - 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hmono (by positivity)
      have h2_le : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 2 * (n - 2) by omega)
      have hratio_le : ((n - 2 : ℕ) : ℝ) / (n : ℝ) *
          ((1 / 2 : ℝ) * C0 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) /
            ((n - 2 : ℕ) : ℝ))) ≤
          C0 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
        have hsq_le : Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / ((n - 2 : ℕ) : ℝ)) ≤
            2 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
          have h1 : covOpNorm (gibbsProb (hardcoreKernel d) G α) / ((n - 2 : ℕ) : ℝ) ≤
              4 * (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
            rw [← mul_div_assoc, div_le_div_iff₀ hn2_pos hn_pos]
            have hnn := covOpNorm_nonneg (gibbsProb (hardcoreKernel d) G α)
            nlinarith
          calc Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / ((n - 2 : ℕ) : ℝ))
              ≤ Real.sqrt (4 * (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) :=
                Real.sqrt_le_sqrt h1
            _ = 2 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
        have hfrac_le : ((n - 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn2_le
        calc ((n - 2 : ℕ) : ℝ) / (n : ℝ) * ((1 / 2 : ℝ) * C0 *
              Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / ((n - 2 : ℕ) : ℝ)))
            ≤ 1 * ((1 / 2 : ℝ) * C0 *
                (2 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)))) :=
              mul_le_mul hfrac_le (mul_le_mul_of_nonneg_left hsq_le (by positivity))
                (by positivity) zero_le_one
          _ = C0 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)) := by ring
      exact (mul_le_mul_of_nonneg_left htv' (by positivity)).trans hratio_le
    refine (cavityCoupledExpect_mono hn
      (Φ₂ := fun G _ _ _ =>
        C0 * Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) hpt).trans ?_
    rw [cavityCoupledExpect_graph_only hn hne hvp, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC0_nn
    -- Cauchy–Schwarz on `regGraphs d n`: `𝔼[√X] ≤ √(𝔼[X])`.
    rw [integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne]
    set s := regGraphs d n
    have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
      (fun G => Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ)))
    have hsq_rhs : ((1 / (#s : ℝ)) * ∑ G ∈ s,
        Real.sqrt (covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ))) ^ 2 ≤
        (1 / (#s : ℝ)) * ∑ G ∈ s, covOpNorm (gibbsProb (hardcoreKernel d) G α) / (n : ℝ) := by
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
    exact (Real.le_sqrt_of_sq_le hsq_rhs)

/-- Empirical BP cavity message average `∫ h dη_H = (d m)⁻¹ ∑_{u → v} h(m_{u → v, H})`. -/
@[expose] noncomputable def hcMsgAvg {m : ℕ} (d : ℕ) (H : SimpleGraph (Fin m)) (lam : ℝ)
    (h : ℝ → ℝ) : ℝ :=
  (1 / ((d : ℝ) * (m : ℝ))) * ∑ p ∈ dirEdges H, h (hcMsg H lam p.1 p.2)

/-- `k`-fold product empirical BP message average `∫ F dη_H^{\otimes k}`. -/
@[expose] noncomputable def hcMsgProdAvg (k : ℕ) {m : ℕ} (d : ℕ) (H : SimpleGraph (Fin m))
    (lam : ℝ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  (1 / (((d : ℝ) * (m : ℝ)) ^ k)) *
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => dirEdges H),
      F (fun i => hcMsg H lam (e i).1 (e i).2)

/-- Lipschitz bound on `(p, q) ↦ p / (1 - q)` over `[0, λ / (1 + λ)]`. -/
private lemma abs_div_one_sub_le {lam p₁ q₁ p₂ q₂ : ℝ} (hlam : 0 ≤ lam)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ lam / (1 + lam))
    (hq₁1 : q₁ ≤ lam / (1 + lam)) (hq₂1 : q₂ ≤ lam / (1 + lam)) :
    |p₁ / (1 - q₁) - p₂ / (1 - q₂)| ≤ (1 + lam) ^ 2 * (|p₁ - p₂| + |q₁ - q₂|) := by
  have h1lam : 0 < 1 + lam := by linarith
  have h1q₁ : 1 / (1 + lam) ≤ 1 - q₁ := by
    have : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
    linarith
  have h1q₂ : 1 / (1 + lam) ≤ 1 - q₂ := by
    have : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
    linarith
  have hq1_pos : 0 < 1 - q₁ := lt_of_lt_of_le (by positivity) h1q₁
  have hq2_pos : 0 < 1 - q₂ := lt_of_lt_of_le (by positivity) h1q₂
  have hdiff : p₁ / (1 - q₁) - p₂ / (1 - q₂) =
      (p₁ - p₂) / (1 - q₂) + (p₁ / (1 - q₁)) * ((q₁ - q₂) / (1 - q₂)) := by
    field_simp [hq1_pos.ne', hq2_pos.ne']; ring
  have hinv_le : 1 / (1 - q₂) ≤ 1 + lam := by
    rw [div_le_iff₀ hq2_pos]
    have := mul_le_mul_of_nonneg_left h1q₂ h1lam.le
    rwa [mul_one_div_cancel h1lam.ne'] at this
  have hinv1_le : 1 / (1 - q₁) ≤ 1 + lam := by
    rw [div_le_iff₀ hq1_pos]
    have := mul_le_mul_of_nonneg_left h1q₁ h1lam.le
    rwa [mul_one_div_cancel h1lam.ne'] at this
  have hrat_le : p₁ / (1 - q₁) ≤ 1 + lam := by
    have hp1_le1 : p₁ ≤ 1 := hp₁1.trans ((div_le_one h1lam).mpr (by linarith))
    calc p₁ / (1 - q₁) ≤ 1 / (1 - q₁) := div_le_div_of_nonneg_right hp1_le1 hq1_pos.le
      _ ≤ 1 + lam := hinv1_le
  have h1lam_ge1 : 1 ≤ 1 + lam := by linarith
  have h1_le_sq : 1 + lam ≤ (1 + lam) ^ 2 := by nlinarith
  rw [hdiff]
  calc |(p₁ - p₂) / (1 - q₂) + p₁ / (1 - q₁) * ((q₁ - q₂) / (1 - q₂))|
      ≤ |(p₁ - p₂) / (1 - q₂)| + |p₁ / (1 - q₁) * ((q₁ - q₂) / (1 - q₂))| := abs_add_le _ _
    _ = |p₁ - p₂| * (1 / (1 - q₂)) + (p₁ / (1 - q₁)) * (|q₁ - q₂| * (1 / (1 - q₂))) := by
        rw [abs_div, abs_of_pos hq2_pos, abs_mul, abs_of_nonneg (div_nonneg hp₁0 hq1_pos.le),
          abs_div, abs_of_pos hq2_pos]; ring
    _ ≤ |p₁ - p₂| * (1 + lam) ^ 2 + (1 + lam) * (|q₁ - q₂| * (1 + lam)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hinv_le.trans h1_le_sq) (abs_nonneg _))
          (mul_le_mul hrat_le (mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _))
            (by positivity) h1lam.le)
    _ = (1 + lam) ^ 2 * (|p₁ - p₂| + |q₁ - q₂|) := by ring

/-- Deterministic bounded-Lipschitz perturbation bound for `hcMsgAvg` under a valid cavity
switch (Appendix A.2, proof of Fact A.2). -/
theorem hcMsgAvg_cavity_diff_le {d n : ℕ} (hd : 1 ≤ d) (hn4 : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regGraphs d n) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms (by omega : 2 ≤ n) G)
    {B C : Fin d → Fin (n - 2)} (hBC : (B, C) ∈ validBC (by omega : 2 ≤ n) G τ)
    {lam M L : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hL : 0 ≤ L) {h : ℝ → ℝ}
    (hh_bd : ∀ x ∈ hcMsgInterval d lam, |h x| ≤ M)
    (hh_lip : ∀ x ∈ hcMsgInterval d lam, ∀ y ∈ hcMsgInterval d lam, |h x - h y| ≤ L * |x - y|) :
    |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ B C) lam h| ≤
      10 * M / (n : ℝ) +
        (2 * L * (1 + lam) ^ 2 / ((n - 2 : ℕ) : ℝ)) *
          ∑ u : Fin (n - 2), |hcOccProb G lam (τ (cavEmb n u)) -
            hcOccProb (cavityGraph G τ B C) lam u| := by
  classical
  have hn : 2 ≤ n := by omega
  set G' := cavityGraph G τ B C
  have hM_valid := isCavityMarked_of_valid hn hG hτ hBC
  have hG' : G' ∈ regGraphs d (n - 2) := mem_regGraphs.mpr hM_valid.1
  have hdegG : ∀ v : Fin n, (G.neighborFinset v).card ≤ d := fun v =>
    le_of_eq (mem_regGraphs_iff_card.mp hG v)
  have hdegG' : ∀ u : Fin (n - 2), (G'.neighborFinset u).card ≤ d := fun u =>
    le_of_eq (mem_regGraphs_iff_card.mp hG' u)
  let H₀ : SimpleGraph (Fin (n - 2)) := G.comap (cavVertexEmb τ)
  let E₀ : Finset (Fin (n - 2) × Fin (n - 2)) := dirEdges H₀
  let embPair : Fin (n - 2) × Fin (n - 2) → Fin n × Fin n :=
    fun p => (cavVertexEmb τ p.1, cavVertexEmb τ p.2)
  have hemb_inj : Function.Injective embPair := fun _ _ h =>
    Prod.ext ((cavVertexEmb τ).injective (Prod.mk.inj h).1)
      ((cavVertexEmb τ).injective (Prod.mk.inj h).2)
  have hE₀_sub_G : E₀.image embPair ⊆ dirEdges G := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hE₀_sub_G' : E₀ ⊆ dirEdges G' := fun p hp => by
    have hadj : H₀.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H₀.ne_of_adj hadj, .inl hadj⟩
  have hE₀_card_le : #E₀ ≤ d * (n - 2) :=
    (Finset.card_le_card hE₀_sub_G').trans_eq (card_dirEdges_eq hG')
  -- Edges of `G'` not in `E₀` are contained in the `2d` matching directed edges.
  have hdiffG'_card : #(dirEdges G' \ E₀) ≤ 2 * d := by
    let M1 := Finset.univ.image (fun i : Fin d => (B i, C i))
    let M2 := Finset.univ.image (fun i : Fin d => (C i, B i))
    have hsub : dirEdges G' \ E₀ ⊆ M1 ∪ M2 := fun p hp => by
      rcases Finset.mem_sdiff.mp hp with ⟨hG'p, hnot0⟩
      rcases (Finset.mem_filter.mp hG'p).2.2 with hadj | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact False.elim (hnot0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
          Prod.ext h1.symm h2.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
          Prod.ext h1.symm h2.symm⟩)
    calc #(dirEdges G' \ E₀) ≤ #(M1 ∪ M2) := Finset.card_le_card hsub
      _ ≤ #M1 + #M2 := Finset.card_union_le M1 M2
      _ ≤ d + d := add_le_add (Finset.card_image_le.trans_eq (by simp))
          (Finset.card_image_le.trans_eq (by simp))
      _ = 2 * d := by omega
  have hdiffG_card : #(dirEdges G \ E₀.image embPair) ≤ 4 * d := by
    have h1 := Finset.card_sdiff_add_card_eq_card hE₀_sub_G
    have h2 := Finset.card_sdiff_add_card_eq_card hE₀_sub_G'
    rw [card_dirEdges_eq hG, Finset.card_image_of_injective _ hemb_inj] at h1
    rw [card_dirEdges_eq hG'] at h2
    have hmul : d * n = d * (n - 2) + 2 * d := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this, mul_add]
      ring
    omega
  -- Split both averages into `E₀` plus boundary terms.
  set dn : ℝ := (d : ℝ) * (n : ℝ)
  set dn2 : ℝ := (d : ℝ) * ((n - 2 : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_pos : 0 < dn := mul_pos hd_pos hn_pos
  have hdn2_pos : 0 < dn2 := mul_pos hd_pos hn2_pos
  have hG_split : ∑ p ∈ dirEdges G, h (hcMsg G lam p.1 p.2) =
      (∑ p ∈ E₀, h (hcMsg G lam (cavVertexEmb τ p.1) (cavVertexEmb τ p.2))) +
        ∑ p ∈ dirEdges G \ E₀.image embPair, h (hcMsg G lam p.1 p.2) := by
    rw [← Finset.sum_sdiff hE₀_sub_G, Finset.sum_image (fun _ _ _ _ he => hemb_inj he), add_comm]
  have hG'_split : ∑ p ∈ dirEdges G', h (hcMsg G' lam p.1 p.2) =
      (∑ p ∈ E₀, h (hcMsg G' lam p.1 p.2)) +
        ∑ p ∈ dirEdges G' \ E₀, h (hcMsg G' lam p.1 p.2) := by
    rw [← Finset.sum_sdiff hE₀_sub_G', add_comm]
  have hbd_G : |∑ p ∈ dirEdges G \ E₀.image embPair, h (hcMsg G lam p.1 p.2)| ≤
      (4 * d : ℕ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _p ∈ dirEdges G \ E₀.image embPair, M :=
          Finset.sum_le_sum fun p hp => hh_bd _
            (hcMsg_mem_interval G hdegG hlam (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
      _ = (#(dirEdges G \ E₀.image embPair) : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * d : ℕ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiffG_card) hM
  have hbd_G' : |∑ p ∈ dirEdges G' \ E₀, h (hcMsg G' lam p.1 p.2)| ≤ (2 * d : ℕ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _p ∈ dirEdges G' \ E₀, M :=
          Finset.sum_le_sum fun p hp => hh_bd _
            (hcMsg_mem_interval G' hdegG' hlam (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
      _ = (#(dirEdges G' \ E₀) : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * d : ℕ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiffG'_card) hM
  have hbd_E0 : |∑ p ∈ E₀, h (hcMsg G lam (cavVertexEmb τ p.1) (cavVertexEmb τ p.2))| ≤
      dn2 * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _p ∈ E₀, M := Finset.sum_le_sum fun p hp =>
          hh_bd _ (hcMsg_mem_interval G hdegG hlam (Finset.mem_filter.mp hp).2)
      _ = (#E₀ : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ dn2 * M := mul_le_mul_of_nonneg_right
          (by have := Nat.cast_le (α := ℝ).mpr hE₀_card_le; push_cast at this; exact this) hM
  -- Lipschitz bound on the shared edges `E₀`.
  have hlip_E0 : |∑ p ∈ E₀, (h (hcMsg G lam (cavVertexEmb τ p.1) (cavVertexEmb τ p.2)) -
      h (hcMsg G' lam p.1 p.2))| ≤
      L * (1 + lam) ^ 2 * (2 * (d : ℝ) * ∑ u : Fin (n - 2),
        |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_e : ∀ p ∈ E₀,
        |h (hcMsg G lam (cavVertexEmb τ p.1) (cavVertexEmb τ p.2)) - h (hcMsg G' lam p.1 p.2)| ≤
        L * (1 + lam) ^ 2 *
          (|hcOccProb G lam (τ (cavEmb n p.1)) - hcOccProb G' lam p.1| +
            |hcOccProb G lam (τ (cavEmb n p.2)) - hcOccProb G' lam p.2|) := fun p hp => by
      have hadjG : G.Adj (cavVertexEmb τ p.1) (cavVertexEmb τ p.2) := (Finset.mem_filter.mp hp).2
      have hadjG' : G'.Adj p.1 p.2 := (Finset.mem_filter.mp (hE₀_sub_G' hp)).2
      have hmG := hcMsg_mem_interval G hdegG hlam hadjG
      have hmG' := hcMsg_mem_interval G' hdegG' hlam hadjG'
      refine (hh_lip _ hmG _ hmG').trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hL
      exact abs_div_one_sub_le hlam.le
        (Finset.sum_nonneg fun _ _ => (isSpinPMF_hcPMF G hlam.le).1 _)
        (hcOccProb_le G hlam.le _) (hcOccProb_le G hlam.le _) (hcOccProb_le G' hlam.le _)
    refine (Finset.sum_le_sum hpt_e).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set δ : Fin (n - 2) → ℝ := fun u => |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u|
    have h1 : ∑ p ∈ E₀, δ p.1 ≤ (d : ℝ) * ∑ u : Fin (n - 2), δ u := by
      calc ∑ p ∈ E₀, δ p.1 ≤ ∑ p ∈ dirEdges G', δ p.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hE₀_sub_G' fun _ _ _ => abs_nonneg _
        _ = ∑ u : Fin (n - 2), ∑ _p ∈ (dirEdges G').filter (fun p => p.1 = u), δ u := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := dirEdges G') (t := Finset.univ)
              (g := Prod.fst) (fun _ _ => Finset.mem_univ _)]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p hp => by
              rw [(Finset.mem_filter.mp hp).2]
        _ = (d : ℝ) * ∑ u : Fin (n - 2), δ u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hfib : #((dirEdges G').filter fun p => p.1 = u) = d := by
              rw [← mem_regGraphs_iff_card.mp hG' u]
              exact Finset.card_nbij Prod.snd
                (fun p hp => Finset.mem_coe.mpr ((G'.mem_neighborFinset u p.2).mpr (by
                  have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
                  rw [← h1.2]; exact (Finset.mem_filter.mp h1.1).2)))
                (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext
                  ((Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.trans
                    (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.symm) heq)
                (fun v hv => ⟨(u, v), Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (G'.mem_neighborFinset u v).mp (Finset.mem_coe.mp hv)⟩, rfl⟩), rfl⟩)
            rw [Finset.sum_const, hfib, nsmul_eq_mul]
    have h2 : ∑ p ∈ E₀, δ p.2 ≤ (d : ℝ) * ∑ u : Fin (n - 2), δ u := by
      have hswap : ∑ p ∈ E₀, δ p.2 = ∑ p ∈ E₀, δ p.1 := by
        refine Finset.sum_nbij Prod.swap (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hp).2.symm⟩) (fun _ _ _ _ h => Prod.swap_injective h)
          (fun p hp => ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hp).2.symm⟩, Prod.swap_swap p⟩) (fun _ _ => rfl)
      rw [hswap]; exact h1
    rw [Finset.sum_add_distrib]; linarith
  -- Put all 4 pieces together.
  simp only [hcMsgAvg]
  rw [hG_split, hG'_split]
  set S_G0 := ∑ p ∈ E₀, h (hcMsg G lam (cavVertexEmb τ p.1) (cavVertexEmb τ p.2))
  set S_G'0 := ∑ p ∈ E₀, h (hcMsg G' lam p.1 p.2)
  set R_G := ∑ p ∈ dirEdges G \ E₀.image embPair, h (hcMsg G lam p.1 p.2)
  set R_G' := ∑ p ∈ dirEdges G' \ E₀, h (hcMsg G' lam p.1 p.2)
  have hdecomp : (1 / dn) * (S_G0 + R_G) - (1 / dn2) * (S_G'0 + R_G') =
      (1 / dn - 1 / dn2) * S_G0 + (1 / dn) * R_G - (1 / dn2) * R_G' +
        (1 / dn2) * (S_G0 - S_G'0) := by ring
  rw [hdecomp]
  have hcoeff_eq : |1 / dn - 1 / dn2| = 2 / ((n : ℝ) * dn2) := by
    have hsub : 1 / dn - 1 / dn2 = -(2 / ((n : ℝ) * dn2)) := by
      dsimp only [dn, dn2]
      have hn_eq : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [hn_eq]; field_simp [hd_pos.ne', hn_pos.ne', (show (n : ℝ) - 2 ≠ 0 by linarith)]; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
  have h2_le : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - 2) by omega)
  have ht1 : |(1 / dn - 1 / dn2) * S_G0| ≤ 2 * M / (n : ℝ) := by
    rw [abs_mul, hcoeff_eq]
    calc 2 / ((n : ℝ) * dn2) * |S_G0| ≤ 2 / ((n : ℝ) * dn2) * (dn2 * M) :=
          mul_le_mul_of_nonneg_left hbd_E0 (by positivity)
      _ = 2 * M / (n : ℝ) := by field_simp [hn_pos.ne', hdn2_pos.ne']
  have ht2 : |(1 / dn) * R_G| ≤ 4 * M / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hdn_pos)]
    calc (1 / dn) * |R_G| ≤ (1 / dn) * ((4 * d : ℕ) * M) :=
          mul_le_mul_of_nonneg_left hbd_G (by positivity)
      _ = 4 * M / (n : ℝ) := by dsimp only [dn]; push_cast; field_simp [hd_pos.ne', hn_pos.ne']
  have ht3 : |(1 / dn2) * R_G'| ≤ 4 * M / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hdn2_pos)]
    calc (1 / dn2) * |R_G'| ≤ (1 / dn2) * ((2 * d : ℕ) * M) :=
          mul_le_mul_of_nonneg_left hbd_G' (by positivity)
      _ = 2 * M / ((n - 2 : ℕ) : ℝ) := by
          dsimp only [dn2]; push_cast; field_simp [hd_pos.ne', hn2_pos.ne']
      _ ≤ 4 * M / (n : ℝ) := by
          rw [div_le_div_iff₀ hn2_pos hn_pos]; nlinarith
  have ht4 : |(1 / dn2) * (S_G0 - S_G'0)| ≤
      (2 * L * (1 + lam) ^ 2 / ((n - 2 : ℕ) : ℝ)) *
        ∑ u : Fin (n - 2), |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u| := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hdn2_pos), ← Finset.sum_sub_distrib]
    calc (1 / dn2) * |∑ p ∈ E₀, _|
        ≤ (1 / dn2) * (L * (1 + lam) ^ 2 * (2 * (d : ℝ) *
            ∑ u : Fin (n - 2), |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u|)) :=
          mul_le_mul_of_nonneg_left hlip_E0 (by positivity)
      _ = _ := by dsimp only [dn2]; field_simp [hd_pos.ne', hn2_pos.ne']
  have htri : |(1 / dn - 1 / dn2) * S_G0 + (1 / dn) * R_G - (1 / dn2) * R_G' +
      (1 / dn2) * (S_G0 - S_G'0)| ≤
      |(1 / dn - 1 / dn2) * S_G0| + |(1 / dn) * R_G| + |(1 / dn2) * R_G'| +
        |(1 / dn2) * (S_G0 - S_G'0)| := by
    have h1 := abs_add_le ((1 / dn - 1 / dn2) * S_G0 + (1 / dn) * R_G - (1 / dn2) * R_G')
      ((1 / dn2) * (S_G0 - S_G'0))
    have h2 := abs_sub ((1 / dn - 1 / dn2) * S_G0 + (1 / dn) * R_G) ((1 / dn2) * R_G')
    have h3 := abs_add_le ((1 / dn - 1 / dn2) * S_G0) ((1 / dn) * R_G)
    linarith
  have h10 : 2 * M / (n : ℝ) + 4 * M / (n : ℝ) + 4 * M / (n : ℝ) = 10 * M / (n : ℝ) := by ring
  linarith

/-- Deterministic `k`-fold product stability bound for `hcMsgProdAvg` by one-coordinate-at-a-time
telescoping using `hcMsgAvg_cavity_diff_le`. -/
theorem hcMsgProdAvg_cavity_diff_le (k : ℕ) {d n : ℕ} (hd : 1 ≤ d) (hn4 : 4 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ validPerms (by omega : 2 ≤ n) G)
    {B C : Fin d → Fin (n - 2)} (hBC : (B, C) ∈ validBC (by omega : 2 ≤ n) G τ)
    {lam M L : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {F : (Fin k → ℝ) → ℝ}
    (hF_bd : ∀ q : Fin k → ℝ, (∀ i, q i ∈ hcMsgInterval d lam) → |F q| ≤ M)
    (hF_lip : ∀ (q : Fin k → ℝ) (i : Fin k) (x y : ℝ),
      (∀ j, q j ∈ hcMsgInterval d lam) → x ∈ hcMsgInterval d lam → y ∈ hcMsgInterval d lam →
      |F (Function.update q i x) - F (Function.update q i y)| ≤ L * |x - y|) :
    |hcMsgProdAvg k d G lam F - hcMsgProdAvg k d (cavityGraph G τ B C) lam F| ≤
      (k : ℝ) * (10 * M / (n : ℝ) +
        (2 * L * (1 + lam) ^ 2 / ((n - 2 : ℕ) : ℝ)) *
          ∑ u : Fin (n - 2), |hcOccProb G lam (τ (cavEmb n u)) -
            hcOccProb (cavityGraph G τ B C) lam u|) := by
  classical
  set G' := cavityGraph G τ B C
  have hM_valid := isCavityMarked_of_valid (by omega : 2 ≤ n) hG hτ hBC
  have hG' : G' ∈ regGraphs d (n - 2) := mem_regGraphs.mpr hM_valid.1
  have hdegG : ∀ v : Fin n, (G.neighborFinset v).card ≤ d := fun v =>
    le_of_eq (mem_regGraphs_iff_card.mp hG v)
  have hdegG' : ∀ u : Fin (n - 2), (G'.neighborFinset u).card ≤ d := fun u =>
    le_of_eq (mem_regGraphs_iff_card.mp hG' u)
  set D_err : ℝ := 10 * M / (n : ℝ) +
    (2 * L * (1 + lam) ^ 2 / ((n - 2 : ℕ) : ℝ)) *
      ∑ u : Fin (n - 2), |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb G' lam u|
  -- Prove by induction on `k` generalizing `F`!
  induction k with
  | zero =>
    simp only [hcMsgProdAvg, pow_zero, div_one, one_mul, Nat.cast_zero, zero_mul]
    have h1 : ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        ∑ e ∈ Fintype.piFinset (fun _ : Fin 0 => dirEdges H),
          F (fun i => hcMsg H lam (e i).1 (e i).2) = F Fin.elim0 := fun m H => by
      have : Fintype.piFinset (fun _ : Fin 0 => dirEdges H) = {Fin.elim0} := by
        ext e; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
      rw [this, Finset.sum_singleton]; congr 1; funext i; exact Fin.elim0 i
    rw [h1, h1, sub_self, abs_zero]
  | succ k ih =>
    -- Split coordinate `0` from the tail `Fin k` using `Fin.cons`.
    have hsplit : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (hH : H ∈ regGraphs d m),
        hcMsgProdAvg (k + 1) d H lam F =
          hcMsgAvg d H lam (fun x => hcMsgProdAvg k d H lam (fun q => F (Fin.cons x q))) := by
      intro m H _
      simp only [hcMsgProdAvg, hcMsgAvg, pow_succ', one_div, mul_inv]
      let φ : (Fin m × Fin m) × (Fin k → Fin m × Fin m) → (Fin (k + 1) → Fin m × Fin m) :=
        fun p => Fin.cons p.1 p.2
      have hbi : ∑ e ∈ Fintype.piFinset (fun _ : Fin (k + 1) => dirEdges H),
          F (fun i => hcMsg H lam (e i).1 (e i).2) =
          ∑ p ∈ dirEdges H, ∑ tail ∈ Fintype.piFinset (fun _ : Fin k => dirEdges H),
            F (Fin.cons (hcMsg H lam p.1 p.2) (fun j => hcMsg H lam (tail j).1 (tail j).2)) := by
        rw [← Finset.sum_product']
        refine (Finset.sum_nbij φ
          (fun p hp => Fintype.mem_piFinset.mpr fun i => Fin.cases (Finset.mem_product.mp hp).1
            (fun j => Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2 j) i)
          (fun p₁ _ p₂ _ heq => Prod.ext (by simpa [φ] using congrFun heq 0)
            (funext fun j => by simpa [φ] using congrFun heq j.succ))
          (fun e he => ⟨(e 0, fun j => e j.succ), Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp he 0, Fintype.mem_piFinset.mpr fun j =>
              Fintype.mem_piFinset.mp he j.succ⟩,
            funext fun i => Fin.cases rfl (fun _ => rfl) i⟩)
          (fun p _ => by congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i)).symm
      rw [hbi]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit n G hG, hsplit (n - 2) G' hG']
    let gG : ℝ → ℝ := fun x => hcMsgProdAvg k d G lam (fun q => F (Fin.cons x q))
    let gG' : ℝ → ℝ := fun x => hcMsgProdAvg k d G' lam (fun q => F (Fin.cons x q))
    -- Step A: `|hcMsgAvg d G lam gG - hcMsgAvg d G' lam gG| ≤ D_err`.
    have hgG_bd : ∀ x ∈ hcMsgInterval d lam, |gG x| ≤ M := fun x hx => by
      dsimp only [gG, hcMsgProdAvg]
      have hdn_pos : (0 : ℝ) < ((d : ℝ) * (n : ℝ)) ^ k := by positivity
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hdn_pos)]
      calc _ ≤ (1 / (((d : ℝ) * (n : ℝ)) ^ k)) *
            ∑ _e ∈ Fintype.piFinset (fun _ : Fin k => dirEdges G), M :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e he => hF_bd _ fun i => Fin.cases hx (fun j =>
                hcMsg_mem_interval G hdegG hlam
                  (Finset.mem_filter.mp (Fintype.mem_piFinset.mp he j)).2) i)) (by positivity)
        _ = M := by
            rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, card_dirEdges_eq hG, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
              ← mul_assoc, one_div_mul_cancel hdn_pos.ne', one_mul]
    have hgG_lip : ∀ x ∈ hcMsgInterval d lam, ∀ y ∈ hcMsgInterval d lam,
        |gG x - gG y| ≤ L * |x - y| := fun x hx y hy => by
      dsimp only [gG, hcMsgProdAvg]
      have hdn_pos : (0 : ℝ) < ((d : ℝ) * (n : ℝ)) ^ k := by positivity
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hdn_pos)]
      calc _ ≤ (1 / (((d : ℝ) * (n : ℝ)) ^ k)) *
            ∑ _e ∈ Fintype.piFinset (fun _ : Fin k => dirEdges G), (L * |x - y|) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e he => by
                let qx : Fin (k + 1) → ℝ := Fin.cons x (fun j => hcMsg G lam (e j).1 (e j).2)
                let qy : Fin (k + 1) → ℝ := Fin.cons y (fun j => hcMsg G lam (e j).1 (e j).2)
                have hq : ∀ i : Fin (k + 1), qx i ∈ hcMsgInterval d lam :=
                  fun i => Fin.cases hx (fun j => hcMsg_mem_interval G hdegG hlam
                    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp he j)).2) i
                have hup := hF_lip qx 0 x y hq hx hy
                have hu1 : Function.update qx 0 x = qx := by
                  funext i; exact Fin.cases (by simp [qx]) (fun j => by simp [qx]) i
                have hu2 : Function.update qx 0 y = qy := by
                  funext i; exact Fin.cases (by simp [qx, qy]) (fun j => by simp [qx, qy]) i
                rwa [hu1, hu2] at hup)) (by positivity)
        _ = L * |x - y| := by
            rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, card_dirEdges_eq hG, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
              ← mul_assoc, one_div_mul_cancel hdn_pos.ne', one_mul]
    have hstep1 : |hcMsgAvg d G lam gG - hcMsgAvg d G' lam gG| ≤ D_err :=
      hcMsgAvg_cavity_diff_le hd hn4 hG hτ hBC hlam hM hL hgG_bd hgG_lip
    -- Step B: `|hcMsgAvg d G' lam gG - hcMsgAvg d G' lam gG'| ≤ k * D_err` via IH.
    have hstep2 : |hcMsgAvg d G' lam gG - hcMsgAvg d G' lam gG'| ≤ (k : ℝ) * D_err := by
      simp only [hcMsgAvg, ← mul_sub, ← Finset.sum_sub_distrib]
      have hdn2_pos : (0 : ℝ) < (d : ℝ) * ((n - 2 : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr (by omega))
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hdn2_pos)]
      calc _ ≤ (1 / ((d : ℝ) * ((n - 2 : ℕ) : ℝ))) * ∑ _p ∈ dirEdges G', ((k : ℝ) * D_err) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun p hp => ?_)) (by positivity)
            have hx : hcMsg G' lam p.1 p.2 ∈ hcMsgInterval d lam :=
              hcMsg_mem_interval G' hdegG' hlam (Finset.mem_filter.mp hp).2
            refine ih (F := fun q => F (Fin.cons (α := fun _ => ℝ) (hcMsg G' lam p.1 p.2) q))
              (fun q hq => hF_bd _ fun i => Fin.cases hx hq i)
              (fun q j a b hq ha hb => ?_)
            let q0 : Fin (k + 1) → ℝ := Fin.cons (hcMsg G' lam p.1 p.2) q
            have hup := hF_lip q0 j.succ a b (fun i => Fin.cases hx hq i) ha hb
            have hu : ∀ c : ℝ, Function.update q0 j.succ c =
                Fin.cons (α := fun _ => ℝ) (hcMsg G' lam p.1 p.2) (Function.update q j c) :=
              fun c => by
                funext i
                exact Fin.cases
                  (by simp [q0, Function.update_of_ne (Fin.succ_ne_zero j).symm])
                  (fun l => by by_cases hl : l = j <;> simp [q0, hl]) i
            rwa [hu a, hu b] at hup
        _ = (k : ℝ) * D_err := by
            rw [Finset.sum_const, card_dirEdges_eq hG', nsmul_eq_mul, Nat.cast_mul, ← mul_assoc,
              one_div_mul_cancel hdn2_pos.ne', one_mul]
    have htri := abs_sub_le (hcMsgAvg d G lam gG) (hcMsgAvg d G' lam gG) (hcMsgAvg d G' lam gG')
    push_cast; linarith

/-- **Fact A.2(ii) (`fact:cavity-switch-stability`, empirical BP messages & products)**: for any
bounded coordinatewise Lipschitz `F : (Fin k → ℝ) → ℝ`, the `k`-fold empirical message average
`hcMsgProdAvg k` changes by `o(1)` in `L¹` under the two-root cavity switch. -/
theorem hc_cavity_switch_prod_msg_stability (k : ℕ) {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2) (hrs : IsReplicaSymmetric (hardcoreKernel d) d α)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {F : (Fin k → ℝ) → ℝ}
    (hF_bd : ∀ q : Fin k → ℝ, (∀ i, q i ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) →
      |F q| ≤ M)
    (hF_lip : ∀ (q : Fin k → ℝ) (i : Fin k) (x y : ℝ),
      (∀ j, q j ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) →
      x ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re →
      y ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re →
      |F (Function.update q i x) - F (Function.update q i y)| ≤ L * |x - y|) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsgProdAvg k d G lam F - hcMsgProdAvg k d (cavityGraph G τ B C) lam F|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have hocc := hc_cavity_switch_occ_stability hd hα hα2 hrs
  have h1n : Tendsto (fun n : ℕ => (k : ℝ) * (10 * M / (n : ℝ))) (admissibleFilter d) (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 10 * M / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (10 * M)).mono_left
        (inf_le_left : admissibleFilter d ≤ Filter.atTop)
    simpa only [mul_zero] using h0.const_mul (k : ℝ)
  have h2n : Tendsto (fun n : ℕ => (k : ℝ) * (4 * L * (1 + lam) ^ 2) *
      (if hn : 2 ≤ n then cavityCoupledExpect (d := d) hn (fun G τ B C =>
        (1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ B C) lam u|) else 0))
      (admissibleFilter d) (𝓝 0) := by
    simpa only [mul_zero] using hocc.const_mul ((k : ℝ) * (4 * L * (1 + lam) ^ 2))
  refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using h1n.add h2n)
  · refine Filter.Eventually.of_forall fun n => ?_
    by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact cavityCoupledExpect_nonneg hn fun _ _ _ _ _ _ => abs_nonneg _
    · simp [hn]
  · obtain ⟨_, _, hmrn_ev⟩ := cavity_marginal_rn_bound hd
    have hbig : ∀ᶠ n : ℕ in admissibleFilter d, 4 ≤ n :=
      (inf_le_left : admissibleFilter d ≤ Filter.atTop)
        (Filter.eventually_atTop.mpr ⟨4, fun _ h => h⟩)
    filter_upwards [hmrn_ev, hbig] with n hmrn hn4
    have hn : 2 ≤ n := by omega
    simp only [hn, ↓reduceDIte]
    rcases hmrn hn with ⟨hne, _, hvp, _, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2_le : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - 2) by omega)
    have hinv_le : 2 * L * (1 + lam) ^ 2 / ((n - 2 : ℕ) : ℝ) ≤
        4 * L * (1 + lam) ^ 2 * (1 / (n : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ hn2_pos hn_pos]
      nlinarith [show 0 ≤ L * (1 + lam) ^ 2 by positivity]
    have hpt : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC (d := d) hn G τ,
        |hcMsgProdAvg k d G lam F - hcMsgProdAvg k d (cavityGraph G τ p.1 p.2) lam F| ≤
        (k : ℝ) * (10 * M / (n : ℝ)) +
          ((k : ℝ) * (4 * L * (1 + lam) ^ 2)) * ((1 / (n : ℝ)) * ∑ u : Fin (n - 2),
            |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ p.1 p.2) lam u|) := by
      intro G hG τ hτ p hp
      have hdet := hcMsgProdAvg_cavity_diff_le k (by omega) hn4 hG hτ hp hlam hM hL hF_bd hF_lip
      have hsum_nn : 0 ≤ ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) - hcOccProb (cavityGraph G τ p.1 p.2) lam u| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hstep := mul_le_mul_of_nonneg_right hinv_le hsum_nn
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    refine (cavityCoupledExpect_mono hn
      (Φ₂ := fun G τ B C => (k : ℝ) * (10 * M / (n : ℝ)) +
        ((k : ℝ) * (4 * L * (1 + lam) ^ 2)) * ((1 / (n : ℝ)) * ∑ u : Fin (n - 2),
          |hcOccProb G lam (τ (cavEmb n u)) -
            hcOccProb (cavityGraph G τ B C) lam u|)) hpt).trans ?_
    have hconst : cavityCoupledExpect (d := d) hn (fun _ _ _ _ => (k : ℝ) * (10 * M / (n : ℝ))) =
        (k : ℝ) * (10 * M / (n : ℝ)) := by
      rw [cavityCoupledExpect_graph_only hn hne hvp, integral_rrgMeasure_eq_avg hne,
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'), one_mul]
    rw [cavityCoupledExpect_add, hconst, cavityCoupledExpect_const_mul]

/-- **Fact A.2(ii) (1D specialization)**: bounded Lipschitz test functions `h` on `ℐ_λ` have
`𝔼_{𝕄_n}[|∫ h dη_G - ∫ h dη_{G'}|] → 0`. -/
theorem hc_cavity_switch_msg_stability {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {h : ℝ → ℝ}
    (hh_bd : ∀ x ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re, |h x| ≤ M)
    (hh_lip : ∀ x ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
      ∀ y ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re, |h x - h y| ≤ L * |x - y|) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        cavityCoupledExpect (d := d) hn (fun G τ B C =>
          |hcMsgAvg d G lam h - hcMsgAvg d (cavityGraph G τ B C) lam h|)
      else 0) (admissibleFilter d) (𝓝 0) := by
  classical
  intro lam
  have hprod := hc_cavity_switch_prod_msg_stability 1 hd hα hα2 hrs hM hL
    (F := fun q : Fin 1 → ℝ => h (q 0))
    (fun q hq => hh_bd (q 0) (hq 0))
    (fun q i x y _ hx hy => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi; simpa using hh_lip x hx y hy)
  dsimp only at hprod
  refine hprod.congr fun n => ?_
  split_ifs with hn
  · have heq : ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        hcMsgProdAvg 1 d H ((hardcoreFugacity d (α : ℂ)).re) (fun q => h (q 0)) =
          hcMsgAvg d H ((hardcoreFugacity d (α : ℂ)).re) h := fun m H => by
      simp only [hcMsgProdAvg, hcMsgAvg, pow_one]
      congr 1
      refine Finset.sum_nbij (fun e => e 0)
        (fun e he => Fintype.mem_piFinset.mp he 0)
        (fun e₁ _ e₂ _ heq => funext fun i => by rw [Fin.eq_zero i]; exact heq)
        (fun p hp => ⟨fun _ => p, Fintype.mem_piFinset.mpr fun _ => hp, rfl⟩)
        (fun _ _ => rfl)
    dsimp only [lam]; simp_rw [heq]
  · rfl

end CavitySwitchStability


end Papers.arxiv_2610_40510
