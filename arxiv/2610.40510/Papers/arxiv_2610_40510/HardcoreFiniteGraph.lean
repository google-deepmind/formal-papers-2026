module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.RSMeasureProperties

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Finite-Graph Hardcore Gibbs Measures and Switching Concentration

Formalizes real-valued hardcore Gibbs measures on arbitrary finite simple graphs, exact bridges
to the Bethe canonical form (`SpinModels.lean`), local marginal bounds, `rrgMeasure` averages,
the `O(n)` switching variance bound, and thermodynamic concentration (`IsThermoRS` from mean
free-energy convergence) for Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the
Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Real-Valued Hardcore Model on Arbitrary Finite Simple Graphs -/

section HardcoreFiniteGraph

/-- Hardcore configuration weight `λ^{|σ|}` if `σ` is an independent set of `H`, and `0`
otherwise. -/
@[expose] noncomputable def hcWeight {V : Type*} [Fintype V] (H : SimpleGraph V) (lam : ℝ)
    (σ : V → Bool) : ℝ :=
  open scoped Classical in
  if ∀ u v, H.Adj u v → ¬ (σ u = true ∧ σ v = true) then
    lam ^ #(Finset.univ.filter fun v : V => σ v = true)
  else 0

/-- Real-valued hardcore partition function `Z_H(λ) = ∑_σ hcWeight H lam σ`. -/
@[expose] noncomputable def hcZ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (lam : ℝ) : ℝ := ∑ σ : V → Bool, hcWeight H lam σ

/-- Hardcore Gibbs PMF `μ_H(σ) = hcWeight H lam σ / Z_H(λ)` on `V → Bool`. -/
@[expose] noncomputable def hcPMF {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (lam : ℝ) (σ : V → Bool) : ℝ := hcWeight H lam σ / hcZ H lam

/-- Single-site occupation probability `p_{v,H} = μ_H(σ_v = 1)`. -/
@[expose] noncomputable def hcOccProb {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (lam : ℝ) (v : V) : ℝ := marginal1 (hcPMF H lam) v true

/-- Hardcore BP cavity message `m_{u → v, H} = p_{u,H} / (1 - p_{v,H})` along a directed edge
`u → v` (agreeing with `μ_{H - v}(σ_u = 1)` whenever `H.Adj u v`). -/
@[expose] noncomputable def hcMsg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (lam : ℝ) (u v : V) : ℝ :=
  hcOccProb H lam u / (1 - hcOccProb H lam v)

/-- Tree BP recurrence map `𝒯(q₁, …, q_{d-1}) = λ ∏(1 - q_i) / (1 + λ ∏(1 - q_i))`. -/
@[expose] noncomputable def hcBPMap (d : ℕ) (lam : ℝ) (q : Fin (d - 1) → ℝ) : ℝ :=
  let P := ∏ i : Fin (d - 1), (1 - q i)
  lam * P / (1 + lam * P)

/-- Root marginal map `𝒰(q₁, …, q_d) = λ ∏(1 - q_i) / (1 + λ ∏(1 - q_i))`. -/
@[expose] noncomputable def hcRootMap (d : ℕ) (lam : ℝ) (q : Fin d → ℝ) : ℝ :=
  let P := ∏ i : Fin d, (1 - q i)
  lam * P / (1 + lam * P)

/-- Uniform BP cavity message interval `ℐ_λ = [λ(1 + λ)^{-d}, λ / (1 + λ)]`. -/
@[expose] noncomputable def hcMsgInterval (d : ℕ) (lam : ℝ) : Set ℝ :=
  Set.Icc (lam / (1 + lam) ^ d) (lam / (1 + lam))

/-- Real fugacity `λ(α) = α (1 - α)^{d - 1} / (1 - 2α)^d` is strictly positive for
`α ∈ (0, 1/2)`. -/
theorem hcFug_re_eq {d : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    (hardcoreFugacity d (α : ℂ)).re = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d ∧
      0 < (hardcoreFugacity d (α : ℂ)).re := by
  have hC : hardcoreFugacity d (α : ℂ) =
      ((α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d : ℝ) : ℂ) := by simp [hardcoreFugacity]
  have hre : (hardcoreFugacity d (α : ℂ)).re = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d := by
    rw [hC, Complex.ofReal_re]
  refine ⟨hre, ?_⟩
  rw [hre]
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 - 2 * α := by linarith
  positivity

/-- Nonnegativity of `hcWeight H lam σ` for `0 ≤ lam`. -/
theorem hcWeight_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam)
    (σ : V → Bool) : 0 ≤ hcWeight H lam σ := by
  classical simp only [hcWeight]; split_ifs
  · exact pow_nonneg hlam _
  · exact le_rfl

/-- `1 ≤ hcZ H lam` for every finite graph `H` and `0 ≤ lam` (from the all-false configuration). -/
theorem hcZ_ge_one {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) : 1 ≤ hcZ H lam := by
  have h0 : hcWeight H lam (fun _ => false) = 1 := by classical simp [hcWeight]
  exact h0 ▸ Finset.single_le_sum (f := hcWeight H lam) (fun σ _ => hcWeight_nonneg H hlam σ)
    (Finset.mem_univ _)

/-- Positivity `0 < hcZ H lam` for `0 ≤ lam`. -/
theorem hcZ_pos {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) : 0 < hcZ H lam := lt_of_lt_of_le zero_lt_one (hcZ_ge_one H hlam)

/-- Upper bound `hcZ H lam ≤ (1 + lam) ^ |V|` for `0 ≤ lam`. -/
theorem hcZ_le_pow {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) : hcZ H lam ≤ (1 + lam) ^ Fintype.card V := by
  classical
  have hle : hcZ H lam ≤ ∑ σ : V → Bool, lam ^ #(Finset.univ.filter fun v : V => σ v = true) :=
    Finset.sum_le_sum fun σ _ => by
      simp only [hcWeight]; split_ifs
      · exact le_rfl
      · exact pow_nonneg hlam _
  refine hle.trans_eq ?_
  have hprod : (1 + lam) ^ Fintype.card V =
      ∏ _v : V, ∑ b : Bool, (if b = true then lam else 1) := by
    simp [add_comm]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V => σ v = true)]
  have h1 : (∏ v ∈ Finset.univ.filter (fun v : V => σ v = true),
      if σ v = true then lam else 1) = lam ^ #(Finset.univ.filter fun v : V => σ v = true) := by
    rw [Finset.prod_congr rfl (g := fun _ => lam) fun v hv => by simp [(Finset.mem_filter.mp hv).2],
      Finset.prod_const]
  have h2 : (∏ v ∈ Finset.univ.filter (fun v : V => ¬ (σ v = true)),
      if σ v = true then lam else 1) = 1 :=
    Finset.prod_eq_one fun v hv => by simp [(Finset.mem_filter.mp hv).2]
  rw [h1, h2, mul_one]

/-- `hcPMF H lam` is a valid spin PMF whenever `0 ≤ lam`. -/
theorem isSpinPMF_hcPMF {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) : IsSpinPMF (hcPMF H lam) :=
  ⟨fun σ => div_nonneg (hcWeight_nonneg H hlam σ) (hcZ_pos H hlam).le, by
    simp only [hcPMF, ← Finset.sum_div]; exact div_self (hcZ_pos H hlam).ne'⟩

/-- `hcZ` agrees with `(hardcorePartitionFn G (lam : ℂ)).re` on every finite simple graph `G`. -/
theorem hcZ_eq_hardcorePartitionFn_re {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) :
    hcZ G lam = (hardcorePartitionFn G (lam : ℂ)).re := by
  classical
  simp only [hcZ, hardcorePartitionFn, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [hcWeight]
  split_ifs with hind
  · rw [Finset.prod_eq_one fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk]
        cases hu : σ u <;> cases hv : σ v <;>
          first | rfl | exact False.elim (hind u v he ⟨hu, hv⟩),
      one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  · push Not at hind; rcases hind with ⟨u, v, huv, hu, hv⟩
    have he : s(u, v) ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv
    rw [Finset.prod_eq_zero he (by simp [hu, hv]), zero_mul, Complex.zero_re]

/-- `hcZ` at real fugacity agrees with `(hardcoreZ d G (α : ℂ)).re`. -/
theorem hcZ_eq_hardcoreZ_re {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    hcZ G (hardcoreFugacity d (α : ℂ)).re = (hardcoreZ d G (α : ℂ)).re := by
  have hC : hardcoreFugacity d (α : ℂ) = ((hardcoreFugacity d (α : ℂ)).re : ℂ) := by
    rw [(hcFug_re_eq hα hα2).1]; simp [hardcoreFugacity]
  conv_rhs => rw [hardcoreZ, hC]
  exact hcZ_eq_hardcorePartitionFn_re G _

/-- On any simple `d`-regular graph `G` (`d ≥ 1`) and `α ∈ (0, 1/2)`, all canonical hardcore
configuration weights have nonnegative real part and `gibbsProb (hardcoreKernel d) G α` equals
`hcPMF G (hardcoreFugacity d α).re`. -/
theorem hcPMF_eq_gibbsProb {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph V} (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : V => d))
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    (∀ σ : V → Bool, 0 ≤ (normConfigWeight (hardcoreKernel d) G (α : ℂ) σ).re) ∧
      hcPMF G (hardcoreFugacity d (α : ℂ)).re = gibbsProb (hardcoreKernel d) G α := by
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1αC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast h1α.ne'
  have h2αC : (1 : ℂ) - 2 * (α : ℂ) ≠ 0 := by exact_mod_cast h2α.ne'
  set lam : ℝ := (hardcoreFugacity d (α : ℂ)).re
  have hlam_pos : 0 < lam := (hcFug_re_eq hα hα2).2
  have hlamC : hardcoreFugacity d (α : ℂ) = (lam : ℂ) := by
    rw [show lam = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d from (hcFug_re_eq hα hα2).1]
    simp [hardcoreFugacity]
  obtain ⟨g, hg, rfl⟩ := exists_simplePairing_of_mem_prescribedDegreeSet hG
  set G₀ := SimpleGraph.pairingToSimpleGraph g
  have hCn_real : ((hardcoreKernel d).C (α : ℂ) ^ Fintype.card V).im = 0 ∧
      0 < ((hardcoreKernel d).C (α : ℂ) ^ Fintype.card V).re := by
    have hphi : hardcorePhi d (α : ℂ) =
        ((((d : ℝ) - 1) * Real.log (1 - α) - (d : ℝ) / 2 * Real.log (1 - 2 * α) : ℝ) : ℂ) := by
      simp only [hardcorePhi, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
      rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log h1α.le,
        show (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log h2α.le]
    have hCeq : (hardcoreKernel d).C (α : ℂ) ^ Fintype.card V =
        ((Real.exp ((((d : ℝ) - 1) * Real.log (1 - α) -
          (d : ℝ) / 2 * Real.log (1 - 2 * α))) ^ Fintype.card V : ℝ) : ℂ) := by
      simp only [BetheKernel.C, hardcoreKernel, hphi, ← Complex.ofReal_exp, ← Complex.ofReal_pow]
    rw [hCeq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, pow_pos (Real.exp_pos _) _⟩
  set Cpow : ℝ := ((hardcoreKernel d).C (α : ℂ) ^ Fintype.card V).re
  have hterm : ∀ σ : V → Bool,
      Cpow * (normConfigWeight (hardcoreKernel d) G₀ (α : ℂ) σ).re = hcWeight G₀ lam σ := by
    intro σ
    classical
    have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
    have hπR : ∀ a : Bool, ((hardcoreKernel d).π (α : ℂ) a).im = 0 := fun
      | false => by simp
      | true => by simp
    have hMR : ∀ a b : Bool, ((hardcoreKernel d).M (α : ℂ) a b).im = 0 := fun a b => by
      have hPR : ((hardcoreKernel d).P (α : ℂ) a b).im = 0 := by
        cases a <;> cases b <;> simp [hardcoreKernel]
      rw [BetheKernel.M, hR _ hPR, hR _ (hπR a), hR _ (hπR b),
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
    have hw_im : (normConfigWeight (hardcoreKernel d) G₀ (α : ℂ) σ).im = 0 := by
      rw [← normConfigWeightPairing_eq_of_isSimplePairing (hardcoreKernel d) hg]
      have h1 : (∏ v : V, (hardcoreKernel d).π (α : ℂ) (σ v)).im = 0 := by
        rw [show (∏ v : V, (hardcoreKernel d).π (α : ℂ) (σ v)) =
            ((∏ v : V, ((hardcoreKernel d).π (α : ℂ) (σ v)).re : ℝ) : ℂ) by
          rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun v _ => Complex.ext rfl (hπR _),
          Complex.ofReal_im]
      have h2 : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d)
            => (hardcoreKernel d).M (α : ℂ) (σ x.1) (σ y.1),
            fun _ _ => (hardcoreKernel d).M_symm _ _ _⟩ e).im = 0 := by
        rw [show (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d)
              => (hardcoreKernel d).M (α : ℂ) (σ x.1) (σ y.1),
              fun _ _ => (hardcoreKernel d).M_symm _ _ _⟩ e) =
            ((∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d)
              => ((hardcoreKernel d).M (α : ℂ) (σ x.1) (σ y.1)).re,
              fun _ _ => congrArg Complex.re ((hardcoreKernel d).M_symm _ _ _)⟩ e : ℝ) : ℂ) by
          rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun e _ => ?_
          induction e using Sym2.ind with | _ x y => exact Complex.ext rfl (hMR _ _),
          Complex.ofReal_im]
      simp [normConfigWeightPairing, Complex.mul_im, h1, h2]
    have hmul_re : Cpow * (normConfigWeight (hardcoreKernel d) G₀ (α : ℂ) σ).re =
        ((hardcoreKernel d).C (α : ℂ) ^ Fintype.card V *
          normConfigWeight (hardcoreKernel d) G₀ (α : ℂ) σ).re := by
      rw [Complex.mul_re, hCn_real.1, hw_im]; ring
    rw [hmul_re, ← normConfigWeightPairing_eq_of_isSimplePairing (hardcoreKernel d) hg]
    by_cases hind : ∀ u v, G₀.Adj u v → ¬ (σ u = true ∧ σ v = true)
    · have hindg : ∀ x : SimpleGraph.HalfEdge (fun _ : V => d),
          ¬ (σ x.1 = true ∧ σ (g x).1 = true) := fun x h =>
        hind x.1 (g x).1 (hg.pairingToSimpleGraph_adj.mpr ⟨x.2, rfl⟩) h
      have hdeg_sum : (2 : ℕ) * #(pairingEdges g) = Fintype.card V * d := by
        simpa [Finset.sum_const, smul_eq_mul] using two_mul_card_pairingEdges hg.isPairing
      set k := #(Finset.univ.filter fun v : V => σ v = true)
      set n0 := #(Finset.univ.filter fun v : V => ¬ (σ v = true))
      have hVcard : Fintype.card V = n0 + k := by
        rw [add_comm, ← Finset.card_univ, Finset.card_filter_add_card_filter_not]
      have hπ : ∀ a : Bool, (hardcoreKernel d).π (α : ℂ) a ≠ 0 := fun
        | false => by simpa using h1αC
        | true => by simpa using hαC
      rw [normConfigWeightPairing_eq_div_pow_sub_one hd (hardcoreKernel d) hg.isPairing hπ σ]
      set p : Sym2 (SimpleGraph.HalfEdge (fun _ : V => d)) → Prop := fun e =>
        Sym2.lift ⟨fun x y => xor (σ x.1) (σ y.1), fun _ _ => Bool.xor_comm _ _⟩ e = true
      have hE01 : #((pairingEdges g).filter p) = d * k := by
        have hbij : #(Finset.univ.filter
              fun x : SimpleGraph.HalfEdge (fun _ : V => d) => σ x.1 = true) =
            #((pairingEdges g).filter p) := by
          refine Finset.card_nbij (fun x => s(x, g x)) ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
            refine ⟨mem_pairingEdges_iff.mpr ⟨x, rfl⟩, ?_⟩
            change xor (σ x.1) (σ (g x).1) = true
            cases hgx : σ (g x).1 <;> [simp [hx.2]; exact False.elim (hindg x ⟨hx.2, hgx⟩)]
          · intro x hx y hy hxy; rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            exact (Sym2.eq_iff.mp hxy).elim And.left fun ⟨h, _⟩ =>
              False.elim (hindg y ⟨hy.2, h ▸ hx.2⟩)
          · intro e he; rw [Finset.mem_coe, Finset.mem_filter] at he
            rcases mem_pairingEdges_iff.mp he.1 with ⟨x, rfl⟩
            have hxor : xor (σ x.1) (σ (g x).1) = true := he.2
            cases hx : σ x.1
            · exact ⟨g x, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa [hx] using hxor⟩), by
                  change s(g x, g (g x)) = s(x, g x); rw [hg.isPairing.apply_apply x, Sym2.eq_swap]⟩
            · exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩
        rw [← hbij, show (Finset.univ.filter fun x : SimpleGraph.HalfEdge (fun _ : V => d) =>
            σ x.1 = true) = (Finset.univ.filter fun v : V => σ v = true).sigma (fun _ =>
              Finset.univ) by ext ⟨v, i⟩; simp,
          Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]
      have hCn : ((hardcoreKernel d).C (α : ℂ)) ^ Fintype.card V =
          (1 - (α : ℂ)) ^ (Fintype.card V * (d - 1)) / (1 - 2 * (α : ℂ)) ^ #(pairingEdges g) := by
        have hmC : (2 : ℂ) * (#(pairingEdges g) : ℂ) = (Fintype.card V : ℂ) * (d : ℂ) := by
          exact_mod_cast hdeg_sum
        simp only [BetheKernel.C, hardcoreKernel, hardcorePhi, ← Complex.exp_nat_mul]
        rw [show (Fintype.card V : ℂ) * (((d : ℂ) - 1) * Complex.log (1 - (α : ℂ)) -
              (d : ℂ) / 2 * Complex.log (1 - 2 * (α : ℂ))) =
            ((Fintype.card V * (d - 1) : ℕ) : ℂ) * Complex.log (1 - (α : ℂ)) -
              (#(pairingEdges g) : ℂ) * Complex.log (1 - 2 * (α : ℂ)) by
            rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
            linear_combination (Complex.log (1 - 2 * (α : ℂ)) / 2) * hmC,
          Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul,
          Complex.exp_log h1αC, Complex.exp_log h2αC]
      have hPprod : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge
            (fun _ : V => d) => (hardcoreKernel d).P (α : ℂ) (σ x.1) (σ y.1),
            fun _ _ => (hardcoreKernel d).P_symm _ _ _⟩ e) =
          (1 - 2 * (α : ℂ)) ^ #((pairingEdges g).filter fun e => ¬ p e) * (α : ℂ) ^ (d * k) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (pairingEdges g) p, mul_comm]; congr 1
        · rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun e he => ?_
          rw [Finset.mem_filter] at he; rcases mem_pairingEdges_iff.mp he.1 with ⟨x, rfl⟩
          have hnp : ¬ (xor (σ x.1) (σ (g x).1) = true) := he.2
          cases hx : σ x.1 <;> cases hgx : σ (g x).1 <;>
            first | exact False.elim (hindg x ⟨hx, hgx⟩) | simp [hx, hgx, hardcoreKernel] at hnp ⊢
        · rw [← hE01, ← Finset.prod_const]; refine Finset.prod_congr rfl fun e he => ?_
          rw [Finset.mem_filter] at he; rcases mem_pairingEdges_iff.mp he.1 with ⟨x, rfl⟩
          have hp : xor (σ x.1) (σ (g x).1) = true := he.2
          cases hx : σ x.1 <;> cases hgx : σ (g x).1 <;> simp [hx, hgx, hardcoreKernel] at hp ⊢
      have hVprod : (∏ v : V, (hardcoreKernel d).π (α : ℂ) (σ v) ^ (d - 1)) =
          (1 - (α : ℂ)) ^ (n0 * (d - 1)) * (α : ℂ) ^ (k * (d - 1)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V => σ v = true),
          mul_comm]; congr 1
        · rw [Finset.prod_congr rfl fun v hv => by
            rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hv).2, hardcoreKernel_π_false],
            Finset.prod_const, ← pow_mul, mul_comm]
        · rw [Finset.prod_congr rfl fun v hv => by
            rw [(Finset.mem_filter.mp hv).2, hardcoreKernel_π_true],
            Finset.prod_const, ← pow_mul, mul_comm]
      have hCeq : ((hardcoreKernel d).C (α : ℂ)) ^ Fintype.card V *
          ((∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d) =>
              (hardcoreKernel d).P (α : ℂ) (σ x.1) (σ y.1),
              fun _ _ => (hardcoreKernel d).P_symm _ _ _⟩ e) /
            ∏ v : V, (hardcoreKernel d).π (α : ℂ) (σ v) ^ (d - 1)) = (lam : ℂ) ^ k := by
        rw [hCn, hPprod, hVprod, ← hlamC, hardcoreFugacity,
          show #(pairingEdges g) = #((pairingEdges g).filter fun e => ¬ p e) +
            #((pairingEdges g).filter p) by rw [add_comm, Finset.card_filter_add_card_filter_not p],
          hE01, hVcard]
        have hdk : d * k = k + k * (d - 1) := by have := Nat.sub_add_cancel hd; nlinarith
        rw [add_mul, pow_add, pow_add, hdk, pow_add, div_pow, mul_pow, ← pow_mul, ← pow_mul, hdk,
          show (d - 1) * k = k * (d - 1) by ring]
        field_simp [hαC, h1αC, h2αC, show (1 : ℂ) - (α : ℂ) * 2 ≠ 0 by rwa [mul_comm]]; ring
      rw [hCeq, ← Complex.ofReal_pow, Complex.ofReal_re, hcWeight]
      split_ifs; rfl
    · push Not at hind; rcases hind with ⟨u, v, huv, hu, hv⟩
      rcases hg.pairingToSimpleGraph_adj.mp huv with ⟨h, hh⟩
      have hmem : s(⟨u, h⟩, g ⟨u, h⟩) ∈ pairingEdges g := mem_pairingEdges_iff.mpr ⟨⟨u, h⟩, rfl⟩
      rw [normConfigWeightPairing, Finset.prod_eq_zero hmem (by
        simp [BetheKernel.M, hardcoreKernel, hu, hh, hv]), mul_zero, mul_zero, Complex.zero_re,
        hcWeight]
      split_ifs with h'
      · exact False.elim (h' u v huv ⟨hu, hv⟩)
      · rfl
  have hw_nn : ∀ σ : V → Bool, 0 ≤ (normConfigWeight (hardcoreKernel d) G₀ (α : ℂ) σ).re :=
    fun σ => by
      have := hterm σ
      have hnn := hcWeight_nonneg G₀ hlam_pos.le σ
      nlinarith [hCn_real.2]
  refine ⟨hw_nn, funext fun σ => ?_⟩
  have hZeq : Cpow * (normPartitionFn (hardcoreKernel d) G₀ (α : ℂ)).re = hcZ G₀ lam := by
    rw [normPartitionFn, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => hterm τ
  have hZne : (normPartitionFn (hardcoreKernel d) G₀ (α : ℂ)).re ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hZeq; linarith [hcZ_pos G₀ hlam_pos.le]
  rw [gibbsProb, ite_eq_right_iff.mpr (fun h => False.elim (hZne h)), hcPMF, ← hterm σ, ← hZeq,
    mul_div_mul_left _ _ hCn_real.2.ne']

/-! #### Isomorphism invariance and local marginal bounds -/

/-- `hcWeight` is preserved under graph isomorphism `e : V ≃ W`. -/
theorem hcWeight_of_iso {V W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph V}
    {H' : SimpleGraph W} (e : V ≃ W) (hadj : ∀ u v, H.Adj u v ↔ H'.Adj (e u) (e v))
    (lam : ℝ) (σ : W → Bool) :
    hcWeight H lam (σ ∘ e) = hcWeight H' lam σ := by
  classical
  have hind : (∀ u v, H.Adj u v → ¬ ((σ ∘ e) u = true ∧ (σ ∘ e) v = true)) ↔
      (∀ x y, H'.Adj x y → ¬ (σ x = true ∧ σ y = true)) :=
    ⟨fun h x y hxy => by simpa using h (e.symm x) (e.symm y) ((hadj _ _).mpr (by simpa using hxy)),
     fun h u v huv => h (e u) (e v) ((hadj u v).mp huv)⟩
  have hcard : #(Finset.univ.filter fun v : V => (σ ∘ e) v = true) =
      #(Finset.univ.filter fun w : W => σ w = true) :=
    Finset.card_nbij e (fun v hv => by simpa using hv) (fun _ _ _ _ h => e.injective h)
      (fun w hw => ⟨e.symm w, by simpa using hw, by simp⟩)
  simp only [hcWeight, hind, hcard]

/-- `hcZ` is invariant under graph isomorphism. -/
theorem hcZ_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ u v, H.Adj u v ↔ H'.Adj (e u) (e v)) (lam : ℝ) :
    hcZ H lam = hcZ H' lam := by
  let eF : (V → Bool) ≃ (W → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  exact Fintype.sum_equiv eF (hcWeight H lam) (hcWeight H' lam) fun σ => by
    have hcomp : σ = (eF σ) ∘ e := funext fun v => by simp [eF]
    conv_lhs => rw [hcomp]
    exact hcWeight_of_iso e hadj lam (eF σ)

/-- `hcPMF` is equivariant under graph isomorphism. -/
theorem hcPMF_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ u v, H.Adj u v ↔ H'.Adj (e u) (e v)) (lam : ℝ) (σ : W → Bool) :
    hcPMF H lam (σ ∘ e) = hcPMF H' lam σ := by
  simp only [hcPMF, hcWeight_of_iso e hadj, hcZ_of_iso e hadj]

/-- `hcOccProb` is invariant under graph isomorphism. -/
theorem hcOccProb_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ u v, H.Adj u v ↔ H'.Adj (e u) (e v)) (lam : ℝ) (v : V) :
    hcOccProb H lam v = hcOccProb H' lam (e v) := by
  simp only [hcOccProb, marginal1, Finset.sum_filter]
  let eF : (V → Bool) ≃ (W → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  exact Fintype.sum_equiv eF _ _ fun σ => by
    have hcomp : σ = (eF σ) ∘ e := funext fun u => by simp [eF]
    have hval : (eF σ) (e v) = σ v := by simp [eF]
    conv_lhs => rw [hcomp]
    simp only [Function.comp_apply, hcPMF_of_iso e hadj]

/-- `hcMsg` is invariant under graph isomorphism. -/
theorem hcMsg_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (e : V ≃ W)
    (hadj : ∀ u v, H.Adj u v ↔ H'.Adj (e u) (e v)) (lam : ℝ) (u v : V) :
    hcMsg H lam u v = hcMsg H' lam (e u) (e v) := by
  simp only [hcMsg, hcOccProb_of_iso e hadj]

/-- Lower bound on the probability that all vertices in `S : Finset V` are vacant:
`(1 + λ)^{-|S|} ≤ μ_H(σ_S = 0)`. -/
theorem hcPMF_vacant_set_ge {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) :
    1 / (1 + lam) ^ S.card ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => ∀ v ∈ S, σ v = false), hcPMF H lam σ := by
  classical
  have h1lam : 0 < 1 + lam := by linarith
  have hstep : ∀ (T : Finset V) (u : V),
      (∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => ∀ v ∈ T, σ v = false), hcWeight H lam σ) ≤
        (1 + lam) * ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => ∀ v ∈ insert u T, σ v = false),
          hcWeight H lam σ := by
    intro T u
    set A := Finset.univ.filter (fun σ : V → Bool => ∀ v ∈ T, σ v = false)
    set A0 := A.filter (fun σ : V → Bool => σ u = false)
    set A1 := A.filter (fun σ : V → Bool => σ u = true)
    have hsplit : ∑ σ ∈ A, hcWeight H lam σ =
        (∑ σ ∈ A0, hcWeight H lam σ) + ∑ σ ∈ A1, hcWeight H lam σ := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun σ : V → Bool => σ u = false)]
      congr 1; exact Finset.sum_congr (by ext σ; simp [A1]) fun _ _ => rfl
    have hA0 : A0 = Finset.univ.filter (fun σ : V → Bool => ∀ v ∈ insert u T, σ v = false) := by
      ext σ; simp [A0, A, and_comm]
    let flip : (V → Bool) → (V → Bool) := fun σ => Function.update σ u false
    have hinj : Set.InjOn flip (A1 : Set (V → Bool)) := fun σ₁ h₁ σ₂ h₂ heq => by
      funext x; by_cases hx : x = u
      · rw [hx, (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2,
          (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2]
      · simpa [flip, hx] using congrFun heq x
    have hsub : A1.image flip ⊆ A0 := fun τ hτ => by
      rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
      rcases Finset.mem_filter.mp hσ with ⟨hA, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩,
        by simp [flip]⟩
      by_cases hvu : v = u
      · simp [flip, hvu]
      · simpa [flip, hvu] using (Finset.mem_filter.mp hA).2 v hv
    have hterm : ∀ σ ∈ A1, hcWeight H lam σ ≤ lam * hcWeight H lam (flip σ) := fun σ hσ => by
      have hut : σ u = true := (Finset.mem_filter.mp hσ).2
      simp only [hcWeight]
      split_ifs with hind hind'
      · have hEq : Finset.univ.filter (fun v : V => σ v = true) =
            insert u (Finset.univ.filter fun v : V => flip σ v = true) := by
          ext v; by_cases hv : v = u <;> simp [flip, hv, hut]
        have hnot : u ∉ Finset.univ.filter (fun v : V => flip σ v = true) := by simp [flip]
        rw [hEq, Finset.card_insert_of_notMem hnot, pow_succ, mul_comm]
      · exfalso; apply hind'; intro x y hxy h
        by_cases hx : x = u <;> by_cases hy : y = u
        · simp [flip, hx] at h
        · simp [flip, hx] at h
        · simp [flip, hy] at h
        · simp only [flip, Function.update_of_ne hx, Function.update_of_ne hy] at h
          exact hind x y hxy h
      · exact mul_nonneg hlam (pow_nonneg hlam _)
      · simp
    have h1 : ∑ σ ∈ A1, hcWeight H lam σ ≤ lam * ∑ σ ∈ A0, hcWeight H lam σ := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_image hinj]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => hcWeight_nonneg H hlam _) hlam
    rw [hsplit, ← hA0]; linarith
  have hind : hcZ H lam ≤ (1 + lam) ^ S.card *
      ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => ∀ v ∈ S, σ v = false), hcWeight H lam σ := by
    induction S using Finset.induction with
    | empty => simp [hcZ]
    | @insert u T hu ih =>
      rw [Finset.card_insert_of_notMem hu, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hstep T u) (pow_nonneg h1lam.le _))
  simp only [hcPMF, ← Finset.sum_div]
  rw [div_le_div_iff₀ (pow_pos h1lam _) (hcZ_pos H hlam), one_mul, mul_comm]; exact hind

/-- Upper bound `p_{v,H} ≤ λ / (1 + λ)` (equivalently `(1 + λ)^{-1} ≤ 1 - p_{v,H}`). -/
theorem hcOccProb_le {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) (v : V) : hcOccProb H lam v ≤ lam / (1 + lam) := by
  have h1lam : 0 < 1 + lam := by linarith
  have hvac := hcPMF_vacant_set_ge H hlam {v}
  simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hvac
  have hsum : marginal1 (hcPMF H lam) v true + marginal1 (hcPMF H lam) v false = 1 := by
    have hfib : (∑ a : Bool, marginal1 (hcPMF H lam) v a) = 1 := by
      simp only [marginal1]
      rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : V → Bool => σ v) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), (isSpinPMF_hcPMF H hlam).2]
    rwa [Fintype.sum_bool] at hfib
  have hvac' : 1 / (1 + lam) ≤ marginal1 (hcPMF H lam) v false := hvac
  rw [hcOccProb, show lam / (1 + lam) = 1 - 1 / (1 + lam) by field_simp [h1lam.ne']; ring]
  linarith

/-- Deleting vertex `a`: the hardcore PMF on `H - a` equals `μ_H(· | σ_a = 0)` and relates
`p_{a,H}` and `p_{b,H}` (`b ∈ N(a)`) to `A = μ_{H-a}(σ_{N(a)} = 0)` and `r = p_{b, H-a}`. -/
theorem hc_delete_vertex_identities {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) (a : V) :
    open scoped Classical in
    let Ha := H.induce {v : V | v ≠ a}
    let A := ∑ σ ∈ Finset.univ.filter (fun σ : {v : V // v ≠ a} → Bool =>
        ∀ w : {v : V // v ≠ a}, H.Adj a w.1 → σ w = false), hcPMF Ha lam σ
    (hcZ H lam = hcZ Ha lam * (1 + lam * A)) ∧
    (∀ σ : {v : V // v ≠ a} → Bool,
      hcPMF H lam (fun v => if h : v = a then false else σ ⟨v, h⟩) =
        hcPMF Ha lam σ / (1 + lam * A)) ∧
    (hcOccProb H lam a = lam * A / (1 + lam * A)) ∧
    (∀ (b : V) (hab : H.Adj a b),
      hcOccProb H lam b = hcOccProb Ha lam ⟨b, (H.ne_of_adj hab).symm⟩ / (1 + lam * A)) ∧
    (∀ (b : V) (hab : H.Adj a b),
      hcMsg H lam b a = hcOccProb Ha lam ⟨b, (H.ne_of_adj hab).symm⟩) ∧
    (∀ (b : V) (hab : H.Adj a b),
      hcMsg H lam a b =
        lam * A / (1 + lam * A - hcOccProb Ha lam ⟨b, (H.ne_of_adj hab).symm⟩)) := by
  classical
  intro Ha A
  let ext (c : Bool) (σ : {v : V // v ≠ a} → Bool) : V → Bool :=
    fun v => if h : v = a then c else σ ⟨v, h⟩
  have hZa : 0 < hcZ Ha lam := hcZ_pos Ha hlam.le
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun σ _ => (isSpinPMF_hcPMF Ha hlam.le).1 σ
  have h1lamA : 0 < 1 + lam * A := by positivity
  have hw0 : ∀ σ : {v : V // v ≠ a} → Bool, hcWeight H lam (ext false σ) = hcWeight Ha lam σ := by
    intro σ
    have hind : (∀ u v, H.Adj u v → ¬ (ext false σ u = true ∧ ext false σ v = true)) ↔
        (∀ x y : {v : V // v ≠ a}, Ha.Adj x y → ¬ (σ x = true ∧ σ y = true)) := by
      constructor
      · intro h x y hxy hc; exact h x.1 y.1 hxy ⟨by simp [ext, x.2, hc.1],
          by simp [ext, y.2, hc.2]⟩
      · intro h u v huv ⟨hu, hv⟩
        have hua : u ≠ a := fun h' => by simp [ext, h'] at hu
        have hva : v ≠ a := fun h' => by simp [ext, h'] at hv
        exact h ⟨u, hua⟩ ⟨v, hva⟩ huv ⟨by simpa [ext, hua] using hu, by simpa [ext, hva] using hv⟩
    have hcard : #(Finset.univ.filter fun v : V => ext false σ v = true) =
        #(Finset.univ.filter fun x : {v : V // v ≠ a} => σ x = true) :=
      (Finset.card_nbij Subtype.val
        (fun x hx => by
          have hx' : σ x = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [ext, x.2, hx']⟩))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => by
          have hv' : ext false σ v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          have hva : v ≠ a := fun h => by simp [ext, h] at hv'
          exact ⟨⟨v, hva⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [ext, hva] using hv'⟩), rfl⟩)).symm
    simp only [hcWeight]
    by_cases hI : ∀ x y : ↑{v : V | v ≠ a}, Ha.Adj x y → ¬ (σ x = true ∧ σ y = true)
    · have hI' := hind.mpr hI
      split_ifs
      convert congrArg (lam ^ ·) hcard
    · have hI' : ¬ ∀ u v, H.Adj u v → ¬ (ext false σ u = true ∧ ext false σ v = true) :=
        fun h => hI (hind.mp h)
      split_ifs; rfl
  have hw1 : ∀ σ : {v : V // v ≠ a} → Bool,
      hcWeight H lam (ext true σ) =
        if ∀ w : {v : V // v ≠ a}, H.Adj a w.1 → σ w = false then lam * hcWeight Ha lam σ
        else 0 := by
    intro σ
    split_ifs with hN
    · have hind : (∀ u v, H.Adj u v → ¬ (ext true σ u = true ∧ ext true σ v = true)) ↔
          (∀ x y : {v : V // v ≠ a}, Ha.Adj x y → ¬ (σ x = true ∧ σ y = true)) := by
        constructor
        · intro h x y hxy hc; exact h x.1 y.1 hxy ⟨by simp [ext, x.2, hc.1],
            by simp [ext, y.2, hc.2]⟩
        · intro h u v huv ⟨hu, hv⟩
          by_cases hua : u = a
          · subst hua; have hva : v ≠ u := (H.ne_of_adj huv).symm
            have := hN ⟨v, hva⟩ huv; simp [ext, hva, this] at hv
          · by_cases hva : v = a
            · subst hva; have := hN ⟨u, hua⟩ huv.symm; simp [ext, hua, this] at hu
            · exact h ⟨u, hua⟩ ⟨v, hva⟩ huv ⟨by simpa [ext, hua] using hu,
                by simpa [ext, hva] using hv⟩
      have hcard : #(Finset.univ.filter fun v : V => ext true σ v = true) =
          #(Finset.univ.filter fun x : {v : V // v ≠ a} => σ x = true) + 1 := by
        have hEq : Finset.univ.filter (fun v : V => ext true σ v = true) =
            insert a ((Finset.univ.filter fun x : {v : V // v ≠ a} => σ x = true).image
              Subtype.val) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          by_cases hva : v = a
          · subst hva; simp [ext]
          · simp only [ext, hva, ↓reduceDIte, false_or]
            exact ⟨fun h => ⟨⟨v, hva⟩, h, rfl⟩, fun ⟨x, hx, hxv⟩ => hxv ▸ hx⟩
        have hnot : a ∉ (Finset.univ.filter fun x : {v : V // v ≠ a} => σ x = true).image
            Subtype.val := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro x _ hxa; exact x.2 hxa
        rw [hEq, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ Subtype.val_injective]
      simp only [hcWeight]
      by_cases hI : ∀ x y : ↑{v : V | v ≠ a}, Ha.Adj x y → ¬ (σ x = true ∧ σ y = true)
      · have hI' := hind.mpr hI
        split_ifs
        rw [hcard, pow_succ, mul_comm]; convert rfl
      · have hI' : ¬ ∀ u v, H.Adj u v → ¬ (ext true σ u = true ∧ ext true σ v = true) :=
          fun h => hI (hind.mp h)
        split_ifs; rw [mul_zero]
    · push Not at hN; rcases hN with ⟨w, haw, hwt⟩
      have hnot : ¬ ∀ u v, H.Adj u v → ¬ (ext true σ u = true ∧ ext true σ v = true) := fun h =>
        h a w.1 haw ⟨by simp [ext], by simpa [ext, w.2] using hwt⟩
      simp only [hcWeight]
      split_ifs; rfl
  let eSplit : (V → Bool) ≃ Bool × ({v : V // v ≠ a} → Bool) :=
    ⟨fun τ => (τ a, fun x => τ x.1), fun p => ext p.1 p.2,
     fun τ => funext fun v => by by_cases h : v = a <;> simp [ext, h],
     fun ⟨c, σ⟩ => Prod.ext (by simp [ext]) (funext fun x => by simp [ext, x.2])⟩
  have hsum_false : (∑ τ ∈ Finset.univ.filter (fun τ : V → Bool => τ a = false), hcWeight H lam τ) =
      hcZ Ha lam := by
    rw [Finset.sum_filter, Fintype.sum_equiv eSplit _ (fun p => if p.1 = false then
      hcWeight H lam (ext p.1 p.2) else 0) (fun τ => by
        have h1 : ext (τ a) (fun x : {v : V // v ≠ a} => τ x.1) = τ := eSplit.left_inv τ
        simp [eSplit, h1]), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_add, hw0, hcZ]
    convert rfl
  have hsum_true : (∑ τ ∈ Finset.univ.filter (fun τ : V → Bool => τ a = true), hcWeight H lam τ) =
      lam * A * hcZ Ha lam := by
    rw [Finset.sum_filter, Fintype.sum_equiv eSplit _ (fun p => if p.1 = true then
      hcWeight H lam (ext p.1 p.2) else 0) (fun τ => by
        have h1 : ext (τ a) (fun x : {v : V // v ≠ a} => τ x.1) = τ := eSplit.left_inv τ
        simp [eSplit, h1]), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, hw1,
      ← Finset.sum_filter, ← Finset.mul_sum]
    have hA_eq : A * hcZ Ha lam = ∑ σ ∈ Finset.univ.filter (fun σ : {v : V // v ≠ a} → Bool =>
        ∀ w : {v : V // v ≠ a}, H.Adj a w.1 → σ w = false), hcWeight Ha lam σ := by
      simp only [A, hcPMF, ← Finset.sum_div, div_mul_cancel₀ _ hZa.ne']
    rw [mul_assoc, hA_eq]
  have hZeq : hcZ H lam = hcZ Ha lam * (1 + lam * A) := by
    rw [hcZ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : V → Bool => τ a = false)]
    have hT : Finset.univ.filter (fun τ : V → Bool => ¬ (τ a = false)) =
        Finset.univ.filter (fun τ : V → Bool => τ a = true) := by ext τ; simp
    rw [hT, hsum_false, hsum_true]; ring
  have hpa : hcOccProb H lam a = lam * A / (1 + lam * A) := by
    simp only [hcOccProb, marginal1, hcPMF, ← Finset.sum_div, hsum_true, hZeq]
    field_simp [hZa.ne', h1lamA.ne']
  have hpb : ∀ (b : V) (hab : H.Adj a b),
      hcOccProb H lam b = hcOccProb Ha lam ⟨b, (H.ne_of_adj hab).symm⟩ / (1 + lam * A) := by
    intro b hab
    have hba : b ≠ a := (H.ne_of_adj hab).symm
    have hsum_b : (∑ τ ∈ Finset.univ.filter (fun τ : V → Bool => τ b = true), hcWeight H lam τ) =
        ∑ σ ∈ Finset.univ.filter (fun σ : {v : V // v ≠ a} → Bool => σ ⟨b, hba⟩ = true),
          hcWeight Ha lam σ := by
      rw [Finset.sum_filter, Fintype.sum_equiv eSplit _ (fun p => if ext p.1 p.2 b = true then
        hcWeight H lam (ext p.1 p.2) else 0) (fun τ => by
          have h1 : ext (τ a) (fun x : {v : V // v ≠ a} => τ x.1) = τ := eSplit.left_inv τ
          simp [eSplit, h1]), Fintype.sum_prod_type, Fintype.sum_bool]
      have h0_part : (∑ σ : {v : V // v ≠ a} → Bool,
          if ext true σ b = true then hcWeight H lam (ext true σ) else 0) = 0 :=
        Finset.sum_eq_zero fun σ _ => by
          have hbe : ext true σ b = σ ⟨b, hba⟩ := by simp [ext, hba]
          rw [hbe, hw1]
          by_cases hsb : σ ⟨b, hba⟩ = true
          · have hnb : ¬ ∀ w : {v : V // v ≠ a}, H.Adj a w.1 → σ w = false := fun h => by
              have := h ⟨b, hba⟩ hab; simp [hsb] at this
            simp only [hsb, ↓reduceIte]
            split_ifs; rfl
          · simp [hsb]
      rw [h0_part, zero_add, Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ => by simp [ext, hba, hw0]
    simp only [hcOccProb, marginal1, hcPMF, ← Finset.sum_div, hsum_b, hZeq, div_div]
    convert rfl
  refine ⟨hZeq, fun σ => ?_, hpa, hpb, fun b hab => ?_, fun b hab => ?_⟩
  · change hcWeight H lam (ext false σ) / hcZ H lam = hcWeight Ha lam σ / hcZ Ha lam / (1 + lam * A)
    rw [hw0, hZeq, div_div]
  · rw [hcMsg, hpb b hab, hpa, show 1 - lam * A / (1 + lam * A) = 1 / (1 + lam * A) by
      field_simp [h1lamA.ne']; ring]
    field_simp [h1lamA.ne']
  · rw [hcMsg, hpa, hpb b hab]
    have hden_ne : 1 + lam * A - hcOccProb Ha lam ⟨b, (H.ne_of_adj hab).symm⟩ ≠ 0 := by
      have := hcOccProb_le Ha hlam.le ⟨b, (H.ne_of_adj hab).symm⟩
      have hlt : lam / (1 + lam) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith [mul_nonneg hlam.le hA_nn]
    field_simp [h1lamA.ne', hden_ne]

/-- Lower bound `λ / (1 + λ)^{deg_H(v) + 1} ≤ p_{v,H}`. -/
theorem hcOccProb_ge {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) (v : V) [DecidableRel H.Adj] :
    lam / (1 + lam) ^ ((H.neighborFinset v).card + 1) ≤ hcOccProb H lam v := by
  classical
  have h1lam : 0 < 1 + lam := by linarith
  have hdel := hc_delete_vertex_identities H hlam v
  set Ha := H.induce {w : V | w ≠ v}
  set S : Finset {w : V // w ≠ v} := Finset.univ.filter fun w => H.Adj v w.1
  have hScard : S.card = (H.neighborFinset v).card :=
    Finset.card_nbij Subtype.val (fun w hw => by
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => by
        have hvu : H.Adj v u := (H.mem_neighborFinset v u).mp (Finset.mem_coe.mp hu)
        exact ⟨⟨u, (H.ne_of_adj hvu).symm⟩, by simp [S, hvu], rfl⟩)
  set A := ∑ σ ∈ Finset.univ.filter (fun σ : {w : V // w ≠ v} → Bool =>
      ∀ w : {w : V // w ≠ v}, H.Adj v w.1 → σ w = false), hcPMF Ha lam σ
  have hA_ge : 1 / (1 + lam) ^ (H.neighborFinset v).card ≤ A := by
    rw [← hScard]
    exact (hcPMF_vacant_set_ge Ha hlam.le S).trans_eq (Finset.sum_congr (by ext σ; simp [S])
      fun _ _ => rfl)
  have hA_le : A ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ =>
      (isSpinPMF_hcPMF Ha hlam.le).1 σ).trans_eq (isSpinPMF_hcPMF Ha hlam.le).2
  have hpa_eq : hcOccProb H lam v = lam * A / (1 + lam * A) := by convert hdel.2.2.1
  rw [hpa_eq]
  have h1lamA : 0 < 1 + lam * A := by
    have : 0 ≤ A := le_trans (by positivity) hA_ge; positivity
  rw [div_le_div_iff₀ (pow_pos h1lam _) h1lamA]
  have h1 : lam * (1 + lam * A) ≤ lam * (1 + lam) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hlam.le
  have h2 : lam * (1 + lam) ≤ lam * A * (1 + lam) ^ ((H.neighborFinset v).card + 1) := by
    have hmul : (1 : ℝ) ≤ A * (1 + lam) ^ (H.neighborFinset v).card := by
      have := mul_le_mul_of_nonneg_right hA_ge (pow_nonneg h1lam.le (H.neighborFinset v).card)
      rwa [one_div_mul_cancel (pow_ne_zero _ h1lam.ne')] at this
    calc lam * (1 + lam) = lam * (1 + lam) * 1 := (mul_one _).symm
      _ ≤ lam * (1 + lam) * (A * (1 + lam) ^ (H.neighborFinset v).card) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = lam * A * (1 + lam) ^ ((H.neighborFinset v).card + 1) := by rw [pow_succ]; ring
  linarith

/-- On any graph `H` of max degree `≤ d` (`1 ≤ d`), every edge message `m_{u → v, H}` lies in
`ℐ_λ = [λ(1 + λ)^{-d}, λ/(1 + λ)]`. -/
theorem hcMsg_mem_interval {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ w : V, (H.neighborFinset w).card ≤ d)
    {lam : ℝ} (hlam : 0 < lam) {u v : V} (huv : H.Adj u v) :
    hcMsg H lam u v ∈ hcMsgInterval d lam := by
  classical
  have h1lam : 1 ≤ 1 + lam := by linarith
  have hdel := hc_delete_vertex_identities H hlam v
  have hmsg : hcMsg H lam u v = hcOccProb (H.induce {w : V | w ≠ v}) lam
      ⟨u, H.ne_of_adj huv⟩ := hdel.2.2.2.2.1 u huv.symm
  rw [hmsg]
  refine ⟨?_, hcOccProb_le _ hlam.le _⟩
  set Hv := H.induce {w : V | w ≠ v}
  have hdeg_u : (Hv.neighborFinset ⟨u, H.ne_of_adj huv⟩).card + 1 ≤ d := by
    have hsub : (Hv.neighborFinset ⟨u, H.ne_of_adj huv⟩).image Subtype.val ⊆
        (H.neighborFinset u).erase v := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      exact Finset.mem_erase.mpr ⟨x.2,
        (H.mem_neighborFinset u x.1).mpr ((Hv.mem_neighborFinset _ _).mp hx)⟩
    have hcard := (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans_le
      (Finset.card_le_card hsub)
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset u v).mpr huv)] at hcard
    have hpos : 1 ≤ (H.neighborFinset u).card :=
      Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr huv⟩
    have := hdeg u; omega
  exact (div_le_div_of_nonneg_left hlam.le (pow_pos (by linarith) _)
    (pow_le_pow_right₀ h1lam hdeg_u)).trans (hcOccProb_ge Hv hlam _)

/-- For nonadjacent `a ≠ a'` with `deg(a') ≤ d`,
`λ / (1 + λ)^{d + 2} ≤ μ_H(σ_a = 0, σ_{a'} = 1)`. -/
theorem hcPMF_vacant_occ_ge {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} {lam : ℝ} (hlam : 0 < lam) {a a' : V} (hne : a ≠ a')
    (hdeg : (H.neighborFinset a').card ≤ d) :
    lam / (1 + lam) ^ (d + 2) ≤ marginal2 (hcPMF H lam) a a' false true := by
  classical
  have h1lam : 1 ≤ 1 + lam := by linarith
  have hdel := hc_delete_vertex_identities H hlam a
  set Ha := H.induce {w : V | w ≠ a}
  set A := ∑ σ ∈ Finset.univ.filter (fun σ : {w : V // w ≠ a} → Bool =>
      ∀ w : {w : V // w ≠ a}, H.Adj a w.1 → σ w = false), hcPMF Ha lam σ
  have hA_le : A ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ =>
      (isSpinPMF_hcPMF Ha hlam.le).1 σ).trans_eq (isSpinPMF_hcPMF Ha hlam.le).2
  have h1lamA : 0 < 1 + lam * A := by
    have : 0 ≤ A := Finset.sum_nonneg fun σ _ => (isSpinPMF_hcPMF Ha hlam.le).1 σ; positivity
  let eSplit : (V → Bool) ≃ Bool × ({v : V // v ≠ a} → Bool) :=
    ⟨fun τ => (τ a, fun x => τ x.1), fun p v => if h : v = a then p.1 else p.2 ⟨v, h⟩,
     fun τ => funext fun v => by by_cases h : v = a <;> simp [h],
     fun ⟨c, σ⟩ => Prod.ext (by simp) (funext fun x => by simp [x.2])⟩
  have hm2 : marginal2 (hcPMF H lam) a a' false true =
      hcOccProb Ha lam ⟨a', hne.symm⟩ / (1 + lam * A) := by
    rw [marginal2, Finset.sum_filter, Fintype.sum_equiv eSplit _ (fun p =>
      if p.1 = false ∧ (if h : a' = a then p.1 else p.2 ⟨a', h⟩) = true then
        hcPMF H lam (fun v => if h : v = a then p.1 else p.2 ⟨v, h⟩) else 0)
      (fun τ => by
        have h1 : (fun v => if h : v = a then τ a else τ v) = τ := eSplit.left_inv τ
        simp only [eSplit, Equiv.coe_fn_mk, hne.symm, ↓reduceDIte]
        rw [h1]), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add,
      true_and, hne.symm, ↓reduceDIte, hdel.2.1, ← Finset.sum_filter, ← Finset.sum_div]
    rw [hcOccProb, marginal1]; convert rfl
  rw [hm2]
  have hdeg' : (Ha.neighborFinset ⟨a', hne.symm⟩).card ≤ d := by
    have hsub : (Ha.neighborFinset ⟨a', hne.symm⟩).image Subtype.val ⊆ H.neighborFinset a' := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      exact (H.mem_neighborFinset a' x.1).mpr ((Ha.mem_neighborFinset _ _).mp hx)
    exact ((Finset.card_image_of_injective _ Subtype.val_injective).symm.trans_le
      (Finset.card_le_card hsub)).trans hdeg
  have hpa' : lam / (1 + lam) ^ (d + 1) ≤ hcOccProb Ha lam ⟨a', hne.symm⟩ :=
    (div_le_div_of_nonneg_left hlam.le (pow_pos (by linarith) _)
      (pow_le_pow_right₀ h1lam (Nat.add_le_add_right hdeg' 1))).trans (hcOccProb_ge Ha hlam _)
  have hpa'_nn : 0 ≤ hcOccProb Ha lam ⟨a', hne.symm⟩ :=
    Finset.sum_nonneg fun σ _ => (isSpinPMF_hcPMF Ha hlam.le).1 σ
  have hden : 1 + lam * A ≤ 1 + lam := by nlinarith
  calc lam / (1 + lam) ^ (d + 2)
      = (lam / (1 + lam) ^ (d + 1)) / (1 + lam) := by rw [pow_succ, div_div]
    _ ≤ hcOccProb Ha lam ⟨a', hne.symm⟩ / (1 + lam * A) :=
        div_le_div₀ hpa'_nn hpa' h1lamA hden

end HardcoreFiniteGraph

/-! ### 2. `rrgMeasure` Averages, Switching Variance `O(n)`, and Concentration -/

section RRGConcentration

/-- The finite set `𝒢_{n,d}` of simple `d`-regular graphs on `Fin n`. -/
@[expose] noncomputable def regGraphs (d n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  open scoped Classical in
  Finset.univ.filter (· ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))

/-- Membership in `regGraphs d n` coincides with `SimpleGraph.prescribedDegreeSet`. -/
@[simp]
theorem mem_regGraphs {d n : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ regGraphs d n ↔ G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d) := by
  classical simp [regGraphs]

/-- Eventually along `admissibleFilter d` (`d ≥ 3`), `regGraphs d n` is nonempty. -/
theorem eventually_regGraphs_nonempty {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n in admissibleFilter d, (regGraphs d n).Nonempty := by
  filter_upwards [eventually_isProbabilityMeasure_rrgMeasure hd] with n hprob
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hset : SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d) = ∅ := by
    ext G; simp only [Set.mem_empty_iff_false, iff_false]
    intro hG; exact Finset.notMem_empty G (hempty ▸ mem_regGraphs.mpr hG)
  have h0 : rrgMeasure d n Set.univ = 0 := by
    rw [rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def, hset,
      ProbabilityTheory.uniformOn_empty_meas]; simp
  exact one_ne_zero (hprob.measure_univ.symm.trans h0)

/-- Expectation under `rrgMeasure d n` is the uniform average over `regGraphs d n`. -/
theorem integral_rrgMeasure_eq_avg {d n : ℕ} (hne : (regGraphs d n).Nonempty)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂rrgMeasure d n = (1 / (#(regGraphs d n) : ℝ)) * ∑ G ∈ regGraphs d n, f G := by
  classical
  have hcoe : ((regGraphs d n : Finset (SimpleGraph (Fin n))) : Set (SimpleGraph (Fin n))) =
      SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d) := by ext G; simp
  have hprob : IsProbabilityMeasure (rrgMeasure d n) :=
    SimpleGraph.isProbabilityMeasure_uniformPrescribedDegreeMeasure
      (hcoe ▸ Finset.coe_nonempty.mpr hne)
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ G : SimpleGraph (Fin n),
      (rrgMeasure d n).real {G} = if G ∈ regGraphs d n then 1 / (#(regGraphs d n) : ℝ) else 0 := by
    intro G
    rw [measureReal_def, rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def, ← hcoe,
      ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply (Finset.measurableSet _),
      Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hG : G ∈ regGraphs d n
    · have hinter : (regGraphs d n : Set (SimpleGraph (Fin n))) ∩ {G} = {G} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hG)
      rw [hinter, Measure.count_singleton, ENNReal.toReal_one, mul_one, one_div]
      simp [hG]
    · have hinter : (regGraphs d n : Set (SimpleGraph (Fin n))) ∩ {G} = ∅ :=
        Set.inter_singleton_eq_empty.mpr hG
      rw [hinter, measure_empty, ENNReal.toReal_zero, mul_zero]
      simp [hG]
  simp_rw [hsing, smul_eq_mul, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum]

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ r =>
      have htele : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ t iht =>
          cases t with
          | zero => norm_num
          | succ s =>
            have hI : Finset.Icc 1 (s + 2) = insert (s + 2) (Finset.Icc 1 (s + 1)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp)]
            have ih' := iht (by omega)
            have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
            have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
            have hstep : (1 : ℝ) / ((s + 2 : ℕ) : ℝ) ^ 2 ≤
                1 / ((s + 1 : ℕ) : ℝ) - 1 / ((s + 2 : ℕ) : ℝ) := by
              push_cast
              rw [show 1 / ((s : ℝ) + 1) - 1 / ((s : ℝ) + 2) =
                1 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) by field_simp [hs1.ne', hs2.ne']; ring]
              exact div_le_div_of_nonneg_left zero_le_one (mul_pos hs1 hs2) (by nlinarith)
            linarith
      have hpos : (0 : ℝ) ≤ 1 / ((r + 2 : ℕ) : ℝ) := by positivity
      exact (htele (r + 2) (by omega)).trans (by linarith)

/-- **Switching variance bound `Var_{𝒢_{n,d}}(log Z_G(λ)) ≤ C * n`**: follows directly from
`regular_logz_concentration_hardcore` and `simplicity_prob_lower`. -/
theorem var_log_hcZ_le {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ᶠ n in admissibleFilter d,
      ∫ G, (Real.log (hcZ G lam) - ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d n) ^ 2
        ∂rrgMeasure d n ≤ C * (n : ℝ) := by
  obtain ⟨c_simp, hc_simp_pos, hsimp_ev⟩ := simplicity_prob_lower hd
  set c_exp : ℝ := 1 / (2 * (d : ℝ) * (2 * Real.log (1 + lam)) ^ 2)
  have hlog_pos : 0 < Real.log (1 + lam) := Real.log_pos (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc_exp_pos : 0 < c_exp := by positivity
  refine ⟨(2 / c_simp) * (1 + 32 / c_exp ^ 2), by positivity, ?_⟩
  rw [admissibleFilter, Filter.eventually_inf_principal]
  filter_upwards [hsimp_ev, Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩] with n hsimp hn hadm
  have hcm_prob : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
  have hsimp_lb : c_simp ≤ (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ} := hsimp hadm
  have hsimp_pos : 0 < (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ} :=
    lt_of_lt_of_le hc_simp_pos hsimp_lb
  have hsimp_ne : cmMeasure d n {σ | SimpleGraph.IsSimplePairing σ} ≠ 0 := fun h0 => by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hsimp_pos; exact lt_irrefl 0 hsimp_pos
  have hcond_prob : IsProbabilityMeasure ((cmMeasure d n)[|{σ | SimpleGraph.IsSimplePairing σ}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hsimp_ne
  have hrrg_prob : IsProbabilityMeasure (rrgMeasure d n) := by
    rw [← map_cond_isSimplePairing_cmMeasure d n]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      hcond_prob
  let X : RegPairing d n → ℝ := fun g => Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re
  set μCM : ℝ := ∫ τ, X τ ∂cmMeasure d n
  set μG : ℝ := ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d n
  have hvar_le : ∫ G, (Real.log (hcZ G lam) - μG) ^ 2 ∂rrgMeasure d n ≤
      ∫ G, (Real.log (hcZ G lam) - μCM) ^ 2 ∂rrgMeasure d n := by
    have hzero : ∫ G, (Real.log (hcZ G lam) - μG) ∂rrgMeasure d n = 0 := by
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_smul, sub_self]
    have hid : ∫ G, (Real.log (hcZ G lam) - μCM) ^ 2 ∂rrgMeasure d n =
        (∫ G, (Real.log (hcZ G lam) - μG) ^ 2 ∂rrgMeasure d n) + (μG - μCM) ^ 2 := by
      have hpt : ∀ G : SimpleGraph (Fin n), (Real.log (hcZ G lam) - μCM) ^ 2 =
          ((Real.log (hcZ G lam) - μG) ^ 2 + 2 * (μG - μCM) * (Real.log (hcZ G lam) - μG)) +
            (μG - μCM) ^ 2 := fun _ => by ring
      simp_rw [hpt]
      rw [integral_add (Integrable.of_finite) (integrable_const _),
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hzero, mul_zero,
        add_zero, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    linarith [sq_nonneg (μG - μCM)]
  have htail : ∀ u : ℝ, 0 ≤ u →
      (rrgMeasure d n).real {G | u ≤ |Real.log (hcZ G lam) - μCM|} ≤
        (2 / c_simp) * Real.exp (-c_exp * u ^ 2 / (n : ℝ)) := by
    intro u hu
    rw [← map_cond_isSimplePairing_cmMeasure d n, measureReal_def,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    have hsub : {σ : RegPairing d n | SimpleGraph.IsSimplePairing σ} ∩
        SimpleGraph.pairingToSimpleGraph ⁻¹' {G | u ≤ |Real.log (hcZ G lam) - μCM|} ⊆
        {σ : RegPairing d n | u ≤ |X σ - μCM|} := by
      intro σ ⟨hsp, hmem⟩
      simpa only [Set.mem_ofPred_eq, Set.mem_preimage, X,
        hardcorePartitionFnPairing_eq_of_isSimplePairing hsp,
        ← hcZ_eq_hardcorePartitionFn_re] using hmem
    have hmeas_le : (cmMeasure d n ({σ | SimpleGraph.IsSimplePairing σ} ∩
          SimpleGraph.pairingToSimpleGraph ⁻¹' {G | u ≤ |Real.log (hcZ G lam) - μCM|})).toReal ≤
        (cmMeasure d n).real {σ | u ≤ |X σ - μCM|} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hconc := regular_logz_concentration_hardcore (d := d) (n := n) (by omega) hn hlam hu
    have hconc' : (cmMeasure d n).real {σ | u ≤ |X σ - μCM|} ≤
        2 * Real.exp (-c_exp * u ^ 2 / (n : ℝ)) := by
      simpa only [X, μCM, c_exp, show -(1 / (2 * (d : ℝ) * (2 * Real.log (1 + lam)) ^ 2)) *
        u ^ 2 / (n : ℝ) = -u ^ 2 / (2 * (n : ℝ) * (d : ℝ) * (2 * Real.log (1 + lam)) ^ 2) by ring]
        using hconc
    have hinv_le : ((cmMeasure d n {σ | SimpleGraph.IsSimplePairing σ}).toReal)⁻¹ ≤ c_simp⁻¹ :=
      inv_anti₀ hc_simp_pos hsimp_lb
    calc ((cmMeasure d n {σ | SimpleGraph.IsSimplePairing σ}).toReal)⁻¹ *
          (cmMeasure d n _).toReal
        ≤ c_simp⁻¹ * (2 * Real.exp (-c_exp * u ^ 2 / (n : ℝ))) :=
          mul_le_mul hinv_le (hmeas_le.trans hconc') ENNReal.toReal_nonneg
            (inv_nonneg.mpr hc_simp_pos.le)
      _ = (2 / c_simp) * Real.exp (-c_exp * u ^ 2 / (n : ℝ)) := by ring
  set s : ℝ := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ G : SimpleGraph (Fin n),
      |Real.log (hcZ G lam) - μCM| < ((M + 1 : ℕ) : ℝ) * s := by
    have hbdd : ∃ B : ℝ, ∀ G : SimpleGraph (Fin n), |Real.log (hcZ G lam) - μCM| ≤ B :=
      ⟨(n : ℝ) * Real.log (1 + lam) + |μCM|, fun G => by
        have h0 : 0 ≤ Real.log (hcZ G lam) := Real.log_nonneg (hcZ_ge_one G hlam.le)
        have h1 : Real.log (hcZ G lam) ≤ (n : ℝ) * Real.log (1 + lam) := by
          have := Real.log_le_log (hcZ_pos G hlam.le) (hcZ_le_pow G hlam.le)
          simpa [Real.log_pow] using this
        rw [abs_le]; constructor <;> linarith [neg_abs_le μCM, le_abs_self μCM]⟩
    rcases hbdd with ⟨B, hB⟩; obtain ⟨M, hM⟩ := exists_nat_gt (B / s)
    exact ⟨M, fun G => by
      have h1 : B < (M : ℝ) * s := (div_lt_iff₀ hs_pos).mp hM
      have h2 : (M : ℝ) * s < ((M + 1 : ℕ) : ℝ) * s := by push_cast; linarith
      linarith [hB G]⟩
  have hpt_le : ∀ G : SimpleGraph (Fin n), (Real.log (hcZ G lam) - μCM) ^ 2 ≤
      ∑ k ∈ Finset.range (M + 1), (((k + 1 : ℕ) : ℝ) * s) ^ 2 *
        if ((k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM|) then (1 : ℝ) else 0 := by
    intro G
    set k0 : ℕ := Nat.floor (|Real.log (hcZ G lam) - μCM| / s)
    have hk0_lt : k0 < M + 1 := by
      rw [Nat.floor_lt (div_nonneg (abs_nonneg _) hs_pos.le)]
      exact (div_lt_iff₀ hs_pos).mpr (hM G)
    have hk0_le : (k0 : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM| :=
      (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg (abs_nonneg _) hs_pos.le))
    have hk0_gt : |Real.log (hcZ G lam) - μCM| ≤ ((k0 + 1 : ℕ) : ℝ) * s := by
      have := (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one (|Real.log (hcZ G lam) - μCM| / s))
      push_cast; linarith
    have hsq : (Real.log (hcZ G lam) - μCM) ^ 2 ≤ (((k0 + 1 : ℕ) : ℝ) * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk0_gt 2
    exact hsq.trans (by
      simpa [hk0_le] using Finset.single_le_sum (f := fun k => (((k + 1 : ℕ) : ℝ) * s) ^ 2 *
        if ((k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM|) then (1 : ℝ) else 0)
        (fun k _ => mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))
        (Finset.mem_range.mpr hk0_lt))
  have hint_le : ∫ G, (Real.log (hcZ G lam) - μCM) ^ 2 ∂rrgMeasure d n ≤
      ∑ k ∈ Finset.range (M + 1), (((k + 1 : ℕ) : ℝ) * s) ^ 2 *
        (rrgMeasure d n).real {G | (k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM|} := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt_le).trans_eq ?_
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]; congr 1
    have hS : MeasurableSet {G : SimpleGraph (Fin n) |
        (k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM|} := MeasurableSet.of_discrete
    have h1 : (fun G : SimpleGraph (Fin n) =>
        if (k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM| then (1 : ℝ) else 0) =
        {G : SimpleGraph (Fin n) | (k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM|}.indicator
          (fun _ => (1 : ℝ)) := by ext G; simp [Set.indicator]
    rw [h1, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  have hsum_bd : ∑ k ∈ Finset.range (M + 1), (((k + 1 : ℕ) : ℝ) * s) ^ 2 *
      (rrgMeasure d n).real {G | (k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM|} ≤
      (2 / c_simp) * (1 + 32 / c_exp ^ 2) * (n : ℝ) := by
    have hterm_le : ∀ k ∈ Finset.range (M + 1), (((k + 1 : ℕ) : ℝ) * s) ^ 2 *
        (rrgMeasure d n).real {G | (k : ℝ) * s ≤ |Real.log (hcZ G lam) - μCM|} ≤
        (2 / c_simp) * (n : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c_exp * (k : ℝ) ^ 2)) := by
      intro k _
      have ht := htail ((k : ℝ) * s) (mul_nonneg (Nat.cast_nonneg _) hs_pos.le)
      have hexp_eq : -c_exp * ((k : ℝ) * s) ^ 2 / (n : ℝ) = -c_exp * (k : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      rw [hexp_eq] at ht
      have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      calc (((k + 1 : ℕ) : ℝ) * s) ^ 2 * _
          ≤ (((k + 1 : ℕ) : ℝ) * s) ^ 2 * ((2 / c_simp) * Real.exp (-c_exp * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left ht (sq_nonneg _)
        _ = (2 / c_simp) * (n : ℝ) *
              (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c_exp * (k : ℝ) ^ 2)) := by
            rw [mul_pow, hs2]; ring
    have hsplit : ∑ k ∈ Finset.range (M + 1),
        (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c_exp * (k : ℝ) ^ 2)) ≤ 1 + 32 / c_exp ^ 2 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, zero_pow two_ne_zero, mul_zero,
        Real.exp_zero, mul_one]
      have hpos_sum : ∑ k ∈ Finset.range M,
          ((((k + 1) + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c_exp * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.Icc 1 M, (16 / c_exp ^ 2) * (1 / (k : ℝ) ^ 2) := by
        have hIcc : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hxy⟩ => by omega⟩
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        refine Finset.sum_le_sum fun k _ => ?_
        set m : ℝ := ((k + 1 : ℕ) : ℝ)
        have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast (show 1 ≤ k + 1 by omega)
        have hexp_lb : c_exp ^ 2 * m ^ 4 / 4 ≤ Real.exp (c_exp * m ^ 2) := by
          have h1 := Real.add_one_le_exp (c_exp * m ^ 2 / 2)
          have h2 : (c_exp * m ^ 2 / 2) ^ 2 ≤ (Real.exp (c_exp * m ^ 2 / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          rw [← Real.exp_nat_mul] at h2
          convert h2 using 1 <;> ring
        have h4 : (((k + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * m ^ 2 := by
          have : (((k + 1) + 1 : ℕ) : ℝ) = m + 1 := by push_cast [m]; ring
          rw [this]; nlinarith
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
        calc (((k + 1) + 1 : ℕ) : ℝ) ^ 2 / Real.exp (c_exp * m ^ 2)
            ≤ (4 * m ^ 2) / (c_exp ^ 2 * m ^ 4 / 4) :=
              div_le_div₀ (by positivity) h4 (by positivity) hexp_lb
          _ = 16 / c_exp ^ 2 * (1 / m ^ 2) := by
              field_simp [hc_exp_pos.ne', (by linarith : m ≠ 0)]; ring
      rw [← Finset.mul_sum] at hpos_sum
      have h32 : 16 / c_exp ^ 2 * 2 = 32 / c_exp ^ 2 := by ring
      have h2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M)
        (by positivity : (0 : ℝ) ≤ 16 / c_exp ^ 2)
      linarith
    exact (Finset.sum_le_sum hterm_le).trans (by
      rw [← Finset.mul_sum]
      calc (2 / c_simp) * (n : ℝ) * _ ≤ (2 / c_simp) * (n : ℝ) * (1 + 32 / c_exp ^ 2) :=
            mul_le_mul_of_nonneg_left hsplit (by positivity)
        _ = (2 / c_simp) * (1 + 32 / c_exp ^ 2) * (n : ℝ) := by ring)
  exact hvar_le.trans (hint_le.trans hsum_bd)

/-- Convergence of the mean `n⁻¹ 𝔼[log Z_G(α)] → φ_d(α)` upgrades to `IsThermoRS` via the
switching variance bound `Var(log Z_G) = O(n)`. -/
theorem isThermoRS_of_mean_log_hcZ_tendsto {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2)
    (hmean : Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
      ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) :
    IsThermoRS (hardcoreKernel d) d α := by
  set lam : ℝ := (hardcoreFugacity d (α : ℂ)).re
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1αC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) - α ≠ 0 by linarith)
  have h2αC : (1 : ℂ) - 2 * (α : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - 2 * α ≠ 0 by linarith)
  obtain ⟨C, hC_pos, hvar_ev⟩ := var_log_hcZ_le hd hlam
  intro ε hε
  have hmean_ev := (Metric.tendsto_nhds.mp hmean) (ε / 2) (by positivity)
  have hlim : Tendsto (fun n : ℕ => 4 * C / (ε ^ 2 * (n : ℝ)))
      (admissibleFilter d) (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (4 * C / ε ^ 2) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (4 * C / ε ^ 2)
    have h1 := h0.mono_left (inf_le_left : admissibleFilter d ≤ Filter.atTop)
    exact h1.congr (fun n => by rw [div_div])
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  have hn_ev : ∀ᶠ n : ℕ in admissibleFilter d, 1 ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩)
  filter_upwards [hvar_ev, hmean_ev, eventually_regGraphs_nonempty hd,
    eventually_isProbabilityMeasure_rrgMeasure hd, hn_ev]
    with n hvar hme hne hprob hn
  have hmean_eq : (1 / (n : ℝ)) * ∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n =
      (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n := by
    congr 1
    exact integral_congr_ae (ae_of_all _ fun G => by
      dsimp only [lam]; rw [hcZ_eq_hardcoreZ_re G hα hα2])
  have hme' : |(1 / (n : ℝ)) * ∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n -
      (hardcorePhi d (α : ℂ)).re| < ε / 2 := by
    rwa [hmean_eq, ← Real.dist_eq]
  set μn : ℝ := ∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let B : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) |
    ¬ (0 < (canonicalPartitionFn (hardcoreKernel d) G (α : ℂ)).re ∧
      |Real.log (canonicalPartitionFn (hardcoreKernel d) G (α : ℂ)).re / (n : ℝ) -
        (hardcorePhi d (α : ℂ)).re| < ε)}
  let R : Set (SimpleGraph (Fin n)) := SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)
  have hsub : B ∩ R ⊆
      {G : SimpleGraph (Fin n) | (ε / 2 * (n : ℝ)) ^ 2 ≤ (Real.log (hcZ G lam) - μn) ^ 2} := by
    intro G ⟨hbad, hreg⟩
    have hZeq : (canonicalPartitionFn (hardcoreKernel d) G (α : ℂ)).re = hcZ G lam := by
      rw [← hardcoreZ_eq_canonical (by omega) hreg hαC h1αC h2αC, hcZ_eq_hardcoreZ_re G hα hα2]
    have hZpos : 0 < (canonicalPartitionFn (hardcoreKernel d) G (α : ℂ)).re :=
      hZeq.symm ▸ hcZ_pos G hlam.le
    have hge : ε ≤ |Real.log (hcZ G lam) / (n : ℝ) - (hardcorePhi d (α : ℂ)).re| := by
      by_contra hlt; push Not at hlt; exact hbad ⟨hZpos, hZeq.symm ▸ hlt⟩
    have htri : ε / 2 ≤ |Real.log (hcZ G lam) / (n : ℝ) - μn / (n : ℝ)| := by
      have h1 := abs_sub_le (Real.log (hcZ G lam) / (n : ℝ)) (μn / (n : ℝ))
        ((hardcorePhi d (α : ℂ)).re)
      rw [one_div_mul_eq_div] at hme'; linarith
    have hmul : ε / 2 * (n : ℝ) ≤ |Real.log (hcZ G lam) - μn| := by
      rw [← sub_div, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at htri; exact htri
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (Real.log (hcZ G lam) - μn)]
    exact pow_le_pow_left₀ (by positivity) hmul 2
  have hrrg_supp : (rrgMeasure d n).real B ≤
      (rrgMeasure d n).real {G | (ε / 2 * (n : ℝ)) ^ 2 ≤ (Real.log (hcZ G lam) - μn) ^ 2} := by
    have hcompl0 : rrgMeasure d n Rᶜ = 0 := by
      rw [rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def, ProbabilityTheory.uniformOn,
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
      simp [R]
    have heq : rrgMeasure d n B = rrgMeasure d n (B ∩ R) := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc rrgMeasure d n B ≤ rrgMeasure d n (B ∩ R) + rrgMeasure d n (B ∩ Rᶜ) := by
            conv_lhs => rw [← Set.inter_union_compl B R]
            exact measure_union_le _ _
        _ ≤ rrgMeasure d n (B ∩ R) + rrgMeasure d n Rᶜ :=
            add_le_add_right (measure_mono Set.inter_subset_right) _
        _ = rrgMeasure d n (B ∩ R) := by rw [hcompl0, add_zero]
    rw [measureReal_def, measureReal_def, heq]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hmarkov : (rrgMeasure d n).real
        {G | (ε / 2 * (n : ℝ)) ^ 2 ≤ (Real.log (hcZ G lam) - μn) ^ 2} ≤
      (∫ G, (Real.log (hcZ G lam) - μn) ^ 2 ∂rrgMeasure d n) / (ε / 2 * (n : ℝ)) ^ 2 := by
    have hS : MeasurableSet {G : SimpleGraph (Fin n) |
        (ε / 2 * (n : ℝ)) ^ 2 ≤ (Real.log (hcZ G lam) - μn) ^ 2} := MeasurableSet.of_discrete
    have hint := integral_mono (μ := rrgMeasure d n) (g := fun G => (Real.log (hcZ G lam) - μn) ^ 2)
      ((integrable_const ((ε / 2 * (n : ℝ)) ^ 2)).indicator hS)
      Integrable.of_finite fun G => by
        by_cases h : (ε / 2 * (n : ℝ)) ^ 2 ≤ (Real.log (hcZ G lam) - μn) ^ 2
        · simp [Set.indicator, h]
        · simp [Set.indicator, h, sq_nonneg]
    rw [integral_indicator_const _ hS, smul_eq_mul] at hint
    rw [le_div_iff₀ (by positivity)]; linarith
  exact hrrg_supp.trans (hmarkov.trans ((div_le_div_of_nonneg_right hvar (by positivity)).trans_eq
    (by field_simp [hε.ne', hn_pos.ne']; ring)))

end RRGConcentration

end Papers.arxiv_2610_40510
