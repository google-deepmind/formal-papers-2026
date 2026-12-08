module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PottsCavityTransfer

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Potts Bethe-State Cavity Limit and Lemma 4.12 (Step 3)

Completes the formalization of **Lemma 4.12** (`lem:potts-pointwise-rs-free-energy`) and **Step 3**
of **Appendix A.3** (`subsec:app-potts-rs`) of Chen–Wang–Zhang, *Zero-freeness for Random Regular
Graphs up to the Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2), building on
`PottsCavityCore.lean` (edge-kernel uniqueness/stability, color symmetry,
`CojaOghlanPerkins2019Hyp`, and Step 1) and `PottsCavityTransfer.lean` (Step 2):

1. **Factor bounds, Lipschitz continuity, and reweighted Bethe-state bounds**
   (`pottsCPStateWeight_bounds`, `abs_pottsCPCavityIntegrand_sub_phi_le`): bounds the vertex and
   edge cavity factors away from zero, establishes `q^{-K₀} μ_G(S_h) ≤ z_{G,h} ≤ β^{-d K₀} μ_G(S_h)`
   on `x + y ≤ K₀`, and controls `|pottsCPCavityIntegrand - φ_{d,q}(β)|` linearly in cavity-boundary
   message `L¹` errors.
2. **Non-asymptotic Bethe error bound and iterated limit order**
   (`pottsCPBetheFunctional_sub_phi_bound`, `pottsCPBetheFunctional_liminf_eq_phi`): evaluates
   `liminf_{ω → ∞} liminf_{n → ∞} 𝔼[ℬ_CP(G)] = φ_{d,q}(β)` via the order `n → ∞`, `K₀ → ∞`,
   `ω → ∞`.
3. **Concentration upgrade and Lemma 4.12** (`isThermoRS_potts_of_mean_tendsto`,
   `potts_pointwise_rs_free_energy`): upgrades quenched mean convergence to `IsThermoRS` via
   `regular_logz_concentration` and `tendsto_rrg_le_of_expected_gap`, handles the trivial endpoint
   `β = 1`, and proves Lemma 4.12 for all `d ≥ 3`, `q ≥ 2`, and `β ∈ (0, 1]`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Factor Bounds, Lipschitz Continuity, and Reweighted Bethe-State Bounds -/

section Step3Bounds

private lemma simplex_le_one' {q : ℕ} (x : Simplex (Fin q)) (s : Fin q) : x.1 s ≤ 1 :=
  (Finset.single_le_sum (fun a _ => x.2.1 a) (Finset.mem_univ s)).trans_eq x.2.2

private lemma pottsPhi_re_eq (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) :
    (pottsPhi d q (β : ℂ)).re =
      Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hC : pottsPhi d q (β : ℂ) =
      ((Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)) : ℝ) : ℂ) := by
    simp only [pottsPhi, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, ← Complex.ofReal_log hq0.le,
      show (((q : ℝ) : ℂ) - 1 + (β : ℂ)) / ((q : ℝ) : ℂ) =
        ((((q : ℝ) - 1 + β) / (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (div_nonneg hden.le hq0.le)]
  rw [hC, Complex.ofReal_re]

private lemma pottsPhi_re_eq_log_sub (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) :
    let s : ℝ := ((q : ℝ) - 1 + β) / (q : ℝ)
    (pottsPhi d q (β : ℂ)).re = Real.log ((q : ℝ) * s ^ d) - ((d : ℝ) / 2) * Real.log s := by
  intro s
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs0 : 0 < s := div_pos (by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith) hq0
  rw [pottsPhi_re_eq d hq hβ0, Real.log_mul hq0.ne' (pow_pos hs0 d).ne', Real.log_pow]; ring

private lemma pottsCPVertexFactorSet_bounds {V : Type*} {q d : ℕ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {S : Finset V} (hS : #S = d) (m : V → Simplex (Fin q)) :
    (q : ℝ) * β ^ d ≤ pottsCPVertexFactorSet β S m ∧ pottsCPVertexFactorSet β S m ≤ (q : ℝ) := by
  have hpt : ∀ (σ : Fin q) (v : V),
      β ≤ 1 - (1 - β) * (m v).1 σ ∧ 1 - (1 - β) * (m v).1 σ ≤ 1 := fun σ v => by
    have h0 := (m v).2.1 σ; have h1 := simplex_le_one' (m v) σ; constructor <;> nlinarith
  have hprod : ∀ σ : Fin q, β ^ d ≤ ∏ v ∈ S, (1 - (1 - β) * (m v).1 σ) ∧
      ∏ v ∈ S, (1 - (1 - β) * (m v).1 σ) ≤ 1 := fun σ =>
    ⟨(by rw [Finset.prod_const, hS] : β ^ d = ∏ _v ∈ S, β).trans_le
        (Finset.prod_le_prod₀ (fun _ _ => hβ0) fun v _ => (hpt σ v).1),
     (Finset.prod_le_prod₀ (fun v _ => hβ0.trans (hpt σ v).1) fun v _ => (hpt σ v).2).trans_eq
        Finset.prod_const_one⟩
  exact ⟨(by simp : (q : ℝ) * β ^ d = ∑ _σ : Fin q, β ^ d).trans_le
      (Finset.sum_le_sum fun σ _ => (hprod σ).1),
    (Finset.sum_le_sum fun σ _ => (hprod σ).2).trans_eq (by simp)⟩

private lemma pottsCPVertexFactor_bounds {q d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : Fin d → Simplex (Fin q)) :
    (q : ℝ) * β ^ d ≤ pottsCPVertexFactor β m ∧ pottsCPVertexFactor β m ≤ (q : ℝ) :=
  pottsCPVertexFactorSet_bounds hβ0 hβ1 (by simp) m

private lemma pottsCPEdgeFactor_bounds {q : ℕ} {β : ℝ} (hβ1 : β ≤ 1) (x y : Simplex (Fin q)) :
    β ≤ pottsCPEdgeFactor β x y ∧ pottsCPEdgeFactor β x y ≤ 1 := by
  have h0 : 0 ≤ ∑ σ : Fin q, x.1 σ * y.1 σ :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (x.2.1 σ) (y.2.1 σ)
  have h1 : ∑ σ : Fin q, x.1 σ * y.1 σ ≤ 1 :=
    (Finset.sum_le_sum fun σ _ => mul_le_of_le_one_right (x.2.1 σ) (simplex_le_one' y σ)).trans_eq
      x.2.2
  simp only [pottsCPEdgeFactor]; constructor <;> nlinarith

private lemma abs_prod_sub_prod_le_sum : ∀ {d : ℕ} (a b : Fin d → ℝ),
    (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
    |∏ i : Fin d, a i - ∏ i : Fin d, b i| ≤ ∑ i : Fin d, |a i - b i|
  | 0, _, _, _, _ => by simp
  | k + 1, a, b, ha, hb => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hP : |∏ i : Fin k, a i.succ| ≤ 1 := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ha i.succ).trans_eq
        Finset.prod_const_one
    rw [show a 0 * ∏ i : Fin k, a i.succ - b 0 * ∏ i : Fin k, b i.succ =
        (a 0 - b 0) * ∏ i : Fin k, a i.succ +
          b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ) by ring]
    calc |(a 0 - b 0) * ∏ i : Fin k, a i.succ +
            b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ)|
        ≤ |a 0 - b 0| * |∏ i : Fin k, a i.succ| +
            |b 0| * |∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |a 0 - b 0| * 1 + 1 * ∑ i : Fin k, |a i.succ - b i.succ| :=
          add_le_add (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
            ((mul_le_mul_of_nonneg_left (abs_prod_sub_prod_le_sum (fun i => a i.succ)
              (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (hb 0) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
      _ = |a 0 - b 0| + ∑ i : Fin k, |a i.succ - b i.succ| := by ring

private lemma abs_pottsCPVertexFactor_sub_uniform {q d : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : Fin d → Simplex (Fin q)) :
    let s : ℝ := ((q : ℝ) - 1 + β) / (q : ℝ)
    |pottsCPVertexFactor β m - (q : ℝ) * s ^ d| ≤
      ∑ i : Fin d, ∑ σ : Fin q, |(m i).1 σ - 1 / (q : ℝ)| := by
  intro s
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_eq : 1 - (1 - β) * (1 / (q : ℝ)) = s := by dsimp only [s]; field_simp [hq0.ne']; ring
  have hrew : pottsCPVertexFactor β m - (q : ℝ) * s ^ d =
      ∑ σ : Fin q, ((∏ i : Fin d, (1 - (1 - β) * (m i).1 σ)) -
        ∏ _i : Fin d, (1 - (1 - β) * (1 / (q : ℝ)))) := by
    simp only [pottsCPVertexFactor, Finset.sum_sub_distrib, hs_eq, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => ?_).trans_eq
    Finset.sum_comm)
  refine (abs_prod_sub_prod_le_sum (fun i => 1 - (1 - β) * (m i).1 σ)
    (fun _ => 1 - (1 - β) * (1 / (q : ℝ))) ?_ ?_).trans (Finset.sum_le_sum fun i _ => ?_)
  · intro i
    have h0 := (m i).2.1 σ; have h1 := simplex_le_one' (m i) σ
    rw [abs_le]; constructor <;> nlinarith
  · intro _
    have h1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ q)) hq0.le
    rw [abs_le]; constructor <;> nlinarith [div_nonneg zero_le_one hq0.le]
  · rw [show (1 - (1 - β) * (m i).1 σ) - (1 - (1 - β) * (1 / (q : ℝ))) =
        -(1 - β) * ((m i).1 σ - 1 / (q : ℝ)) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

private lemma abs_pottsCPEdgeFactor_sub_uniform {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x y : Simplex (Fin q)) :
    let s : ℝ := ((q : ℝ) - 1 + β) / (q : ℝ)
    |pottsCPEdgeFactor β x y - s| ≤
      (∑ σ : Fin q, |x.1 σ - 1 / (q : ℝ)|) + ∑ σ : Fin q, |y.1 σ - 1 / (q : ℝ)| := by
  intro s
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ q)) hq0.le
  have hs_eq : s = 1 - (1 - β) * ∑ _σ : Fin q, (1 / (q : ℝ)) * (1 / (q : ℝ)) := by
    simp only [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hq0.ne']; ring
  have hdiff : pottsCPEdgeFactor β x y - s =
      -(1 - β) * ∑ σ : Fin q, ((x.1 σ - 1 / (q : ℝ)) * y.1 σ +
        (1 / (q : ℝ)) * (y.1 σ - 1 / (q : ℝ))) := by
    rw [pottsCPEdgeFactor, hs_eq]
    have hsum : (∑ σ : Fin q, x.1 σ * y.1 σ) - ∑ _σ : Fin q, (1 / (q : ℝ)) * (1 / (q : ℝ)) =
        ∑ σ : Fin q, ((x.1 σ - 1 / (q : ℝ)) * y.1 σ + (1 / (q : ℝ)) * (y.1 σ - 1 / (q : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination -(1 - β) * hsum
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (y.2.1 σ),
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (simplex_le_one' y σ))
    (mul_le_of_le_one_left (abs_nonneg _) hq1)

private lemma abs_log_sub_log_le_of_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have h1 : ∀ {u v : ℝ}, a ≤ u → a ≤ v → Real.log u - Real.log v ≤ |u - v| / a :=
    fun {u v} hu hv => by
      have hu0 : 0 < u := lt_of_lt_of_le ha hu; have hv0 : 0 < v := lt_of_lt_of_le ha hv
      calc Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu0.ne' hv0.ne').symm
        _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
        _ = (u - v) / v := by field_simp [hv0.ne']
        _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
        _ ≤ |u - v| / a := div_le_div_of_nonneg_left (abs_nonneg _) ha hv
  exact abs_sub_le_iff.mpr ⟨h1 hx hy, by rw [abs_sub_comm]; exact h1 hy hx⟩

/-- **Reweighted Bethe-state bounds (Appendix A.3, Step 3)**: on `x + y ≤ K₀` for any `d`-regular
graph `G`, `q^{-K₀} μ_G(S_h) ≤ z_{G,h} ≤ β^{-d K₀} μ_G(S_h)`. -/
theorem pottsCPStateWeight_bounds {d q n L x y K₀ : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q)
    {G : SimpleGraph (Fin n)} (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))
    (D : PottsBetheStateDecomp q n L) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hxy : x + y ≤ K₀) (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n)
    (h : Fin D.numStates) :
    (q : ℝ)⁻¹ ^ K₀ * D.stateMass (gibbsProb (pottsKernel d q) G β) h.succ ≤
      pottsCPStateWeight d G D β u e h ∧
    pottsCPStateWeight d G D β u e h ≤
      (β ^ d)⁻¹ ^ K₀ * D.stateMass (gibbsProb (pottsKernel d q) G β) h.succ := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqinv_le1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hβd_pos : 0 < β ^ d := pow_pos hβ0 d
  have hβd_le_β : β ^ d ≤ β := by
    calc β ^ d = β ^ (d - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hd]
      _ ≤ 1 * β := mul_le_mul_of_nonneg_right (pow_le_one₀ hβ0.le hβ1.le) hβ0.le
      _ = β := one_mul β
  have hm_nn : 0 ≤ D.stateMass (gibbsProb (pottsKernel d q) G β) h.succ :=
    stateMass_nonneg D (gibbsProb_nonneg _ G β (normConfigWeight_potts_re_nonneg d
      (by omega) G hβ0.le)) h.succ
  let vf : Fin x → ℝ := fun i =>
    pottsCPVertexFactorSet β (adjFinset G (u i)) (fun v => D.cavityMsg h v (u i))
  let ef : Fin y → ℝ := fun j =>
    pottsCPEdgeFactor β (D.cavityMsg h (e j).1 (e j).2) (D.cavityMsg h (e j).2 (e j).1)
  have hvf : ∀ i, (q : ℝ) * β ^ d ≤ vf i ∧ vf i ≤ (q : ℝ) := fun i =>
    pottsCPVertexFactorSet_bounds hβ0.le hβ1.le
      (card_adjFinset_of_mem_prescribedDegreeSet hG (u i)) _
  have hef : ∀ j, β ≤ ef j ∧ ef j ≤ 1 := fun j => pottsCPEdgeFactor_bounds hβ1.le _ _
  have hV_lo : (q : ℝ)⁻¹ ^ x ≤ ∏ i : Fin x, (vf i)⁻¹ :=
    (by simp : (q : ℝ)⁻¹ ^ x = ∏ _i : Fin x, (q : ℝ)⁻¹).trans_le (Finset.prod_le_prod₀
      (fun _ _ => by positivity) fun i _ =>
        inv_anti₀ (lt_of_lt_of_le (by positivity) (hvf i).1) (hvf i).2)
  have hV_hi : ∏ i : Fin x, (vf i)⁻¹ ≤ (β ^ d)⁻¹ ^ x :=
    (Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (le_trans (by positivity) (hvf i).1))
      fun i _ => inv_anti₀ hβd_pos
        ((le_mul_of_one_le_left hβd_pos.le hq1).trans (hvf i).1)).trans_eq (by simp)
  have hE_lo : (q : ℝ)⁻¹ ^ y ≤ ∏ j : Fin y, (ef j)⁻¹ :=
    (by simp : (q : ℝ)⁻¹ ^ y = ∏ _j : Fin y, (q : ℝ)⁻¹).trans_le (Finset.prod_le_prod₀
      (fun _ _ => by positivity) fun j _ =>
        hqinv_le1.trans ((one_le_inv₀ (lt_of_lt_of_le hβ0 (hef j).1)).mpr (hef j).2))
  have hE_hi : ∏ j : Fin y, (ef j)⁻¹ ≤ (β ^ d)⁻¹ ^ y :=
    (Finset.prod_le_prod₀ (fun j _ => inv_nonneg.mpr (hβ0.le.trans (hef j).1))
      fun j _ => inv_anti₀ hβd_pos (hβd_le_β.trans (hef j).1)).trans_eq (by simp)
  have hE_nn : 0 ≤ ∏ j : Fin y, (ef j)⁻¹ :=
    Finset.prod_nonneg fun j _ => inv_nonneg.mpr (hβ0.le.trans (hef j).1)
  have hV_nn : 0 ≤ ∏ i : Fin x, (vf i)⁻¹ :=
    Finset.prod_nonneg fun i _ => inv_nonneg.mpr (le_trans (by positivity) (hvf i).1)
  have hprod_lo : (q : ℝ)⁻¹ ^ K₀ ≤ (∏ i : Fin x, (vf i)⁻¹) * (∏ j : Fin y, (ef j)⁻¹) :=
    (pow_le_pow_of_le_one (by positivity) hqinv_le1 hxy).trans
      (by rw [pow_add]; exact mul_le_mul hV_lo hE_lo (by positivity) hV_nn)
  have hprod_hi : (∏ i : Fin x, (vf i)⁻¹) * (∏ j : Fin y, (ef j)⁻¹) ≤ (β ^ d)⁻¹ ^ K₀ :=
    (mul_le_mul hV_hi hE_hi hE_nn (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ ((one_le_inv₀ hβd_pos).mpr
        (pow_le_one₀ hβ0.le hβ1.le)) hxy)
  have hsw : pottsCPStateWeight d G D β u e h =
      D.stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
        ((∏ i : Fin x, (vf i)⁻¹) * (∏ j : Fin y, (ef j)⁻¹)) := by
    simp only [pottsCPStateWeight, vf, ef, mul_assoc]
  rw [hsw]
  exact ⟨by rw [mul_comm ((q : ℝ)⁻¹ ^ K₀)]; exact mul_le_mul_of_nonneg_left hprod_lo hm_nn,
    by rw [mul_comm ((β ^ d)⁻¹ ^ K₀)]; exact mul_le_mul_of_nonneg_left hprod_hi hm_nn⟩

private lemma pottsCPStateWeight_nonneg {d q n L x y : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n)
    (h : Fin D.numStates) : 0 ≤ pottsCPStateWeight d G D β u e h :=
  mul_nonneg (mul_nonneg (stateMass_nonneg D (gibbsProb_nonneg _ G β
    (normConfigWeight_potts_re_nonneg d (by omega) G hβ0.le)) _)
    (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (le_trans (by positivity)
      (pottsCPVertexFactorSet_bounds hβ0.le hβ1.le rfl (fun v => D.cavityMsg h v (u i))).1)))
    (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr
      (hβ0.le.trans (pottsCPEdgeFactor_bounds hβ1.le _ _).1))

private lemma abs_pottsCPCavityIntegrand_le {d q n L x y : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n) :
    |pottsCPCavityIntegrand d G D β u e| ≤
      max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)| + ((d : ℝ) / 2) * |Real.log β| := by
  classical
  set MV : ℝ := max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)|
  set ME : ℝ := |Real.log β|
  unfold pottsCPCavityIntegrand
  split_ifs with hadm
  · set C := cavitySet G u e; set zG := pottsCPTotalWeight d G D β u e
    let w : Fin D.numStates → ℝ := fun h => pottsCPStateWeight d G D β u e h / zG
    have hw_nn : ∀ h, 0 ≤ w h := fun h =>
      div_nonneg (pottsCPStateWeight_nonneg hq G D hβ0 hβ1 u e h) hadm.2.2.le
    have hw_sum : ∑ h : Fin D.numStates, w h = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self hadm.2.2.ne'
    have hC_pos : (0 : ℝ) < (#C : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hadm.1)
    have hlog_bd : ∀ {a b t : ℝ}, 0 < a → a ≤ t → t ≤ b →
        |Real.log t| ≤ max |Real.log a| |Real.log b| := fun {a b t} ha hat htb => by
      have h1 := Real.log_le_log ha hat; have h2 := Real.log_le_log (lt_of_lt_of_le ha hat) htb
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp (le_max_left |Real.log a| |Real.log b|)).1],
        by linarith [(abs_le.mp (le_max_right |Real.log a| |Real.log b|)).2]⟩
    have hV_term : |(1 / ((#C : ℝ) ^ d)) * ∑ c ∈ Fintype.piFinset (fun _ : Fin d => C),
        Real.log (∑ h : Fin D.numStates, w h * pottsCPVertexFactor β
          (fun i => D.cavityMsg h (c i) (missingNeighbor G u e (c i))))| ≤ MV := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / ((#C : ℝ) ^ d)) * |∑ c ∈ Fintype.piFinset (fun _ : Fin d => C), _|
          ≤ (1 / ((#C : ℝ) ^ d)) * ∑ _c ∈ Fintype.piFinset (fun _ : Fin d => C), MV :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ => hlog_bd (by positivity)
                ((by rw [← Finset.sum_mul, hw_sum, one_mul] :
                    (q : ℝ) * β ^ d = ∑ h : Fin D.numStates, w h * ((q : ℝ) * β ^ d)).trans_le
                  (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
                    (pottsCPVertexFactor_bounds hβ0.le hβ1.le _).1 (hw_nn h)))
                ((Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
                    (pottsCPVertexFactor_bounds hβ0.le hβ1.le _).2 (hw_nn h)).trans_eq
                  (by rw [← Finset.sum_mul, hw_sum, one_mul])))) (by positivity)
        _ = MV := by
            rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, one_div,
              inv_mul_cancel_left₀ (pow_pos hC_pos d).ne']
    have hE_term : |(1 / ((#C : ℝ) ^ 2)) * ∑ c₁ ∈ C, ∑ c₂ ∈ C,
        Real.log (∑ h : Fin D.numStates, w h * pottsCPEdgeFactor β
          (D.cavityMsg h c₁ (missingNeighbor G u e c₁))
          (D.cavityMsg h c₂ (missingNeighbor G u e c₂)))| ≤ ME := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / ((#C : ℝ) ^ 2)) * |∑ c₁ ∈ C, ∑ c₂ ∈ C, _|
          ≤ (1 / ((#C : ℝ) ^ 2)) * ∑ _c₁ ∈ C, ∑ _c₂ ∈ C, ME :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun c₂ _ => by
                  simpa [ME, Real.log_one] using hlog_bd hβ0 (a := β) (b := 1)
                    ((by rw [← Finset.sum_mul, hw_sum, one_mul] :
                        β = ∑ h : Fin D.numStates, w h * β).trans_le
                      (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
                        (pottsCPEdgeFactor_bounds hβ1.le _ _).1 (hw_nn h)))
                    ((Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
                        (pottsCPEdgeFactor_bounds hβ1.le _ _).2 (hw_nn h)).trans_eq
                      (by rw [← Finset.sum_mul, hw_sum, one_mul]))))) (by positivity)
        _ = ME := by simp only [Finset.sum_const, nsmul_eq_mul]; rw [sq]; field_simp [hC_pos.ne']
    refine (abs_sub _ _).trans (add_le_add hV_term ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)]
    exact mul_le_mul_of_nonneg_left hE_term (by positivity)
  · rw [abs_zero]; positivity

private lemma abs_pottsCPCavityCondExp_le {d q n L : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (x y : ℕ) :
    |pottsCPCavityCondExp d G D β x y| ≤
      max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)| + ((d : ℝ) / 2) * |Real.log β| := by
  set M : ℝ := max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)| + ((d : ℝ) / 2) * |Real.log β|
  simp only [pottsCPCavityCondExp]; set E := dirEdgeFinset G
  by_cases hden : ((n : ℝ) ^ x) * ((#E : ℝ) ^ y) = 0
  · rw [hden, div_zero, zero_mul, abs_zero]; positivity
  · have hden_pos : 0 < ((n : ℝ) ^ x) * ((#E : ℝ) ^ y) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
          |∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            pottsCPCavityIntegrand d G D β u e|
        ≤ (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
            ∑ _u : Fin x → Fin n, ∑ _e ∈ Fintype.piFinset (fun _ : Fin y => E), M :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e _ =>
                abs_pottsCPCavityIntegrand_le hq G D hβ0 hβ1 u e))) (by positivity)
      _ = M := by
          simp only [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, one_div]
          calc (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))⁻¹ * ((n : ℝ) ^ x * ((#E : ℝ) ^ y * M))
              = ((((n : ℝ) ^ x) * ((#E : ℝ) ^ y))⁻¹ * (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) * M := by
                ring
            _ = M := by rw [inv_mul_cancel₀ hden_pos.ne', one_mul]

private lemma abs_pottsCPCavityIntegrand_sub_phi_le {d q n L x y : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {u : Fin x → Fin n} {e : Fin y → Fin n × Fin n}
    (hadm : IsAdmissibleCavity d G D β u e) :
    |pottsCPCavityIntegrand d G D β u e - (pottsPhi d q (β : ℂ)).re| ≤
      ((d : ℝ) / ((q : ℝ) * β ^ d) + (d : ℝ) / β) *
        ∑ h : Fin D.numStates, (pottsCPStateWeight d G D β u e h / pottsCPTotalWeight d G D β u e) *
          ∑ c ∈ cavitySet G u e,
            ∑ σ : Fin q, |(D.cavityMsg h c (missingNeighbor G u e c)).1 σ - 1 / (q : ℝ)| := by
  classical
  set C := cavitySet G u e; set zG := pottsCPTotalWeight d G D β u e
  let w : Fin D.numStates → ℝ := fun h => pottsCPStateWeight d G D β u e h / zG
  let mErr : Fin D.numStates → Fin n → ℝ := fun h c =>
    ∑ σ : Fin q, |(D.cavityMsg h c (missingNeighbor G u e c)).1 σ - 1 / (q : ℝ)|
  let Vf : (Fin d → Fin n) → ℝ := fun c => ∑ h : Fin D.numStates,
    w h * pottsCPVertexFactor β (fun i => D.cavityMsg h (c i) (missingNeighbor G u e (c i)))
  let Ef : Fin n → Fin n → ℝ := fun c₁ c₂ => ∑ h : Fin D.numStates,
    w h * pottsCPEdgeFactor β (D.cavityMsg h c₁ (missingNeighbor G u e c₁))
      (D.cavityMsg h c₂ (missingNeighbor G u e c₂))
  set s : ℝ := ((q : ℝ) - 1 + β) / (q : ℝ)
  have hw_nn : ∀ h, 0 ≤ w h := fun h =>
    div_nonneg (pottsCPStateWeight_nonneg hq G D hβ0 hβ1 u e h) hadm.2.2.le
  have hw_sum : ∑ h : Fin D.numStates, w h = 1 := by
    simp only [w, ← Finset.sum_div]; exact div_self hadm.2.2.ne'
  have hC1 : (1 : ℝ) ≤ (#C : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hadm.1)
  have hC_pos : (0 : ℝ) < (#C : ℝ) := lt_of_lt_of_le zero_lt_one hC1
  have hs_ge : β ≤ s := by
    have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hq0]; nlinarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  set Bsum : ℝ := ∑ h : Fin D.numStates, w h * ∑ c ∈ C, mErr h c
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun h _ => mul_nonneg (hw_nn h)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hV_err : |(1 / ((#C : ℝ) ^ d)) * (∑ c ∈ Fintype.piFinset (fun _ : Fin d => C),
        Real.log (Vf c)) - Real.log ((q : ℝ) * s ^ d)| ≤ ((d : ℝ) / ((q : ℝ) * β ^ d)) * Bsum := by
    rw [show (1 / ((#C : ℝ) ^ d)) * (∑ c ∈ Fintype.piFinset (fun _ : Fin d => C), Real.log (Vf c)) -
        Real.log ((q : ℝ) * s ^ d) = (1 / ((#C : ℝ) ^ d)) *
        ∑ c ∈ Fintype.piFinset (fun _ : Fin d => C), (Real.log (Vf c) - Real.log ((q : ℝ) * s ^ d))
      by rw [Finset.sum_sub_distrib, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_sub]
         field_simp [(pow_pos hC_pos d).ne'],
      abs_mul, abs_of_nonneg (by positivity)]
    have hpt : ∀ c ∈ Fintype.piFinset (fun _ : Fin d => C),
        |Real.log (Vf c) - Real.log ((q : ℝ) * s ^ d)| ≤
        (1 / ((q : ℝ) * β ^ d)) * ∑ h : Fin D.numStates, w h * ∑ i : Fin d, mErr h (c i) :=
      fun c _ => by
        have hge : (q : ℝ) * β ^ d ≤ Vf c :=
          (by rw [← Finset.sum_mul, hw_sum, one_mul] :
              (q : ℝ) * β ^ d = ∑ h : Fin D.numStates, w h * ((q : ℝ) * β ^ d)).trans_le
            (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
              (pottsCPVertexFactor_bounds hβ0.le hβ1.le _).1 (hw_nn h))
        refine (abs_log_sub_log_le_of_le (by positivity) hge
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0.le hs_ge d)
            (Nat.cast_nonneg q))).trans ?_
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show Vf c - (q : ℝ) * s ^ d = ∑ h : Fin D.numStates, w h * (pottsCPVertexFactor β
              (fun i => D.cavityMsg h (c i) (missingNeighbor G u e (c i))) - (q : ℝ) * s ^ d) by
          dsimp only [Vf]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => by
          rw [abs_mul, abs_of_nonneg (hw_nn h)]
          exact mul_le_mul_of_nonneg_left (abs_pottsCPVertexFactor_sub_uniform hq hβ0.le hβ1.le _)
            (hw_nn h))
    have hsum_c : ∑ c ∈ Fintype.piFinset (fun _ : Fin d => C),
          ∑ h : Fin D.numStates, w h * ∑ i : Fin d, mErr h (c i) =
        (#C : ℝ) ^ (d - 1) * ((d : ℝ) * Bsum) := by
      rw [Finset.sum_comm]
      have hforH : ∀ h : Fin D.numStates,
          ∑ c ∈ Fintype.piFinset (fun _ : Fin d => C), w h * ∑ i : Fin d, mErr h (c i) =
          (#C : ℝ) ^ (d - 1) * ((d : ℝ) * (w h * ∑ c₀ ∈ C, mErr h c₀)) := fun h => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [sum_piFinset_coord C _ (mErr h), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      simp_rw [hforH, ← Finset.mul_sum]; rfl
    calc (1 / ((#C : ℝ) ^ d)) * |∑ c ∈ Fintype.piFinset (fun _ : Fin d => C), _|
        ≤ (1 / ((#C : ℝ) ^ d)) * ((1 / ((q : ℝ) * β ^ d)) *
            ((#C : ℝ) ^ (d - 1) * ((d : ℝ) * Bsum))) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.mul_sum, hsum_c]))) (by positivity)
      _ ≤ ((d : ℝ) / ((q : ℝ) * β ^ d)) * Bsum := by
          cases d with
          | zero => simp
          | succ m =>
            rw [Nat.add_sub_cancel, pow_succ,
              show (1 / ((#C : ℝ) ^ m * (#C : ℝ))) * ((1 / ((q : ℝ) * β ^ (m + 1))) *
                ((#C : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * Bsum))) =
                (#C : ℝ)⁻¹ * ((((m + 1 : ℕ) : ℝ) / ((q : ℝ) * β ^ (m + 1))) * Bsum) by
                field_simp [hC_pos.ne', (pow_pos hC_pos m).ne', (pow_pos hβ0 (m + 1)).ne',
                  (show (q : ℝ) ≠ 0 by positivity)]]
            exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hC1)
  have hE_err : |(1 / ((#C : ℝ) ^ 2)) * (∑ c₁ ∈ C, ∑ c₂ ∈ C, Real.log (Ef c₁ c₂)) - Real.log s| ≤
      (2 / β) * Bsum := by
    rw [show (1 / ((#C : ℝ) ^ 2)) * (∑ c₁ ∈ C, ∑ c₂ ∈ C, Real.log (Ef c₁ c₂)) - Real.log s =
        (1 / ((#C : ℝ) ^ 2)) * ∑ c₁ ∈ C, ∑ c₂ ∈ C, (Real.log (Ef c₁ c₂) - Real.log s) by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
      rw [sq]; field_simp [hC_pos.ne'], abs_mul, abs_of_nonneg (by positivity)]
    have hpt : ∀ c₁ ∈ C, ∀ c₂ ∈ C, |Real.log (Ef c₁ c₂) - Real.log s| ≤
        (1 / β) * ∑ h : Fin D.numStates, w h * (mErr h c₁ + mErr h c₂) := fun c₁ _ c₂ _ => by
      have hge : β ≤ Ef c₁ c₂ :=
        (by rw [← Finset.sum_mul, hw_sum, one_mul] : β = ∑ h : Fin D.numStates, w h * β).trans_le
          (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
            (pottsCPEdgeFactor_bounds hβ1.le _ _).1 (hw_nn h))
      refine (abs_log_sub_log_le_of_le hβ0 hge hs_ge).trans ?_
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show Ef c₁ c₂ - s = ∑ h : Fin D.numStates, w h * (pottsCPEdgeFactor β
            (D.cavityMsg h c₁ (missingNeighbor G u e c₁))
            (D.cavityMsg h c₂ (missingNeighbor G u e c₂)) - s) by
        dsimp only [Ef]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => by
        rw [abs_mul, abs_of_nonneg (hw_nn h)]
        exact mul_le_mul_of_nonneg_left (abs_pottsCPEdgeFactor_sub_uniform hq hβ0.le hβ1.le _ _)
          (hw_nn h))
    have hsum_c : ∑ c₁ ∈ C, ∑ c₂ ∈ C, ∑ h : Fin D.numStates, w h * (mErr h c₁ + mErr h c₂) =
        2 * (#C : ℝ) * Bsum := by
      conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hforH : ∀ h : Fin D.numStates,
          ∑ c₁ ∈ C, ∑ c₂ ∈ C, w h * (mErr h c₁ + mErr h c₂) =
          2 * (#C : ℝ) * (w h * ∑ c₀ ∈ C, mErr h c₀) := fun h => by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      simp_rw [hforH, ← Finset.mul_sum]; rfl
    have habsE : |∑ c₁ ∈ C, ∑ c₂ ∈ C, (Real.log (Ef c₁ c₂) - Real.log s)| ≤
        (1 / β) * (2 * (#C : ℝ) * Bsum) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c₁ hc₁ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c₂ hc₂ =>
          hpt c₁ hc₁ c₂ hc₂))).trans_eq (by simp_rw [← Finset.mul_sum]; rw [hsum_c])
    calc (1 / ((#C : ℝ) ^ 2)) * |∑ c₁ ∈ C, ∑ c₂ ∈ C, _|
        ≤ (1 / ((#C : ℝ) ^ 2)) * ((1 / β) * (2 * (#C : ℝ) * Bsum)) :=
          mul_le_mul_of_nonneg_left habsE (by positivity)
      _ = (#C : ℝ)⁻¹ * ((2 / β) * Bsum) := by rw [sq]; field_simp [hC_pos.ne', hβ0.ne']
      _ ≤ (2 / β) * Bsum := mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hC1)
  have hphi : (pottsPhi d q (β : ℂ)).re =
      Real.log ((q : ℝ) * s ^ d) - ((d : ℝ) / 2) * Real.log s :=
    pottsPhi_re_eq_log_sub d hq hβ0.le
  have hint_eq : pottsCPCavityIntegrand d G D β u e =
      (1 / ((#C : ℝ) ^ d)) * (∑ c ∈ Fintype.piFinset (fun _ : Fin d => C), Real.log (Vf c)) -
      ((d : ℝ) / 2) * ((1 / ((#C : ℝ) ^ 2)) * ∑ c₁ ∈ C, ∑ c₂ ∈ C, Real.log (Ef c₁ c₂)) := by
    simp only [pottsCPCavityIntegrand, hadm, ↓reduceIte, C, zG, w, Vf, Ef]
  rw [hint_eq, hphi]
  have hdiff : ∀ a b a₀ b₀ : ℝ, |(a - ((d : ℝ) / 2) * b) - (a₀ - ((d : ℝ) / 2) * b₀)| ≤
      |a - a₀| + ((d : ℝ) / 2) * |b - b₀| := fun a b a₀ b₀ => by
    rw [show (a - ((d : ℝ) / 2) * b) - (a₀ - ((d : ℝ) / 2) * b₀) =
        (a - a₀) - ((d : ℝ) / 2) * (b - b₀) by ring]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)])
  have hcomb := add_le_add hV_err
    (mul_le_mul_of_nonneg_left hE_err (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2))
  exact (hdiff _ _ _ _).trans (hcomb.trans_eq (by ring))

end Step3Bounds

/-! ### 2. Poisson Tail, Non-Asymptotic Bethe Bound, and Iterated Limit Order -/

section Step3BetheLimit

/-- Tail probability `ℙ(X + Y > K₀)` for independent `X, Y ∼ Poisson(ω)`. -/
@[expose] noncomputable def poissonPairTail (ω : ℝ) (K₀ : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, if K₀ < p.1 + p.2 then poissonPMF ω p.1 * poissonPMF ω p.2 else 0

private lemma poissonPMF_nonneg {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) : 0 ≤ poissonPMF ω k := by
  unfold poissonPMF; positivity

private lemma hasSum_poissonPMF (ω : ℝ) : HasSum (poissonPMF ω) 1 := by
  have hexp : HasSum (fun k : ℕ => ω ^ k / (Nat.factorial k : ℝ)) (Real.exp ω) := by
    have h := NormedSpace.expSeries_div_hasSum_exp ω
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.congr_fun fun k => by simp [div_eq_inv_mul]
  refine (hexp.mul_left (Real.exp (-ω))).congr_fun (fun k => by simp [poissonPMF, mul_div_assoc])
    |>.trans ?_
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma hasSum_poissonPair {ω : ℝ} (hω : 0 ≤ ω) :
    HasSum (fun p : ℕ × ℕ => poissonPMF ω p.1 * poissonPMF ω p.2) 1 := by
  have h1 := hasSum_poissonPMF ω
  simpa using HasSum.mul h1 h1 (Summable.mul_of_nonneg h1.summable h1.summable
    (poissonPMF_nonneg hω) (poissonPMF_nonneg hω))

private lemma poissonPairTail_tendsto_zero {ω : ℝ} (hω : 0 ≤ ω) :
    Tendsto (fun K₀ : ℕ => poissonPairTail ω K₀) atTop (𝓝 0) := by
  have hpair := hasSum_poissonPair hω
  let S : ℕ → Finset (ℕ × ℕ) := fun K₀ =>
    (Finset.range (K₀ + 1) ×ˢ Finset.range (K₀ + 1)).filter fun p => p.1 + p.2 ≤ K₀
  have hmem : ∀ K₀ (p : ℕ × ℕ), p ∈ S K₀ ↔ p.1 + p.2 ≤ K₀ := fun K₀ p => by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
  have htail_eq : ∀ K₀ : ℕ, poissonPairTail ω K₀ =
      1 - ∑ p ∈ S K₀, poissonPMF ω p.1 * poissonPMF ω p.2 := fun K₀ => by
    have hsum_ind : (∑' p : ℕ × ℕ, if p ∈ S K₀ then poissonPMF ω p.1 * poissonPMF ω p.2 else 0) =
        ∑ p ∈ S K₀, poissonPMF ω p.1 * poissonPMF ω p.2 :=
      (tsum_eq_sum (s := S K₀) (f := fun p : ℕ × ℕ =>
          if p ∈ S K₀ then poissonPMF ω p.1 * poissonPMF ω p.2 else 0)
        fun p hp => by simp [hp]).trans (Finset.sum_congr rfl fun p hp => by simp [hp])
    have hs1 : Summable (fun p : ℕ × ℕ =>
        if p ∈ S K₀ then poissonPMF ω p.1 * poissonPMF ω p.2 else 0) :=
      hpair.summable.of_nonneg_of_le
        (fun p => by
          split_ifs
          · exact mul_nonneg (poissonPMF_nonneg hω _) (poissonPMF_nonneg hω _)
          · exact le_rfl)
        (fun p => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (poissonPMF_nonneg hω _) (poissonPMF_nonneg hω _))
    have hs2 : Summable (fun p : ℕ × ℕ =>
        if K₀ < p.1 + p.2 then poissonPMF ω p.1 * poissonPMF ω p.2 else 0) :=
      hpair.summable.of_nonneg_of_le
        (fun p => by
          split_ifs
          · exact mul_nonneg (poissonPMF_nonneg hω _) (poissonPMF_nonneg hω _)
          · exact le_rfl)
        (fun p => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (poissonPMF_nonneg hω _) (poissonPMF_nonneg hω _))
    have hadd := hs1.tsum_add hs2
    have hfun : (fun p : ℕ × ℕ =>
          (if p ∈ S K₀ then poissonPMF ω p.1 * poissonPMF ω p.2 else 0) +
            if K₀ < p.1 + p.2 then poissonPMF ω p.1 * poissonPMF ω p.2 else 0) =
        fun p : ℕ × ℕ => poissonPMF ω p.1 * poissonPMF ω p.2 := funext fun p => by
      by_cases hle : p.1 + p.2 ≤ K₀
      · simp [(hmem K₀ p).mpr hle, not_lt.mpr hle]
      · simp [show p ∉ S K₀ from fun hm => hle ((hmem K₀ p).mp hm), Nat.lt_of_not_ge hle]
    rw [hfun, hpair.tsum_eq, hsum_ind] at hadd; dsimp only [poissonPairTail]; linarith
  have hS_atTop : Tendsto S atTop atTop := Filter.tendsto_atTop_atTop.mpr fun F =>
    ⟨F.sup (fun p : ℕ × ℕ => p.1 + p.2), fun K₀ hK₀ p hp =>
      (hmem K₀ p).mpr ((Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp).trans hK₀)⟩
  have hcomp : Tendsto (fun K₀ : ℕ => ∑ p ∈ S K₀, poissonPMF ω p.1 * poissonPMF ω p.2)
      atTop (𝓝 1) := hpair.comp hS_atTop
  simpa only [htail_eq, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp

private lemma abs_pottsCPBetheFunctional_le {d q n L : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin n)) (D : PottsBetheStateDecomp q n L) {β ω : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hω : 0 ≤ ω) :
    |pottsCPBetheFunctional d G D β ω| ≤
      max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)| + ((d : ℝ) / 2) * |Real.log β| := by
  set M : ℝ := max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)| + ((d : ℝ) / 2) * |Real.log β|
  have hpair := hasSum_poissonPair hω
  have hsumM : HasSum (fun p : ℕ × ℕ => poissonPMF ω p.1 * poissonPMF ω p.2 * M) M := by
    simpa using hpair.mul_right M
  have hbd : ∀ p : ℕ × ℕ,
      ‖poissonPMF ω p.1 * poissonPMF ω p.2 * pottsCPCavityCondExp d G D β p.1 p.2‖ ≤
        poissonPMF ω p.1 * poissonPMF ω p.2 * M := fun p => by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (poissonPMF_nonneg hω _) (poissonPMF_nonneg hω _))]
    exact mul_le_mul_of_nonneg_left (abs_pottsCPCavityCondExp_le hq G D hβ0 hβ1 p.1 p.2)
      (mul_nonneg (poissonPMF_nonneg hω _) (poissonPMF_nonneg hω _))
  have hs_abs : Summable (fun p : ℕ × ℕ =>
      ‖poissonPMF ω p.1 * poissonPMF ω p.2 * pottsCPCavityCondExp d G D β p.1 p.2‖) :=
    hsumM.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
  calc |pottsCPBetheFunctional d G D β ω|
      = ‖∑' p : ℕ × ℕ, poissonPMF ω p.1 * poissonPMF ω p.2 *
          pottsCPCavityCondExp d G D β p.1 p.2‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' p : ℕ × ℕ, ‖poissonPMF ω p.1 * poissonPMF ω p.2 *
          pottsCPCavityCondExp d G D β p.1 p.2‖ := norm_tsum_le_tsum_norm hs_abs
    _ ≤ ∑' p : ℕ × ℕ, poissonPMF ω p.1 * poissonPMF ω p.2 * M :=
        hs_abs.tsum_le_tsum hbd hsumM.summable
    _ = M := hsumM.tsum_eq

/-- **Non-asymptotic Bethe-functional error bound (Appendix A.3, Step 3)**: on any `d`-regular
graph `G` (`d ≥ 3`, `n ≥ 1`, `q ≥ 2`, `β ∈ (0, 1)`, `ω > 0`, `K₀ ≥ 1`), `|ℬ_CP(G; ω) - φ_{d,q}(β)|`
is bounded explicitly in terms of the Poisson zero/tail probabilities, the exceptional mass
`μ_G(S₀)`, the `O(K₀² / n)` overlap bound, and the Step-1 directed-edge message average. -/
theorem pottsCPBetheFunctional_sub_phi_bound {d q n L K₀ : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))
    (D : PottsBetheStateDecomp q n L) {β ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hω : 0 ≤ ω) :
    let φ : ℝ := (pottsPhi d q (β : ℂ)).re
    let M : ℝ := max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)| +
      ((d : ℝ) / 2) * |Real.log β|
    let B : ℝ := M + |φ|
    let Cmsg : ℝ := ((d : ℝ) / ((q : ℝ) * β ^ d) + (d : ℝ) / β) *
      (2 * ((q : ℝ) * (β ^ d)⁻¹) ^ K₀) * ((d : ℝ) * (K₀ : ℝ))
    |pottsCPBetheFunctional d G D β ω - φ| ≤
      B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) +
      2 * B * pottsCPExceptionalMass d G D β +
      B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ)) +
      Cmsg * pottsCPDirEdgeMsgAvg d G D β := by
  classical
  intro φ M B Cmsg
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hB_nn : 0 ≤ B := add_nonneg hM_nn (abs_nonneg φ)
  have hCmsg_nn : 0 ≤ Cmsg := by dsimp only [Cmsg]; positivity
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hμ0 := gibbsProb_nonneg (pottsKernel d q) G β
    (normConfigWeight_potts_re_nonneg d (by omega) G hβ0.le)
  have hμ1 := sum_gibbsProb (pottsKernel d q) G β
  have hEx_nn : 0 ≤ pottsCPExceptionalMass d G D β := stateMass_nonneg D hμ0 0
  have hMsg_nn : 0 ≤ pottsCPDirEdgeMsgAvg d G D β := Finset.sum_nonneg fun h _ =>
    mul_nonneg (stateMass_nonneg D hμ0 h.succ) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  let ErrGood : ℝ := 2 * B * pottsCPExceptionalMass d G D β +
    B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ)) +
    Cmsg * pottsCPDirEdgeMsgAvg d G D β
  have hErrGood_nn : 0 ≤ ErrGood := by
    dsimp only [ErrGood]
    have h1 : 0 ≤ 2 * B * pottsCPExceptionalMass d G D β := by positivity
    have h2 : 0 ≤ B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ)) := by positivity
    have h3 : 0 ≤ Cmsg * pottsCPDirEdgeMsgAvg d G D β := mul_nonneg hCmsg_nn hMsg_nn
    linarith
  have hcond_bd : ∀ x y : ℕ, |pottsCPCavityCondExp d G D β x y - φ| ≤ B := fun x y =>
    (abs_sub _ _).trans (add_le_add (abs_pottsCPCavityCondExp_le hq G D hβ0 hβ1 x y) le_rfl)
  have hgood_xy : ∀ x y : ℕ, 1 ≤ x + y → x + y ≤ K₀ →
      |pottsCPCavityCondExp d G D β x y - φ| ≤ ErrGood := fun x y hxy1 hxyK => by
    by_cases hEx : 1 / 2 < pottsCPExceptionalMass d G D β
    · have h1 : B ≤ 2 * B * pottsCPExceptionalMass d G D β := by nlinarith
      have h2 : 0 ≤ B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ)) := by
        positivity
      have h3 : 0 ≤ Cmsg * pottsCPDirEdgeMsgAvg d G D β := mul_nonneg hCmsg_nn hMsg_nn
      exact (hcond_bd x y).trans (by dsimp only [ErrGood]; linarith)
    · push Not at hEx
      let E := dirEdgeFinset G
      let μ := gibbsProb (pottsKernel d q) G β
      have hEcard : (#E : ℝ) = (d : ℝ) * (n : ℝ) := by
        exact_mod_cast card_dirEdgeFinset_of_mem_prescribedDegreeSet hG
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hEpos : (0 : ℝ) < (#E : ℝ) := by rw [hEcard]; positivity
      have hden_pos : 0 < ((n : ℝ) ^ x) * ((#E : ℝ) ^ y) := by positivity
      have hmass_ge : (1 / 2 : ℝ) ≤ ∑ h : Fin D.numStates, D.stateMass μ h.succ := by
        have htot := sum_stateMass_eq_one D hμ1
        rw [Fin.sum_univ_succ] at htot
        have h0 : D.stateMass μ 0 ≤ 1 / 2 := hEx
        linarith
      let Lip : ℝ := (d : ℝ) / ((q : ℝ) * β ^ d) + (d : ℝ) / β
      let R : ℝ := 2 * ((q : ℝ) * (β ^ d)⁻¹) ^ K₀
      have hLip_nn : 0 ≤ Lip := by dsimp only [Lip]; positivity
      have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
      have hpt_ue : ∀ (u : Fin x → Fin n), ∀ e ∈ Fintype.piFinset (fun _ : Fin y => E),
          |pottsCPCavityIntegrand d G D β u e - φ| ≤
            B * (if HasOverlap G u e then (1 : ℝ) else 0) +
            (Lip * R) * (if ¬ HasOverlap G u e then ∑ h : Fin D.numStates,
              D.stateMass μ h.succ * ∑ c ∈ cavitySet G u e,
                ∑ σ : Fin q, |(D.cavityMsg h c (missingNeighbor G u e c)).1 σ - 1 / (q : ℝ)|
              else 0) := fun u e he => by
        by_cases hov : HasOverlap G u e
        · simp only [hov, ↓reduceIte, not_true_eq_false, mul_one, mul_zero, add_zero]
          exact (abs_sub _ _).trans
            (add_le_add (abs_pottsCPCavityIntegrand_le hq G D hβ0 hβ1 u e) le_rfl)
        · simp only [hov, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
          have hst := cavitySet_structure_of_not_overlap hG he hov
          have hC_ne : (cavitySet G u e).Nonempty := hst.2.2.1 (by omega) hxy1
          have hz_ge : (1 / 2 : ℝ) * (q : ℝ)⁻¹ ^ K₀ ≤ pottsCPTotalWeight d G D β u e := by
            calc (1 / 2 : ℝ) * (q : ℝ)⁻¹ ^ K₀
                ≤ (q : ℝ)⁻¹ ^ K₀ * ∑ h : Fin D.numStates, D.stateMass μ h.succ := by
                  rw [mul_comm ((1 / 2 : ℝ))]
                  exact mul_le_mul_of_nonneg_left hmass_ge (by positivity)
              _ = ∑ h : Fin D.numStates, (q : ℝ)⁻¹ ^ K₀ * D.stateMass μ h.succ := Finset.mul_sum ..
              _ ≤ pottsCPTotalWeight d G D β u e := Finset.sum_le_sum fun h _ =>
                  (pottsCPStateWeight_bounds (by omega) hq hG D hβ0 hβ1 hxyK u e h).1
          have hz_pos : 0 < pottsCPTotalWeight d G D β u e := lt_of_lt_of_le (by positivity) hz_ge
          have hadm : IsAdmissibleCavity d G D β u e := ⟨hC_ne, hst.1, hz_pos⟩
          have hw_le : ∀ h : Fin D.numStates,
              pottsCPStateWeight d G D β u e h / pottsCPTotalWeight d G D β u e ≤
                R * D.stateMass μ h.succ := fun h => by
            have hhi := (pottsCPStateWeight_bounds (by omega) hq hG D hβ0 hβ1 hxyK u e h).2
            calc pottsCPStateWeight d G D β u e h / pottsCPTotalWeight d G D β u e
                ≤ ((β ^ d)⁻¹ ^ K₀ * D.stateMass μ h.succ) / ((1 / 2 : ℝ) * (q : ℝ)⁻¹ ^ K₀) :=
                  div_le_div₀ (mul_nonneg (by positivity) (stateMass_nonneg D hμ0 h.succ))
                    hhi (by positivity) hz_ge
              _ = R * D.stateMass μ h.succ := by
                  dsimp only [R]; rw [mul_pow, inv_pow, inv_pow]
                  have hqK : ((q : ℝ) ^ K₀) ≠ 0 := by positivity
                  field_simp [hqK, (pow_pos hβ0 d).ne']
          refine (abs_pottsCPCavityIntegrand_sub_phi_le hq G D hβ0 hβ1 hadm).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hLip_nn
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun h _ => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hw_le h)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hrew : pottsCPCavityCondExp d G D β x y - φ =
          (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
            ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
              (pottsCPCavityIntegrand d G D β u e - φ) := by
        simp only [pottsCPCavityCondExp, Finset.sum_sub_distrib, Finset.sum_const,
          Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, mul_sub]
        change _ = (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
            (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
              pottsCPCavityIntegrand d G D β u e) -
          (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) * (((n : ℝ) ^ x) * (((#E : ℝ) ^ y) * φ))
        congr 1
        symm
        calc (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) * (((n : ℝ) ^ x) * (((#E : ℝ) ^ y) * φ))
            = ((((n : ℝ) ^ x) * ((#E : ℝ) ^ y))⁻¹ * (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) * φ := by
              rw [one_div]; ring
          _ = φ := by rw [inv_mul_cancel₀ hden_pos.ne', one_mul]
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      have hsum_le := (Finset.abs_sum_le_sum_abs
        (fun u : Fin x → Fin n => ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
          (pottsCPCavityIntegrand d G D β u e - φ)) Finset.univ).trans
        (Finset.sum_le_sum fun u _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hpt_ue u e he))
      have hsplit2 : ∀ (A₁ A₂ : (Fin x → Fin n) → (Fin y → Fin n × Fin n) → ℝ),
          (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), (A₁ u e + A₂ u e)) =
          (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), A₁ u e) +
          (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), A₂ u e) :=
        fun _ _ => by simp only [Finset.sum_add_distrib]
      rw [hsplit2] at hsum_le
      have hfac1 : ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            B * (if HasOverlap G u e then (1 : ℝ) else 0) =
          B * ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            (if HasOverlap G u e then (1 : ℝ) else 0) := by simp_rw [← Finset.mul_sum]
      have hfac2 : ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            (Lip * R) * (if ¬ HasOverlap G u e then ∑ h : Fin D.numStates,
              D.stateMass μ h.succ * ∑ c ∈ cavitySet G u e,
                ∑ σ : Fin q, |(D.cavityMsg h c (missingNeighbor G u e c)).1 σ - 1 / (q : ℝ)|
              else 0) =
          (Lip * R) * ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            (if ¬ HasOverlap G u e then ∑ h : Fin D.numStates,
              D.stateMass μ h.succ * ∑ c ∈ cavitySet G u e,
                ∑ σ : Fin q, |(D.cavityMsg h c (missingNeighbor G u e c)).1 σ - 1 / (q : ℝ)|
              else 0) := by simp_rw [← Finset.mul_sum]
      rw [hfac1, hfac2] at hsum_le
      have hstep1 := mul_le_mul_of_nonneg_left hsum_le
        (show 0 ≤ 1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y)) by positivity)
      have hov_bd := overlap_fraction_le (by omega : 1 ≤ d) hn hG hxyK
      have htr_bd := step2_potts_cavity_boundary_message_avg (by omega : 2 ≤ d)
        (by omega : 1 ≤ q) hn hG D hβ0.le hxyK
      have hcomb : (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
            (B * (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
                (if HasOverlap G u e then (1 : ℝ) else 0)) +
              (Lip * R) * (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
                (if ¬ HasOverlap G u e then ∑ h : Fin D.numStates,
                  D.stateMass μ h.succ * ∑ c ∈ cavitySet G u e,
                    ∑ σ : Fin q, |(D.cavityMsg h c (missingNeighbor G u e c)).1 σ - 1 / (q : ℝ)|
                  else 0))) ≤
          B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ)) +
            Cmsg * pottsCPDirEdgeMsgAvg d G D β := by
        rw [mul_add, mul_left_comm _ B, mul_left_comm _ (Lip * R)]
        refine add_le_add (mul_le_mul_of_nonneg_left hov_bd hB_nn) ?_
        exact (mul_le_mul_of_nonneg_left htr_bd (mul_nonneg hLip_nn hR_nn)).trans_eq (by
          dsimp only [Cmsg, Lip, R]; ring)
      have hEx2 : 0 ≤ 2 * B * pottsCPExceptionalMass d G D β := mul_nonneg (by positivity) hEx_nn
      exact hstep1.trans (hcomb.trans (by dsimp only [ErrGood]; linarith))
  let w : ℕ × ℕ → ℝ := fun p => poissonPMF ω p.1 * poissonPMF ω p.2
  have hw_nn : ∀ p, 0 ≤ w p := fun p => mul_nonneg (poissonPMF_nonneg hω _) (poissonPMF_nonneg hω _)
  have hpair : HasSum w 1 := hasSum_poissonPair hω
  have hs_B : Summable (fun p => w p * B) := hpair.summable.mul_right B
  have hs_f1 : Summable (fun p => w p * pottsCPCavityCondExp d G D β p.1 p.2) :=
    (hpair.summable.mul_right M).of_norm_bounded fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn p)]
      exact mul_le_mul_of_nonneg_left (abs_pottsCPCavityCondExp_le hq G D hβ0 hβ1 p.1 p.2) (hw_nn p)
  have hs_f2 : Summable (fun p => w p * φ) := hpair.summable.mul_right φ
  have hdiff_tsum : pottsCPBetheFunctional d G D β ω - φ =
      ∑' p : ℕ × ℕ, w p * (pottsCPCavityCondExp d G D β p.1 p.2 - φ) := by
    have hphi_tsum : ∑' p : ℕ × ℕ, w p * φ = φ := by simpa using (hpair.mul_right φ).tsum_eq
    change (∑' p : ℕ × ℕ, w p * pottsCPCavityCondExp d G D β p.1 p.2) - φ = _
    conv_lhs => rw [← hphi_tsum]
    rw [← hs_f1.tsum_sub hs_f2]
    exact tsum_congr fun p => by ring
  have hs_abs : Summable (fun p => ‖w p * (pottsCPCavityCondExp d G D β p.1 p.2 - φ)‖) :=
    hs_B.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn p)]
      exact mul_le_mul_of_nonneg_left (hcond_bd p.1 p.2) (hw_nn p)
  let g1 : ℕ × ℕ → ℝ := fun p => if p = (0, 0) then B * w p else 0
  let g2 : ℕ × ℕ → ℝ := fun p => if K₀ < p.1 + p.2 then B * w p else 0
  let g3 : ℕ × ℕ → ℝ := fun p => ErrGood * w p
  have hs_g1 : Summable g1 := summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp => by
    simp only [Finset.mem_singleton] at hp; simp [g1, hp]
  have hs_g2 : Summable g2 := (hpair.summable.mul_left B).of_nonneg_of_le
    (fun p => by dsimp only [g2]; split_ifs <;> [exact mul_nonneg hB_nn (hw_nn p); exact le_rfl])
    (fun p => by dsimp only [g2]; split_ifs <;> [exact le_rfl; exact mul_nonneg hB_nn (hw_nn p)])
  have hs_g3 : Summable g3 := hpair.summable.mul_left ErrGood
  have hpt_p : ∀ p : ℕ × ℕ,
      ‖w p * (pottsCPCavityCondExp d G D β p.1 p.2 - φ)‖ ≤ g1 p + g2 p + g3 p := fun p => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn p)]
    have hg1_nn : 0 ≤ g1 p := by
      dsimp only [g1]; split_ifs <;> [exact mul_nonneg hB_nn (hw_nn p); exact le_rfl]
    have hg2_nn : 0 ≤ g2 p := by
      dsimp only [g2]; split_ifs <;> [exact mul_nonneg hB_nn (hw_nn p); exact le_rfl]
    have hg3_nn : 0 ≤ g3 p := mul_nonneg hErrGood_nn (hw_nn p)
    by_cases hp0 : p = (0, 0)
    · have h1 : w p * |pottsCPCavityCondExp d G D β p.1 p.2 - φ| ≤ B * w p := by
        rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hcond_bd p.1 p.2) (hw_nn p)
      have hg1 : g1 p = B * w p := by simp [g1, hp0]
      linarith
    · by_cases hK : K₀ < p.1 + p.2
      · have h1 : w p * |pottsCPCavityCondExp d G D β p.1 p.2 - φ| ≤ B * w p := by
          rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hcond_bd p.1 p.2) (hw_nn p)
        have hg2 : g2 p = B * w p := by simp [g2, hK]
        linarith
      · have hxy1 : 1 ≤ p.1 + p.2 := by
          by_contra hlt
          have h0 : p.1 + p.2 = 0 := by omega
          exact hp0 (Prod.ext (by omega) (by omega))
        have h1 : w p * |pottsCPCavityCondExp d G D β p.1 p.2 - φ| ≤ ErrGood * w p := by
          rw [mul_comm ErrGood]
          exact mul_le_mul_of_nonneg_left (hgood_xy p.1 p.2 hxy1 (not_lt.mp hK)) (hw_nn p)
        dsimp only [g3]; linarith
  have htsum_g1 : ∑' p : ℕ × ℕ, g1 p = B * Real.exp (-2 * ω) := by
    rw [tsum_eq_single (0, 0) (fun p hp => by simp [g1, hp])]
    simp only [g1, ↓reduceIte, w, poissonPMF, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one, ← Real.exp_add]
    ring_nf
  have htsum_g2 : ∑' p : ℕ × ℕ, g2 p = B * poissonPairTail ω K₀ := by
    have hfun : g2 = fun p => B * (if K₀ < p.1 + p.2 then w p else 0) := funext fun p => by
      dsimp only [g2]; split_ifs <;> ring
    rw [hfun, tsum_mul_left]; rfl
  have htsum_g3 : ∑' p : ℕ × ℕ, g3 p = ErrGood := by
    simpa [g3] using (hpair.mul_left ErrGood).tsum_eq
  calc |pottsCPBetheFunctional d G D β ω - φ|
      = ‖∑' p : ℕ × ℕ, w p * (pottsCPCavityCondExp d G D β p.1 p.2 - φ)‖ := by
        rw [hdiff_tsum, Real.norm_eq_abs]
    _ ≤ ∑' p : ℕ × ℕ, ‖w p * (pottsCPCavityCondExp d G D β p.1 p.2 - φ)‖ :=
        norm_tsum_le_tsum_norm hs_abs
    _ ≤ ∑' p : ℕ × ℕ, (g1 p + g2 p + g3 p) :=
        hs_abs.tsum_le_tsum hpt_p ((hs_g1.add hs_g2).add hs_g3)
    _ = (∑' p : ℕ × ℕ, g1 p) + (∑' p : ℕ × ℕ, g2 p) + (∑' p : ℕ × ℕ, g3 p) := by
        rw [(hs_g1.add hs_g2).tsum_add hs_g3, hs_g1.tsum_add hs_g2]
    _ = B * Real.exp (-2 * ω) + B * poissonPairTail ω K₀ + ErrGood := by
        rw [htsum_g1, htsum_g2, htsum_g3]
    _ = _ := by dsimp only [ErrGood]; ring

/-- **Iterated Bethe-functional limit (Appendix A.3, Step 3)**: under vanishing exceptional mass
`𝔼[μ_G(S₀)] → 0` and vanishing Step-1 directed-edge message average, taking `n → ∞`, then `K₀ → ∞`,
then `ω → ∞` evaluates `liminf_{ω → ∞} liminf_{n → ∞} 𝔼[ℬ_CP(G; ω)] = φ_{d,q}(β)`. -/
theorem pottsCPBetheFunctional_liminf_eq_phi {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {L : ℕ → ℕ}
    (D : ∀ n, SimpleGraph (Fin n) → PottsBetheStateDecomp q n (L n))
    (hEx : Tendsto (fun n => ∫ G, pottsCPExceptionalMass d G (D n G) β ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0))
    (hMsg : Tendsto (fun n => ∫ G, pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0)) :
    Filter.liminf (fun ω : ℝ => Filter.liminf (fun n : ℕ =>
        ∫ G, pottsCPBetheFunctional d G (D n G) β ω ∂rrgMeasure d n)
      (admissibleFilter d)) atTop = (pottsPhi d q (β : ℂ)).re := by
  have : (admissibleFilter d).NeBot := neBot_admissibleFilter hd
  set φ : ℝ := (pottsPhi d q (β : ℂ)).re
  set M : ℝ := max |Real.log ((q : ℝ) * β ^ d)| |Real.log (q : ℝ)| + ((d : ℝ) / 2) * |Real.log β|
  set B : ℝ := M + |φ|
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hB_nn : 0 ≤ B := add_nonneg hM_nn (abs_nonneg φ)
  let F : ℝ → ℕ → ℝ := fun ω n => ∫ G, pottsCPBetheFunctional d G (D n G) β ω ∂rrgMeasure d n
  let ℓ : ℝ → ℝ := fun ω => Filter.liminf (F ω) (admissibleFilter d)
  have hℓ_bound : ∀ ω : ℝ, 0 < ω → |ℓ ω - φ| ≤ B * Real.exp (-2 * ω) := fun ω hω => by
    have hF_bd : ∀ᶠ n in admissibleFilter d, -M ≤ F ω n ∧ F ω n ≤ M := by
      filter_upwards [eventually_isProbabilityMeasure_rrgMeasure hd] with n hprob
      have habs : |F ω n| ≤ M := by
        calc |∫ G, pottsCPBetheFunctional d G (D n G) β ω ∂rrgMeasure d n|
            ≤ ∫ G, |pottsCPBetheFunctional d G (D n G) β ω| ∂rrgMeasure d n := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun G => pottsCPBetheFunctional d G (D n G) β ω)
          _ ≤ ∫ _G, M ∂rrgMeasure d n :=
              integral_mono Integrable.of_finite Integrable.of_finite
                (fun G => abs_pottsCPBetheFunctional_le hq G (D n G) hβ0 hβ1 hω.le)
          _ = M := by simp [integral_const, probReal_univ]
      exact abs_le.mp habs
    have hbdd : IsBoundedUnder (· ≥ ·) (admissibleFilter d) (F ω) :=
      ⟨-M, Filter.eventually_map.mpr (hF_bd.mono fun _ h => h.1)⟩
    have hcobdd : IsCoboundedUnder (· ≥ ·) (admissibleFilter d) (F ω) :=
      ⟨M, fun a ha => by
        have hhi : ∀ᶠ y in (admissibleFilter d).map (F ω), y ≤ M :=
          Filter.eventually_map.mpr (hF_bd.mono fun _ h => h.2)
        obtain ⟨y, hy1, hy2⟩ := (ha.and hhi).exists
        exact hy1.trans hy2⟩
    have hK_bd : ∀ K₀ : ℕ, |ℓ ω - φ| ≤ B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) :=
      fun K₀ => by
        let Cmsg : ℝ := ((d : ℝ) / ((q : ℝ) * β ^ d) + (d : ℝ) / β) *
          (2 * ((q : ℝ) * (β ^ d)⁻¹) ^ K₀) * ((d : ℝ) * (K₀ : ℝ))
        let errSeq : ℕ → ℝ := fun n =>
          2 * B * (∫ G, pottsCPExceptionalMass d G (D n G) β ∂rrgMeasure d n) +
          B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ)) +
          Cmsg * (∫ G, pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n)
        have herr_zero : Tendsto errSeq (admissibleFilter d) (𝓝 0) := by
          have h1 : Tendsto (fun n => 2 * B *
              ∫ G, pottsCPExceptionalMass d G (D n G) β ∂rrgMeasure d n)
              (admissibleFilter d) (𝓝 0) := by simpa using hEx.const_mul (2 * B)
          have h2 : Tendsto (fun n : ℕ =>
              B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ)))
              (admissibleFilter d) (𝓝 0) := by
            have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (admissibleFilter d) (𝓝 0) :=
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left
            have hmul := hinv.const_mul
              (B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2))
            rw [mul_zero] at hmul
            exact hmul.congr fun n => by rw [div_eq_mul_inv]; ring
          have h3 : Tendsto (fun n => Cmsg *
              ∫ G, pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n)
              (admissibleFilter d) (𝓝 0) := by simpa using hMsg.const_mul Cmsg
          simpa [errSeq] using (h1.add h2).add h3
        have hF_ev : ∀ᶠ n in admissibleFilter d,
            |F ω n - φ| ≤ B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) + errSeq n := by
          filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
            eventually_isProbabilityMeasure_rrgMeasure hd] with n hadm hprob
          have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
          let t0 : ℝ := B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) +
            B * (4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ))
          have hsub : F ω n - φ =
              ∫ G, (pottsCPBetheFunctional d G (D n G) β ω - φ) ∂rrgMeasure d n := by
            rw [integral_sub Integrable.of_finite Integrable.of_finite]
            simp [F, integral_const, probReal_univ]
          rw [hsub]
          calc |∫ G, (pottsCPBetheFunctional d G (D n G) β ω - φ) ∂rrgMeasure d n|
              ≤ ∫ G, |pottsCPBetheFunctional d G (D n G) β ω - φ| ∂rrgMeasure d n := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun G => pottsCPBetheFunctional d G (D n G) β ω - φ)
            _ ≤ ∫ G, (t0 + 2 * B * pottsCPExceptionalMass d G (D n G) β +
                  Cmsg * pottsCPDirEdgeMsgAvg d G (D n G) β) ∂rrgMeasure d n :=
                integral_mono_ae Integrable.of_finite Integrable.of_finite
                  ((ae_mem_prescribedDegreeSet_rrgMeasure d n).mono fun G hG => by
                    have hb := pottsCPBetheFunctional_sub_phi_bound (K₀ := K₀) hd hq hn1 hG
                      (D n G) hβ0 hβ1 hω.le
                    dsimp only [t0, φ, M, B, Cmsg] at hb ⊢; linarith)
            _ = B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) + errSeq n := by
                rw [integral_add (f := fun G => t0 + 2 * B * pottsCPExceptionalMass d G (D n G) β)
                    Integrable.of_finite Integrable.of_finite,
                  integral_add Integrable.of_finite Integrable.of_finite,
                  integral_const_mul, integral_const_mul, integral_const]
                simp only [probReal_univ, one_smul, t0, errSeq]; ring
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have hclose : ∀ᶠ n in admissibleFilter d,
            |F ω n - φ| ≤ B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) + δ := by
          filter_upwards [hF_ev, herr_zero.eventually (gt_mem_nhds hδ)] with n hfn hlt
          linarith
        have hlo : φ - (B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) + δ) ≤ ℓ ω :=
          Filter.le_liminf_of_le hcobdd (hclose.mono fun n hn => by linarith [(abs_le.mp hn).1])
        have hhi : ℓ ω ≤ φ + (B * (Real.exp (-2 * ω) + poissonPairTail ω K₀) + δ) :=
          Filter.liminf_le_of_frequently_le
            (hclose.mono fun n hn => by linarith [(abs_le.mp hn).2]).frequently hbdd
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlimK : Tendsto (fun K₀ : ℕ => B * (Real.exp (-2 * ω) + poissonPairTail ω K₀))
        atTop (𝓝 (B * Real.exp (-2 * ω))) := by
      simpa using ((poissonPairTail_tendsto_zero hω.le).const_add (Real.exp (-2 * ω))).const_mul B
    exact ge_of_tendsto' hlimK hK_bd
  have hℓ_tendsto : Tendsto ℓ atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hexp : Tendsto (fun ω : ℝ => B * Real.exp (-2 * ω)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ω : ℝ => Real.exp (-2 * ω)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      simpa using h1.const_mul B
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω1
    rw [Real.norm_eq_abs]; exact hℓ_bound ω (by linarith)
  exact hℓ_tendsto.liminf_eq

end Step3BetheLimit

/-! ### 3. Concentration Upgrade and Proof of Lemma 4.12 -/

section Lemma412

/-- **Concentration upgrade for Potts (`β ∈ (0, 1)`)**: mean convergence
`(1/n) 𝔼_{𝒢_{n,d}}[log Z_{G,q}(β)] → φ_{d,q}(β)` implies thermodynamic replica symmetry
`IsThermoRS (pottsKernel d q) d β` via switching concentration (`regular_logz_concentration`) and
`tendsto_rrg_le_of_expected_gap`. -/
theorem isThermoRS_potts_of_mean_tendsto {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmean : Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
        ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) :
    IsThermoRS (pottsKernel d q) d β := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  set φ : ℝ := (pottsPhi d q (β : ℂ)).re
  obtain ⟨c, hc, htail⟩ :=
    (regular_logz_concentration (by omega : 1 ≤ d) (by omega : 1 ≤ q) one_pos hβ0 hβ1.ne).2
  let X : ∀ n, RegPairing d n → ℝ := fun _ g => Real.log (pottsPartitionFnPairing g q (β : ℂ)).re
  let Y : ∀ n, SimpleGraph (Fin n) → ℝ := fun _ G => Real.log (pottsPartitionFn G q (β : ℂ)).re
  have hXY : ∀ n (g : RegPairing d n), SimpleGraph.IsSimplePairing g →
      X n g = Y n (SimpleGraph.pairingToSimpleGraph g) := fun n g hg => by
    simp only [X, Y, pottsPartitionFnPairing_eq_of_isSimplePairing hg q (β : ℂ)]
  have htail_neg : ∀ n ≥ 1, ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |(-X n g) - ∫ τ, (-X n τ) ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ)) := fun n hn u hu => by
    have hset : {g : RegPairing d n | u ≤ |(-X n g) - ∫ τ, (-X n τ) ∂cmMeasure d n|} =
        {g : RegPairing d n | u ≤ |X n g - ∫ τ, X n τ ∂cmMeasure d n|} := by
      ext g
      simp only [Set.mem_ofPred_eq, integral_neg, neg_sub_neg, abs_sub_comm]
    rw [hset]; exact htail n hn u hu
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hup_exp : ∀ᶠ n : ℕ in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Y n G ∂rrgMeasure d n ≤ (φ + ε) - 2 * (ε / 3) :=
    (hmean.eventually (gt_mem_nhds (by linarith : φ < (φ + ε) - 2 * (ε / 3)))).mono
      fun _ h => h.le
  have hlo_exp : ∀ᶠ n : ℕ in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, (-Y n G) ∂rrgMeasure d n ≤ (-φ + ε) - 2 * (ε / 3) := by
    filter_upwards [hmean.eventually (lt_mem_nhds (by linarith : φ - ε / 3 < φ))] with n hn
    rw [integral_neg, mul_neg]; linarith
  have hup := tendsto_rrg_le_of_expected_gap hd hXY hc htail hε3 hup_exp
  have hlo := tendsto_rrg_le_of_expected_gap hd
    (X := fun n g => -X n g) (Y := fun n G => -Y n G)
    (fun n g hg => congrArg Neg.neg (hXY n g hg)) hc htail_neg hε3 hlo_exp
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by
    have hR : (0 : ℝ) < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
    exact_mod_cast hR.ne'
  have hZpos : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      0 < (pottsPartitionFn G q (β : ℂ)).re := fun {n} G => by
    simp only [pottsPartitionFn, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact Finset.sum_pos (fun _ _ => pow_pos hβ0 _) Finset.univ_nonempty
  have hsum_zero : Tendsto (fun n : ℕ =>
      (1 - (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        Y n G / (n : ℝ) ≤ (φ + ε) - ε / 3}) +
      (1 - (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        (-Y n G) / (n : ℝ) ≤ (-φ + ε) - ε / 3})) (admissibleFilter d) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hup).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlo)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum_zero
  filter_upwards [eventually_isProbabilityMeasure_rrgMeasure hd] with n hprob
  let A₁ : Set (SimpleGraph (Fin n)) := {G | Y n G / (n : ℝ) ≤ (φ + ε) - ε / 3}
  let A₂ : Set (SimpleGraph (Fin n)) := {G | (-Y n G) / (n : ℝ) ≤ (-φ + ε) - ε / 3}
  let Bad : Set (SimpleGraph (Fin n)) := {G |
    ¬ (0 < (canonicalPartitionFn (pottsKernel d q) G (β : ℂ)).re ∧
      |Real.log (canonicalPartitionFn (pottsKernel d q) G (β : ℂ)).re / (n : ℝ) -
        ((pottsKernel d q).φ (β : ℂ)).re| < ε)}
  have hsub : Bad ⊆ (SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))ᶜ ∪ A₁ᶜ ∪ A₂ᶜ := by
    intro G hG
    by_cases hreg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)
    · by_cases h1 : G ∈ A₁
      · by_cases h2 : G ∈ A₂
        · exfalso; apply hG
          rw [← pottsPartitionFn_eq_canonical (by omega) hreg hdenC]
          refine ⟨hZpos G, ?_⟩
          have h1m : Y n G / (n : ℝ) ≤ (φ + ε) - ε / 3 := h1
          have h2m : (-Y n G) / (n : ℝ) ≤ (-φ + ε) - ε / 3 := h2
          rw [neg_div] at h2m
          change |Y n G / (n : ℝ) - φ| < ε
          rw [abs_lt]; constructor <;> linarith
        · exact Or.inr h2
      · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl hreg)
  have hcompl1 : (rrgMeasure d n).real A₁ᶜ = 1 - (rrgMeasure d n).real A₁ := by
    rw [probReal_compl_eq_one_sub (Set.toFinite A₁).measurableSet]
  have hcompl2 : (rrgMeasure d n).real A₂ᶜ = 1 - (rrgMeasure d n).real A₂ := by
    rw [probReal_compl_eq_one_sub (Set.toFinite A₂).measurableSet]
  calc (rrgMeasure d n).real Bad
      ≤ (rrgMeasure d n).real
          ((SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))ᶜ ∪ A₁ᶜ ∪ A₂ᶜ) :=
        measureReal_mono hsub
    _ ≤ (rrgMeasure d n).real ((SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))ᶜ ∪ A₁ᶜ) +
          (rrgMeasure d n).real A₂ᶜ := measureReal_union_le _ _
    _ ≤ (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))ᶜ +
          (rrgMeasure d n).real A₁ᶜ + (rrgMeasure d n).real A₂ᶜ :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ = (1 - (rrgMeasure d n).real A₁) + (1 - (rrgMeasure d n).real A₂) := by
        rw [rrgMeasure_real_prescribedDegreeSet_compl, zero_add, hcompl1, hcompl2]

/-- **Lemma 4.12 (`lem:potts-pointwise-rs-free-energy`)**: for every `d ≥ 3`, `q ≥ 2`, and
`β ∈ (0, 1]`, assuming the Coja-Oghlan–Perkins Bethe-state decomposition
(`CojaOghlanPerkins2019Hyp`), geometric replica symmetry `IsReplicaSymmetric (pottsKernel d q) d β`
implies both thermodynamic replica symmetry `IsThermoRS (pottsKernel d q) d β` and convergence of
the quenched free energy `n⁻¹ 𝔼[log Z_{G,q}(β)] → φ_{d,q}(β)`. -/
theorem potts_pointwise_rs_free_energy (hCP : CojaOghlanPerkins2019Hyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hRS : IsReplicaSymmetric (pottsKernel d q) d β) :
    IsThermoRS (pottsKernel d q) d β ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  rcases lt_or_eq_of_le hβ1 with hβlt | rfl
  · have hcov : Tendsto (fun n => ∫ G, covOpNorm (gibbsProb (pottsKernel d q) G β) / (n : ℝ)
        ∂rrgMeasure d n) (admissibleFilter d) (𝓝 0) :=
      isReplicaSymmetric_implies_covOpNorm (pottsKernel d q) hd β
        (Eventually.of_forall fun _ G => normConfigWeight_potts_re_nonneg d (by omega) G hβ0.le) hRS
    have hcov_nn : ∀ n, 0 ≤ ∫ G, covOpNorm (gibbsProb (pottsKernel d q) G β) / (n : ℝ)
        ∂rrgMeasure d n := fun n =>
      integral_nonneg fun G => div_nonneg (covOpNorm_nonneg _) (Nat.cast_nonneg n)
    obtain ⟨L, hL_top, hL_op⟩ := exists_slow_growth_of_tendsto_zero hcov_nn hcov
    obtain ⟨D, hEx, hEdge, hFree⟩ := hCP d q hd hq β hβ0 hβlt L hL_top
    have hMsg := step1_potts_directed_edge_message_avg hd hq hβ0 hβlt hL_op D hEdge
    have hLim := pottsCPBetheFunctional_liminf_eq_phi hd hq hβ0 hβlt D hEx hMsg
    rw [hLim] at hFree
    exact ⟨isThermoRS_potts_of_mean_tendsto hd hq hβ0 hβlt hFree, hFree⟩
  · have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hphi1 : (pottsPhi d q (1 : ℂ)).re = Real.log (q : ℝ) := by
      have h := pottsPhi_re_eq d hq zero_le_one
      rw [show ((q : ℝ) - 1 + 1) / (q : ℝ) = 1 by field_simp [hq0.ne']; ring, Real.log_one,
        mul_zero, add_zero] at h
      simpa only [Complex.ofReal_one] using h
    have hZ1 : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        (pottsPartitionFn G q (1 : ℂ)).re = (q : ℝ) ^ n := fun {n} G => by
      have hC : pottsPartitionFn G q (1 : ℂ) = (((q : ℝ) ^ n : ℝ) : ℂ) := by
        simp only [pottsPartitionFn, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Complex.ofReal_pow,
          Complex.ofReal_natCast]
      rw [hC, Complex.ofReal_re]
    have hdenC : (q : ℂ) - 1 + (1 : ℂ) ≠ 0 := by
      rw [sub_add_cancel]; exact Nat.cast_ne_zero.mpr (by omega)
    refine ⟨fun ε hε => ?_, ?_⟩
    · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
        eventually_isProbabilityMeasure_rrgMeasure hd] with n hadm hprob
      have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : {G : SimpleGraph (Fin n) |
            ¬ (0 < (canonicalPartitionFn (pottsKernel d q) G ((1 : ℝ) : ℂ)).re ∧
              |Real.log (canonicalPartitionFn (pottsKernel d q) G ((1 : ℝ) : ℂ)).re / (n : ℝ) -
                ((pottsKernel d q).φ ((1 : ℝ) : ℂ)).re| < ε)} ⊆
          (SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))ᶜ := by
        intro G hG hreg
        apply hG
        simp only [Complex.ofReal_one]
        rw [← pottsPartitionFn_eq_canonical (by omega) hreg hdenC, hZ1 G]
        refine ⟨pow_pos hq0 n, ?_⟩
        change |Real.log ((q : ℝ) ^ n) / (n : ℝ) - (pottsPhi d q (1 : ℂ)).re| < ε
        rw [hphi1, Real.log_pow, mul_div_cancel_left₀ _ hn_pos.ne', sub_self, abs_zero]
        exact hε
      exact (le_antisymm ((measureReal_mono hsub).trans_eq
        (rrgMeasure_real_prescribedDegreeSet_compl d n)) measureReal_nonneg).symm
    · simp only [Complex.ofReal_one]
      rw [hphi1]
      refine (tendsto_const_nhds (x := Real.log (q : ℝ))).congr' ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
        eventually_isProbabilityMeasure_rrgMeasure hd] with n hadm hprob
      have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      simp_rw [hZ1, Real.log_pow]
      rw [integral_const, probReal_univ, one_smul, one_div, inv_mul_cancel_left₀ hn_pos.ne']

end Lemma412

end Papers.arxiv_2610_40510
