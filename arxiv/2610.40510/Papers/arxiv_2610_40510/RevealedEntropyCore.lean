module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningConc
public import Papers.arxiv_2610_40510.PlantedPinningProfiles
public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.VariationalCore

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Revealed Entropy Core: Pinned Gibbs Laws, Edit-Lipschitz Bounds, and Step 1 Concentration

Core infrastructure and **Step 1** for **Lemma 4.20** (`lem:revealed-entropy-bound`, Appendix E.3)
and **Lemma 5.6** (`lem:exponential-overlap`, Section 5.2) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. **Kernel hypotheses and pinned Gibbs observables**: `SafeBetheKernel` (instantiated for both
   hardcore `α ∈ (0, 1/2)` and antiferromagnetic Potts `q ≥ 2, β ∈ (0, 1]`),
   `bernoulliBoolMeasure`, `revealMeasure`, `pinnedPartitionFn`, `pinnedFreeEnergy`,
   `pinnedLogLik`, `pinnedGibbsProb`, `bethePinningTerm`, `revealedBetheFunctional`, and
   `maxRevealedBethe`.
2. **Appendix E.3 Step 1**: global edit-Lipschitz bounds for `pinnedFreeEnergy`, `log 𝒵_G`, and
   `pinnedLogLik` across all supported partial-pairing realizations; `|log a_n(t)| = O(log(n + 1))`;
   the exponential upper tail for `ℓ_s`; and the uniform `O(n log(n + 1))` variance bound on
   partial pairings.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Kernel Hypotheses and Pinned Gibbs Definitions -/

section PinnedDefs

/-- Regularity and safe-spin hypotheses on a `BetheKernel Ω` at real parameter `t`, satisfied by
both hardcore (`α ∈ (0, 1/2)`) and antiferromagnetic Potts (`q ≥ 2`, `β ∈ (0, 1]`). -/
structure SafeBetheKernel {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (t : ℝ) : Prop where
  /-- Edge kernel `P(t)` is real-valued. -/
  P_real : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0
  /-- Vertex marginals `π_a(t)` are strictly positive. -/
  π_pos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re
  /-- Vertex marginals sum to `1`. -/
  π_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1
  /-- Normalized interaction entries `M_{ab}(t)` are nonnegative. -/
  M_nonneg : ∀ a b : Ω, 0 ≤ (bk.M (t : ℂ) a b).re
  /-- Consistency `P_{ab} = π_a π_b M_{ab}`. -/
  P_eq : ∀ a b : Ω, (bk.P (t : ℂ) a b).re =
    (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re
  /-- Row-sum normalization `∑_b M_{ab} π_b = 1`. -/
  M_row_sum : ∀ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1
  /-- Negative-semidefinite quadratic bound `ρᵀ M ρ ≤ 1` on `Δ_Ω`. -/
  quad_le_one : ∀ ρ : Ω → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a : Ω, ρ a = 1 →
    ∑ a : Ω, ∑ b : Ω, ρ a * ρ b * (bk.M (t : ℂ) a b).re ≤ 1
  /-- Positive-probability switching spin for distinct spins `b ≠ c`. -/
  exists_switch : ∃ p_sw : ℝ, 0 < p_sw ∧ ∀ b c : Ω, b ≠ c →
    ∃ a : Ω, p_sw ≤ (bk.P (t : ℂ) a b).re ∧ p_sw ≤ (bk.P (t : ℂ) a c).re
  /-- Existence of a universal safe spin `a₀` with `M_{a₀, a} > 0` for all `a`. -/
  exists_safe_spin : ∃ a₀ : Ω, ∀ a : Ω, 0 < (bk.M (t : ℂ) a₀ a).re

theorem SafeBetheKernel.nonempty {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) : Nonempty Ω :=
  let ⟨a₀, _⟩ := hk.exists_safe_spin; ⟨a₀⟩

theorem SafeBetheKernel.π_nonneg {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a : Ω) : 0 ≤ (bk.π (t : ℂ) a).re := (hk.π_pos a).le

theorem SafeBetheKernel.π_le_one {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a : Ω) : (bk.π (t : ℂ) a).re ≤ 1 :=
  (Finset.single_le_sum (fun b _ => hk.π_nonneg b) (Finset.mem_univ a)).trans_eq hk.π_sum

theorem SafeBetheKernel.M_symm {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (_hk : SafeBetheKernel bk t) (a b : Ω) : (bk.M (t : ℂ) a b).re = (bk.M (t : ℂ) b a).re :=
  congrArg Complex.re (bk.M_symm (t : ℂ) a b)

theorem SafeBetheKernel.partialEdgeWeight_nonneg {d n : ℕ} {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (g : RegPairing d n)
    (σ : Fin n → Ω) : 0 ≤ partialEdgeWeight bk g t σ :=
  Finset.prod_nonneg fun e _ => by induction e using Sym2.ind with | _ _ _ => exact hk.M_nonneg _ _

theorem SafeBetheKernel.partialConfigWeight_nonneg {d n : ℕ} {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (g : RegPairing d n)
    (σ : Fin n → Ω) : 0 ≤ partialConfigWeight bk g t σ :=
  mul_nonneg (Finset.prod_nonneg fun v _ => hk.π_nonneg (σ v)) (hk.partialEdgeWeight_nonneg g σ)

theorem SafeBetheKernel.partialPartitionFn_pos {d n : ℕ} {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (g : RegPairing d n) :
    0 < partialPartitionFn bk g t := by
  obtain ⟨a₀, ha₀⟩ := hk.exists_safe_spin
  have hcw : 0 < partialConfigWeight bk g t (fun _ => a₀) :=
    mul_pos (Finset.prod_pos fun _ _ => hk.π_pos a₀)
      (Finset.prod_pos fun e _ => by induction e using Sym2.ind with | _ _ _ => exact ha₀ a₀)
  exact lt_of_lt_of_le hcw (Finset.single_le_sum
    (fun σ _ => hk.partialConfigWeight_nonneg g σ) (Finset.mem_univ (fun _ => a₀)))

/-- Hardcore kernel at `α ∈ (0, 1/2)` satisfies `SafeBetheKernel` (with safe spin `false`). -/
theorem safeBetheKernel_hardcore (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    SafeBetheKernel (hardcoreKernel d) α := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have hπ : ∀ a : Bool, ((hardcoreKernel d).π (α : ℂ) a).re = if a then α else 1 - α := fun a => by
    cases a <;> simp [hardcoreKernel_π_false, hardcoreKernel_π_true]
  have hM : ∀ a b : Bool, ((hardcoreKernel d).M (α : ℂ) a b).re =
      match a, b with
      | false, false => (1 - 2 * α) / (1 - α) ^ 2
      | true, true => 0
      | _, _ => 1 / (1 - α) := fun a b => by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    have h1C : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast h1α.ne'
    cases a <;> cases b
    · rw [show (hardcoreKernel d).M (α : ℂ) false false =
          (((1 - 2 * α) / (1 - α) ^ 2 : ℝ) : ℂ) by
        rw [BetheKernel.M, hardcoreKernel_π_false]; simp only [hardcoreKernel]; push_cast; ring,
        Complex.ofReal_re]
    · rw [show (hardcoreKernel d).M (α : ℂ) false true = ((1 / (1 - α) : ℝ) : ℂ) by
        rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        simp only [hardcoreKernel]; push_cast; field_simp [hαC, h1C], Complex.ofReal_re]
    · rw [show (hardcoreKernel d).M (α : ℂ) true false = ((1 / (1 - α) : ℝ) : ℂ) by
        rw [BetheKernel.M_symm, BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        simp only [hardcoreKernel]; push_cast; field_simp [hαC, h1C], Complex.ofReal_re]
    · simp [BetheKernel.M, hardcoreKernel]
  have hP : ∀ a b : Bool, ((hardcoreKernel d).P (α : ℂ) a b).re =
      match a, b with | false, false => 1 - 2 * α | true, true => 0 | _, _ => α := fun a b => by
    cases a <;> cases b <;> simp [hardcoreKernel]
  refine ⟨fun a b => by cases a <;> cases b <;> simp [hardcoreKernel],
    fun a => by rw [hπ a]; cases a <;> simp <;> linarith,
    by simp [hπ], fun a b => by rw [hM a b]; cases a <;> cases b <;> positivity,
    fun a b => by rw [hP a b, hπ a, hπ b, hM a b]; cases a <;> cases b <;> simp <;>
      field_simp [h1α.ne'],
    fun a => by
      simp only [Fintype.sum_bool, hM, hπ]; cases a <;> simp <;> field_simp [h1α.ne']; ring,
    fun ρ _ hρs => by
      simp only [Fintype.sum_bool, hM] at hρs ⊢; rw [show ρ false = 1 - ρ true by linarith]
      have hdiff : 1 - ((1 - ρ true) * ((1 - ρ true) * ((1 - 2 * α) / (1 - α) ^ 2)) +
          (1 - ρ true) * (ρ true * (1 / (1 - α))) +
          (ρ true * ((1 - ρ true) * (1 / (1 - α))) + ρ true * (ρ true * 0))) =
          (ρ true - α) ^ 2 / (1 - α) ^ 2 := by field_simp [h1α.ne']; ring
      linarith [show 0 ≤ (ρ true - α) ^ 2 / (1 - α) ^ 2 by positivity],
    ⟨min (1 - 2 * α) α, lt_min h12α hα0, fun b c _ => ⟨false,
      by rw [hP false b]; cases b <;> simp, by rw [hP false c]; cases c <;> simp⟩⟩,
    ⟨false, fun a => by rw [hM false a]; cases a <;> positivity⟩⟩

/-- Antiferromagnetic Potts kernel (`q ≥ 2`, `β ∈ (0, 1]`) satisfies `SafeBetheKernel`. -/
theorem safeBetheKernel_potts (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : SafeBetheKernel (pottsKernel d q) β := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hdenR : 0 < (q : ℝ) - 1 + β := by linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hπ : ∀ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ) := fun a => by
    rw [pottsKernel_π d (by omega) hdenC a,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hM : ∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re =
      (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) := fun a b => by
    rw [pottsKernel_M d (by omega) hdenC a b,
      show (q : ℂ) * (if a = b then (β : ℂ) else 1) / ((q : ℂ) - 1 + (β : ℂ)) =
        (((q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) by
        split_ifs <;> push_cast <;> rfl, Complex.ofReal_re]
  have hP : ∀ a b : Fin q, (pottsKernel d q).P (β : ℂ) a b =
      (((if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β)) : ℝ) : ℂ) := fun a b => by
    simp only [pottsKernel]; split_ifs <;> push_cast <;> rfl
  refine ⟨fun a b => by rw [hP a b, Complex.ofReal_im],
    fun a => by rw [hπ a]; positivity,
    by simp only [hπ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
       exact mul_one_div_cancel hqpos.ne',
    fun a b => by rw [hM a b]; split_ifs <;> positivity,
    fun a b => by
      rw [hP a b, Complex.ofReal_re, hπ a, hπ b, hM a b]
      field_simp [hqpos.ne', hdenR.ne'],
    fun a => by
      simp_rw [hM a, hπ]
      have hsum : (∑ b : Fin q, if a = b then β else (1 : ℝ)) = (q : ℝ) - 1 + β := by
        rw [show (∑ b : Fin q, if a = b then β else (1 : ℝ)) =
            (∑ b : Fin q, if b = a then β - 1 else 0) + ∑ _b : Fin q, (1 : ℝ) by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by by_cases h : a = b <;> simp [h, eq_comm]]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one]; ring
      rw [show ∑ b : Fin q, (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) * (1 / (q : ℝ)) =
          (∑ b : Fin q, if a = b then β else (1 : ℝ)) / ((q : ℝ) - 1 + β) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by field_simp [hqpos.ne'],
        hsum, div_self hdenR.ne'],
    fun ρ _ hρs => by
      have hcs : (1 : ℝ) ≤ (q : ℝ) * ∑ a : Fin q, ρ a ^ 2 := by
        simpa [hρs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q => (1 : ℝ)) ρ
      have hquad_eq : ∑ a : Fin q, ∑ b : Fin q, ρ a * ρ b * ((pottsKernel d q).M (β : ℂ) a b).re =
          (q : ℝ) / ((q : ℝ) - 1 + β) * (1 - (1 - β) * ∑ a : Fin q, ρ a ^ 2) := by
        have hterm : ∀ a b : Fin q, ρ a * ρ b * ((q : ℝ) * (if a = b then β else 1) /
            ((q : ℝ) - 1 + β)) = (q : ℝ) / ((q : ℝ) - 1 + β) *
            (ρ a * ρ b - (1 - β) * (if b = a then ρ a ^ 2 else 0)) := fun a b => by
          by_cases h : a = b
          · subst h; simp only [↓reduceIte]; ring
          · simp only [h, Ne.symm h, ↓reduceIte]; ring
        simp_rw [hM, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [show ∑ a : Fin q, ∑ b : Fin q, (if b = a then ρ a ^ 2 else 0) =
            ∑ a : Fin q, ρ a ^ 2 from Finset.sum_congr rfl fun a _ => by simp]
        simp only [hρs, mul_one]
      rw [hquad_eq, div_mul_eq_mul_div, div_le_one hdenR]; nlinarith,
    ⟨β / ((q : ℝ) * ((q : ℝ) - 1 + β)), by positivity, fun b c _ => ⟨b,
      by rw [hP b b, Complex.ofReal_re]; simp,
      by rw [hP b c, Complex.ofReal_re]; split_ifs
         · exact le_rfl
         · exact div_le_div_of_nonneg_right hβ1 (by positivity)⟩⟩,
    ⟨⟨0, by omega⟩, fun a => by rw [hM]; split_ifs <;> positivity⟩⟩

/-- Bernoulli-`s` probability measure on `Bool` (`true` with probability `s`). -/
@[expose] noncomputable def bernoulliBoolMeasure (s : ℝ) : Measure Bool :=
  ENNReal.ofReal s • Measure.dirac true + ENNReal.ofReal (1 - s) • Measure.dirac false

theorem isProbabilityMeasure_bernoulliBoolMeasure {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure s) := by
  constructor
  simp only [bernoulliBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hs0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem bernoulliBoolMeasure_real_true {s : ℝ} (hs0 : 0 ≤ s) :
    (bernoulliBoolMeasure s).real {true} = s := by
  rw [Measure.real, bernoulliBoolMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  simp [ENNReal.toReal_ofReal hs0]

theorem bernoulliBoolMeasure_real_false {s : ℝ} (hs1 : s ≤ 1) :
    (bernoulliBoolMeasure s).real {false} = 1 - s := by
  rw [Measure.real, bernoulliBoolMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  simp [ENNReal.toReal_ofReal (show 0 ≤ 1 - s by linarith)]

/-- Independent Bernoulli-`s` reveal-indicator law on `Fin n → Bool`. -/
@[expose] noncomputable def revealMeasure (n : ℕ) (s : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n => bernoulliBoolMeasure s)

theorem isProbabilityMeasure_revealMeasure (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsProbabilityMeasure (revealMeasure n s) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  unfold revealMeasure; infer_instance

/-- Pinned normalized partition function `𝒵_G(σ_U)` on a partial pairing `g` (Appendix E.3). -/
@[expose] noncomputable def pinnedPartitionFn {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) (ξ : Fin n → Bool) : ℝ :=
  ∑ ς ∈ Finset.univ.filter (fun ς : Fin n → Ω => ∀ v : Fin n, ξ v = true → ς v = σ v),
    partialConfigWeight bk g t ς

/-- Combined revealed free energy `F = log 𝒵_G + ℓ_s = log(𝒵_G(σ_U) / ∏_{v ∈ U} π_{σ_v})`
(Appendix E.3, Step 1). -/
@[expose] noncomputable def pinnedFreeEnergy {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (t : ℝ) (x : RegPairing d n × (Fin n → Ω) × (Fin n → Bool)) : ℝ :=
  Real.log (pinnedPartitionFn bk x.1 t x.2.1 x.2.2) -
    ∑ v ∈ Finset.univ.filter (fun v : Fin n => x.2.2 v = true),
      Real.log ((bk.π (t : ℂ) (x.2.1 v)).re)

/-- Pinned log-likelihood ratio `ℓ_s = log μ_G(σ_U) - ∑_{v ∈ U} log π_{σ_v} = F - log 𝒵_G`
(Section 4.3, Eq. 29). -/
@[expose] noncomputable def pinnedLogLik {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (t : ℝ) (x : RegPairing d n × (Fin n → Ω) × (Fin n → Bool)) : ℝ :=
  pinnedFreeEnergy bk t x - Real.log (partialPartitionFn bk x.1 t)

/-- Conditional Gibbs law `μ_g(· | σ_U)` given revealed spins on `U = {v | ξ v = true}`. -/
@[expose] noncomputable def pinnedGibbsProb {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) (ξ : Fin n → Bool)
    (ς : Fin n → Ω) : ℝ :=
  if pinnedPartitionFn bk g t σ ξ = 0 then 1 / (Fintype.card (Fin n → Ω) : ℝ)
  else if ∀ v : Fin n, ξ v = true → ς v = σ v then
    partialConfigWeight bk g t ς / pinnedPartitionFn bk g t σ ξ
  else 0

/-- Variational pinning penalty `𝔼_ν[∑_a π_a ((M μ)_a - 1)²]` in Lemma 4.20 (Eq. 29). -/
@[expose] noncomputable def bethePinningTerm {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) (ν : ProbabilityMeasure (Simplex Ω)) : ℝ :=
  ∫ μ : Simplex Ω,
    (∑ a : Ω, (bk.π (t : ℂ) a).re * ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2)
    ∂(ν : Measure (Simplex Ω))

/-- Revealed Bethe functional `ℬ_{k,t}(ν) + k s 𝔼_ν[∑_a π_a ((M μ)_a - 1)²]` (Eq. 29). -/
@[expose] noncomputable def revealedBetheFunctional {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (k : ℕ) (t s : ℝ) (ν : ProbabilityMeasure (Simplex Ω)) : ℝ :=
  betheFunctionalInt bk k t ν + (k : ℝ) * s * bethePinningTerm bk t ν

/-- Variational maximum of `revealedBetheFunctional` over `𝒫_{π(t)}` (RHS of Eq. 29). -/
@[expose] noncomputable def maxRevealedBethe {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (d : ℕ) (t s : ℝ) : ℝ :=
  sSup (revealedBetheFunctional bk d t s '' CavityMessageDist (fun a => (bk.π (t : ℂ) a).re))

theorem pinnedPartitionFn_pos_of_pos {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) {g : RegPairing d n}
    {σ : Fin n → Ω} (hσ : 0 < partialConfigWeight bk g t σ) (ξ : Fin n → Bool) :
    0 < pinnedPartitionFn bk g t σ ξ :=
  lt_of_lt_of_le hσ (Finset.single_le_sum (fun ς _ => hk.partialConfigWeight_nonneg g ς)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun _ _ => rfl⟩))

theorem pinnedPartitionFn_false {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) :
    pinnedPartitionFn bk g t σ (fun _ => false) = partialPartitionFn bk g t := by
  simp [pinnedPartitionFn, partialPartitionFn]

end PinnedDefs

/-! ### 2. Step 1 of Appendix E.3: Global Edit-Lipschitz Bounds and Concentration -/

section Step1EditLipschitz

/-- Single unordered vertex-pair interaction factor `M_{ς_u, ς_v}(t)`. -/
@[expose] noncomputable def partialEdgeWt {n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) (ς : Fin n → Ω) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => (bk.M (t : ℂ) (ς u) (ς v)).re,
    fun _ _ => congrArg Complex.re (bk.M_symm (t : ℂ) _ _)⟩

/-- `partialEdgeWeight` depends on the pairing `g` only through its edge multiplicities. -/
theorem partialEdgeWeight_eq_prod_edgeMult {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (ς : Fin n → Ω) :
    partialEdgeWeight bk g t ς =
      ∏ e : Sym2 (Fin n), partialEdgeWt bk t ς e ^ edgeMult g e := by
  unfold partialEdgeWeight edgeMult
  rw [← Finset.prod_fiberwise_of_maps_to (s := partialPairingEdges g) (t := Finset.univ)
    (g := Sym2.map Sigma.fst) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun h hh => ?_
  have hmap : Sym2.map Sigma.fst h = e := (Finset.mem_filter.mp hh).2
  induction h using Sym2.ind with | _ x y =>
    rw [← hmap]; rfl

private noncomputable def outsideConfigWeight {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (S : Finset (Fin n)) (ς : Fin n → Ω) : ℝ :=
  (∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (ς v)).re) *
    ∏ e ∈ Finset.univ.filter (fun e : Sym2 (Fin n) => ∀ v ∈ S, v ∉ e),
      partialEdgeWt bk t ς e ^ edgeMult g e

private noncomputable def pinnedPartitionFnOutside {d n : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ)
    (σ : Fin n → Ω) (ξ : Fin n → Bool) (S : Finset (Fin n)) (a₀ : Ω) : ℝ :=
  ∑ ς ∈ Finset.univ.filter (fun ς : Fin n → Ω =>
      (∀ v ∈ S, ς v = a₀) ∧ (∀ v : Fin n, v ∉ S → ξ v = true → ς v = σ v)),
    outsideConfigWeight bk g t S ς

private lemma sum_edgeMult_touching_le {d n : ℕ} {g : RegPairing d n} (hg : IsPartialPairing g)
    (S : Finset (Fin n)) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin n) => ∃ v ∈ S, v ∈ e), edgeMult g e ≤ d * #S := by
  let E_in := Finset.univ.filter (fun e : Sym2 (Fin n) => ∃ v ∈ S, v ∈ e)
  let H_in := (partialPairingEdges g).filter fun h => Sym2.map Sigma.fst h ∈ E_in
  have hsum : ∑ e ∈ E_in, edgeMult g e = #H_in := by
    symm
    refine (Finset.card_eq_sum_card_fiberwise (f := Sym2.map Sigma.fst) (s := H_in) (t := E_in)
      (fun h hh => (Finset.mem_filter.mp hh).2)).trans (Finset.sum_congr rfl fun e he => ?_)
    simp only [edgeMult, H_in, Finset.filter_filter]
    congr 1; ext h; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, h3 ▸ he, h3⟩⟩
  let halfS : Finset (RegHalfEdge d n) := Finset.univ.filter fun x => x.1 ∈ S
  have hsub : H_in ⊆ halfS.image (fun x => s(x, g x)) := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hmem, hin⟩
    rcases mem_partialPairingEdges_iff.mp hmem with ⟨x, hne, rfl⟩
    rcases (Finset.mem_filter.mp hin).2 with ⟨v, hvS, hve⟩
    change v ∈ s(x.1, (g x).1) at hve
    rcases Sym2.mem_iff.mp hve with hvx | hvx
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx ▸ hvS⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨g x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx ▸ hvS⟩,
        by rw [hg x, Sym2.eq_swap]⟩
  have hcard_halfS : #halfS = d * #S := by
    rw [show halfS = S.sigma (fun _ => Finset.univ) by ext ⟨v, i⟩; simp [halfS],
      Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]
  rw [hsum]
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq hcard_halfS

private lemma card_unpinned_neighbors_le {d n : ℕ} {g : RegPairing d n} (hg : IsPartialPairing g)
    (S : Finset (Fin n)) (ξ : Fin n → Bool) :
    #(Finset.univ.filter fun w : Fin n => w ∉ S ∧ ξ w = false ∧ ∃ v ∈ S, 0 < edgeMult g s(v, w)) ≤
      d * #S := by
  let halfS : Finset (RegHalfEdge d n) := Finset.univ.filter fun x => x.1 ∈ S
  have hsub : (Finset.univ.filter fun w : Fin n =>
        w ∉ S ∧ ξ w = false ∧ ∃ v ∈ S, 0 < edgeMult g s(v, w)) ⊆
      halfS.image (fun x => (g x).1) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨_, _, v, hvS, hpos⟩
    obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hh with ⟨hmem, hmap⟩
    rcases mem_partialPairingEdges_iff.mp hmem with ⟨x, _, rfl⟩
    change s(x.1, (g x).1) = s(v, w) at hmap
    rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hvS⟩, h2⟩
    · exact Finset.mem_image.mpr ⟨g x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ hvS⟩,
        by rw [hg x]; exact h1⟩
  have hcard_halfS : #halfS = d * #S := by
    rw [show halfS = S.sigma (fun _ => Finset.univ) by ext ⟨v, i⟩; simp [halfS],
      Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq hcard_halfS

private lemma card_filter_agree_outside_le {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (T : Finset (Fin n)) (τ₀ : Fin n → Ω) :
    #(Finset.univ.filter fun σ : Fin n → Ω => ∀ v, v ∉ T → σ v = τ₀ v) ≤
      (Fintype.card Ω) ^ #T := by
  let f : (Fin n → Ω) → (T → Ω) := fun σ v => σ v.1
  have hinj : Set.InjOn f ((Finset.univ.filter fun σ : Fin n → Ω => ∀ v, v ∉ T → σ v = τ₀ v) :
      Set (Fin n → Ω)) := fun σ₁ h₁ σ₂ h₂ hfeq => by
    funext v
    by_cases hv : v ∈ T
    · exact congrFun hfeq ⟨v, hv⟩
    · rw [(Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2 v hv,
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 v hv]
  calc #(Finset.univ.filter fun σ : Fin n → Ω => ∀ v, v ∉ T → σ v = τ₀ v)
      = #((Finset.univ.filter fun σ : Fin n → Ω => ∀ v, v ∉ T → σ v = τ₀ v).image f) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ : Finset (T → Ω)) := Finset.card_le_card (Finset.subset_univ _)
    _ = (Fintype.card Ω) ^ #T := by simp

private lemma pinnedPartitionFn_sdiff_bounds {d : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    ∃ (a₀ : Ω) (C₀ : ℝ), 0 < C₀ ∧
      ∀ {n : ℕ} {g : RegPairing d n} (_hg : IsPartialPairing g) {σ : Fin n → Ω}
        (_hσ : 0 < partialConfigWeight bk g t σ) (ξ : Fin n → Bool) (S : Finset (Fin n)),
        0 < pinnedPartitionFnOutside bk g t σ ξ S a₀ ∧
        |Real.log (pinnedPartitionFn bk g t σ ξ) -
          Real.log (pinnedPartitionFnOutside bk g t σ ξ S a₀)| ≤ C₀ * (#S : ℝ) := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨a₀, ha₀⟩ := hk.exists_safe_spin
  let π_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a : Ω => (bk.π (t : ℂ) a).re
  have hπ_min_pos : 0 < π_min := (Finset.lt_inf'_iff _).mpr fun a _ => hk.π_pos a
  have hπ_min_le : ∀ a : Ω, π_min ≤ (bk.π (t : ℂ) a).re := fun a =>
    Finset.inf'_le (f := fun a : Ω => (bk.π (t : ℂ) a).re) (Finset.mem_univ a)
  have hπ_min_le1 : π_min ≤ 1 := (hπ_min_le a₀).trans (hk.π_le_one a₀)
  let M_max : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun p : Ω × Ω =>
    (bk.M (t : ℂ) p.1 p.2).re)
  have hM_max_ge1 : 1 ≤ M_max := le_max_left _ _
  have hM_max_pos : 0 < M_max := lt_of_lt_of_le zero_lt_one hM_max_ge1
  have hM_le_max : ∀ a b : Ω, (bk.M (t : ℂ) a b).re ≤ M_max := fun a b =>
    (Finset.le_sup' (f := fun p : Ω × Ω => (bk.M (t : ℂ) p.1 p.2).re)
      (Finset.mem_univ (a, b))).trans (le_max_right _ _)
  let S_pos : Finset (Ω × Ω) := Finset.univ.filter fun p => 0 < (bk.M (t : ℂ) p.1 p.2).re
  have hS_pos_ne : S_pos.Nonempty := ⟨(a₀, a₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀ a₀⟩⟩
  let m₀ : ℝ := min 1 (S_pos.inf' hS_pos_ne fun p => (bk.M (t : ℂ) p.1 p.2).re)
  have hm₀_pos : 0 < m₀ :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun p hp => (Finset.mem_filter.mp hp).2)
  have hm₀_le1 : m₀ ≤ 1 := min_le_left _ _
  have hm₀_le : ∀ a b : Ω, 0 < (bk.M (t : ℂ) a b).re → m₀ ≤ (bk.M (t : ℂ) a b).re := fun a b h =>
    (min_le_right _ _).trans (Finset.inf'_le (f := fun p : Ω × Ω => (bk.M (t : ℂ) p.1 p.2).re)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), h⟩))
  have hm₀_ratio_le1 : m₀ / M_max ≤ 1 := (div_le_one hM_max_pos).mpr (hm₀_le1.trans hM_max_ge1)
  let qR : ℝ := (Fintype.card Ω : ℝ)
  have hqR_ge1 : 1 ≤ qR := Nat.one_le_cast.mpr Fintype.card_pos
  let K_up : ℝ := qR * M_max ^ d
  have hK_up_ge1 : 1 ≤ K_up := one_le_mul_of_one_le_of_one_le hqR_ge1 (one_le_pow₀ hM_max_ge1)
  let c_lo : ℝ := π_min ^ (d + 1) * m₀ ^ d * (m₀ / M_max) ^ (d ^ 2) / qR ^ d
  have hc_lo_pos : 0 < c_lo := by positivity
  have hc_lo_le1 : c_lo ≤ 1 := by
    refine (div_le_one (by positivity)).mpr ?_
    calc π_min ^ (d + 1) * m₀ ^ d * (m₀ / M_max) ^ (d ^ 2)
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (pow_le_one₀ hπ_min_pos.le hπ_min_le1)
            (pow_le_one₀ hm₀_pos.le hm₀_le1) (by positivity) zero_le_one)
          (pow_le_one₀ (by positivity) hm₀_ratio_le1) (by positivity) (by norm_num)
      _ ≤ qR ^ d := by rw [one_mul, one_mul]; exact one_le_pow₀ hqR_ge1
  let C₀ : ℝ := max (Real.log K_up) (-Real.log c_lo) + 1
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 ≤ Real.log K_up := Real.log_nonneg hK_up_ge1
    linarith [le_max_left (Real.log K_up) (-Real.log c_lo)]
  refine ⟨a₀, C₀, hC₀_pos, fun {n} {g} hg {σ} hσ ξ S => ?_⟩
  let E_in := Finset.univ.filter (fun e : Sym2 (Fin n) => ∃ v ∈ S, v ∈ e)
  let E_out := Finset.univ.filter (fun e : Sym2 (Fin n) => ∀ v ∈ S, v ∉ e)
  let F_pin := Finset.univ.filter (fun ς : Fin n → Ω => ∀ v : Fin n, ξ v = true → ς v = σ v)
  let F_out := Finset.univ.filter (fun ς : Fin n → Ω =>
    (∀ v ∈ S, ς v = a₀) ∧ (∀ v : Fin n, v ∉ S → ξ v = true → ς v = σ v))
  have hE_part : ∀ f : Sym2 (Fin n) → ℝ,
      ∏ e : Sym2 (Fin n), f e = (∏ e ∈ E_in, f e) * ∏ e ∈ E_out, f e := fun f => by
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun e _ h1 h2 => by
      rcases h1 with ⟨v, hvS, hve⟩; exact h2 v hvS hve)]
    refine Finset.prod_congr (by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases h : ∃ v ∈ S, v ∈ e
      · exact Or.inl h
      · exact Or.inr (by push Not at h; exact h)) fun _ _ => rfl
  have hV_part : ∀ f : Fin n → ℝ,
      ∏ v : Fin n, f v = (∏ v ∈ S, f v) * ∏ v ∈ Finset.univ \ S, f v := fun f =>
    (Finset.prod_mul_prod_compl S f).symm
  have hsum_in : ∑ e ∈ E_in, edgeMult g e ≤ d * #S := sum_edgeMult_touching_le hg S
  have hw_nn : ∀ (ς : Fin n → Ω) (e : Sym2 (Fin n)), 0 ≤ partialEdgeWt bk t ς e := fun ς e => by
    induction e using Sym2.ind with | _ u v => exact hk.M_nonneg _ _
  have hw_le : ∀ (ς : Fin n → Ω) (e : Sym2 (Fin n)), partialEdgeWt bk t ς e ≤ M_max := fun ς e => by
    induction e using Sym2.ind with | _ u v => exact hM_le_max _ _
  have hout_nn : ∀ ς : Fin n → Ω, 0 ≤ outsideConfigWeight bk g t S ς := fun ς =>
    mul_nonneg (Finset.prod_nonneg fun v _ => hk.π_nonneg _)
      (Finset.prod_nonneg fun e _ => pow_nonneg (hw_nn ς e) _)
  -- Upper bound: pinnedPartitionFn ≤ K_up ^ #S * pinnedPartitionFnOutside
  have h_upper : pinnedPartitionFn bk g t σ ξ ≤
      K_up ^ #S * pinnedPartitionFnOutside bk g t σ ξ S a₀ := by
    let proj : (Fin n → Ω) → (Fin n → Ω) := fun ς v => if v ∈ S then a₀ else ς v
    have hproj_mem : ∀ ς ∈ F_pin, proj ς ∈ F_out := fun ς hς =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [proj, hv],
        fun v hv hξ => by simp [proj, hv, (Finset.mem_filter.mp hς).2 v hξ]⟩
    have hpt_up : ∀ ς : Fin n → Ω,
        partialConfigWeight bk g t ς ≤ M_max ^ (d * #S) * outsideConfigWeight bk g t S (proj ς) :=
      fun ς => by
        have hV : ∏ v : Fin n, (bk.π (t : ℂ) (ς v)).re ≤
            ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (proj ς v)).re := by
          rw [hV_part]
          have h1 : ∏ v ∈ S, (bk.π (t : ℂ) (ς v)).re ≤ 1 :=
            (Finset.prod_le_prod₀ (fun v _ => hk.π_nonneg _) fun v _ => hk.π_le_one _).trans_eq
              Finset.prod_const_one
          have h2 : ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (ς v)).re =
              ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (proj ς v)).re :=
            Finset.prod_congr rfl fun v hv => by simp [proj, (Finset.mem_sdiff.mp hv).2]
          rw [h2]; exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => hk.π_nonneg _) h1
        have hE : partialEdgeWeight bk g t ς ≤ M_max ^ (d * #S) *
            ∏ e ∈ E_out, partialEdgeWt bk t (proj ς) e ^ edgeMult g e := by
          rw [partialEdgeWeight_eq_prod_edgeMult, hE_part]
          have hEin : ∏ e ∈ E_in, partialEdgeWt bk t ς e ^ edgeMult g e ≤ M_max ^ (d * #S) :=
            ((Finset.prod_le_prod₀ (fun e _ => pow_nonneg (hw_nn ς e) _)
                fun e _ => pow_le_pow_left₀ (hw_nn ς e) (hw_le ς e) _).trans_eq
              (Finset.prod_pow_eq_pow_sum _ _ _)).trans (pow_le_pow_right₀ hM_max_ge1 hsum_in)
          have hEout : ∏ e ∈ E_out, partialEdgeWt bk t ς e ^ edgeMult g e =
              ∏ e ∈ E_out, partialEdgeWt bk t (proj ς) e ^ edgeMult g e :=
            Finset.prod_congr rfl fun e he => by
              congr 1
              induction e using Sym2.ind with | _ u v =>
                have hu : u ∉ S := fun h => (Finset.mem_filter.mp he).2 u h (Sym2.mem_mk_left u v)
                have hv : v ∉ S := fun h => (Finset.mem_filter.mp he).2 v h (Sym2.mem_mk_right u v)
                simp [partialEdgeWt, proj, hu, hv]
          rw [hEout]
          exact mul_le_mul_of_nonneg_right hEin
            (Finset.prod_nonneg fun e _ => pow_nonneg (hw_nn _ e) _)
        rw [partialConfigWeight, outsideConfigWeight]
        calc (∏ v : Fin n, (bk.π (t : ℂ) (ς v)).re) * partialEdgeWeight bk g t ς
            ≤ (∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (proj ς v)).re) *
                (M_max ^ (d * #S) * ∏ e ∈ E_out, partialEdgeWt bk t (proj ς) e ^ edgeMult g e) :=
              mul_le_mul hV hE (hk.partialEdgeWeight_nonneg g ς)
                (Finset.prod_nonneg fun _ _ => hk.π_nonneg _)
          _ = M_max ^ (d * #S) * _ := by ring
    change ∑ ς ∈ F_pin, partialConfigWeight bk g t ς ≤
      K_up ^ #S * ∑ τ ∈ F_out, outsideConfigWeight bk g t S τ
    rw [← Finset.sum_fiberwise_of_maps_to hproj_mem, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hfib : #(F_pin.filter fun ς => proj ς = τ) ≤ (Fintype.card Ω) ^ #S :=
      (Finset.card_le_card fun ς hς => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
        have hp := congrFun (Finset.mem_filter.mp hς).2 v; simpa [proj, hv] using hp⟩).trans
        (card_filter_agree_outside_le S τ)
    calc ∑ ς ∈ F_pin.filter (fun ς => proj ς = τ), partialConfigWeight bk g t ς
        ≤ ∑ _ς ∈ F_pin.filter (fun ς => proj ς = τ),
            M_max ^ (d * #S) * outsideConfigWeight bk g t S τ :=
          Finset.sum_le_sum fun ς hς => by
            rw [← (Finset.mem_filter.mp hς).2]; exact hpt_up ς
      _ = (#(F_pin.filter fun ς => proj ς = τ) : ℝ) *
            (M_max ^ (d * #S) * outsideConfigWeight bk g t S τ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (qR ^ #S) * (M_max ^ (d * #S) * outsideConfigWeight bk g t S τ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [qR]; exact_mod_cast hfib)
            (mul_nonneg (by positivity) (hout_nn τ))
      _ = K_up ^ #S * outsideConfigWeight bk g t S τ := by
          simp only [K_up, mul_pow, pow_mul]; ring
  -- Lower bound: c_lo ^ #S * pinnedPartitionFnOutside ≤ pinnedPartitionFn
  have h_lower : c_lo ^ #S * pinnedPartitionFnOutside bk g t σ ξ S a₀ ≤
      pinnedPartitionFn bk g t σ ξ := by
    let N_ext : Finset (Fin n) := Finset.univ.filter fun w =>
      w ∉ S ∧ ξ w = false ∧ ∃ v ∈ S, 0 < edgeMult g s(v, w)
    have hN_card : #N_ext ≤ d * #S := card_unpinned_neighbors_le hg S ξ
    have hsum_Next : ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin n) => ∃ w ∈ N_ext, w ∈ e),
        edgeMult g e ≤ d ^ 2 * #S :=
      (sum_edgeMult_touching_le hg N_ext).trans (by
        calc d * #N_ext ≤ d * (d * #S) := Nat.mul_le_mul_left d hN_card
          _ = d ^ 2 * #S := by ring)
    let lift : (Fin n → Ω) → (Fin n → Ω) := fun τ v =>
      if v ∈ S then (if ξ v = true then σ v else a₀) else if v ∈ N_ext then a₀ else τ v
    have hlift_mem : ∀ τ ∈ F_out, lift τ ∈ F_pin := fun τ hτ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hvξ => by
        by_cases hvS : v ∈ S
        · simp [lift, hvS, hvξ]
        · have hvN : v ∉ N_ext := fun hN => by
            have := (Finset.mem_filter.mp hN).2.2.1; rw [hvξ] at this; exact Bool.noConfusion this
          simp [lift, hvS, hvN, (Finset.mem_filter.mp hτ).2.2 v hvS hvξ]⟩
    have hpt_lo : ∀ τ ∈ F_out,
        (π_min ^ (d + 1) * m₀ ^ d * (m₀ / M_max) ^ (d ^ 2)) ^ #S *
            outsideConfigWeight bk g t S τ ≤
          partialConfigWeight bk g t (lift τ) := fun τ hτ => by
      have hV : π_min ^ ((d + 1) * #S) *
            (∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (τ v)).re) ≤
          ∏ v : Fin n, (bk.π (t : ℂ) (lift τ v)).re := by
        rw [hV_part]
        have hVS : π_min ^ #S ≤ ∏ v ∈ S, (bk.π (t : ℂ) (lift τ v)).re :=
          (by rw [Finset.prod_const] : π_min ^ #S = ∏ _v ∈ S, π_min).trans_le
            (Finset.prod_le_prod₀ (fun _ _ => hπ_min_pos.le) fun v _ => hπ_min_le _)
        have hVout : π_min ^ #N_ext * (∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (τ v)).re) ≤
            ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (lift τ v)).re := by
          have hsubN : N_ext ⊆ Finset.univ \ S := fun w hw =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
          rw [← Finset.prod_sdiff hsubN, ← Finset.prod_sdiff hsubN]
          have heq_rest : ∏ v ∈ (Finset.univ \ S) \ N_ext, (bk.π (t : ℂ) (lift τ v)).re =
              ∏ v ∈ (Finset.univ \ S) \ N_ext, (bk.π (t : ℂ) (τ v)).re :=
            Finset.prod_congr rfl fun v hv => by
              have h1 := Finset.mem_sdiff.mp hv
              simp [lift, (Finset.mem_sdiff.mp h1.1).2, h1.2]
          rw [heq_rest]
          have hNprod : π_min ^ #N_ext * (∏ v ∈ N_ext, (bk.π (t : ℂ) (τ v)).re) ≤
              ∏ v ∈ N_ext, (bk.π (t : ℂ) (lift τ v)).re := by
            have h1 : ∏ v ∈ N_ext, (bk.π (t : ℂ) (τ v)).re ≤ 1 :=
              (Finset.prod_le_prod₀ (fun _ _ => hk.π_nonneg _) fun _ _ => hk.π_le_one _).trans_eq
                Finset.prod_const_one
            have h2 : π_min ^ #N_ext ≤ ∏ v ∈ N_ext, (bk.π (t : ℂ) (lift τ v)).re :=
              (by rw [Finset.prod_const] : π_min ^ #N_ext = ∏ _v ∈ N_ext, π_min).trans_le
                (Finset.prod_le_prod₀ (fun _ _ => hπ_min_pos.le) fun v _ => hπ_min_le _)
            exact (mul_le_of_le_one_right (by positivity) h1).trans h2
          calc π_min ^ #N_ext * ((∏ x ∈ (Finset.univ \ S) \ N_ext, (bk.π (t : ℂ) (τ x)).re) *
                  ∏ x ∈ N_ext, (bk.π (t : ℂ) (τ x)).re)
              = (∏ x ∈ (Finset.univ \ S) \ N_ext, (bk.π (t : ℂ) (τ x)).re) *
                  (π_min ^ #N_ext * ∏ x ∈ N_ext, (bk.π (t : ℂ) (τ x)).re) := by ring
            _ ≤ (∏ x ∈ (Finset.univ \ S) \ N_ext, (bk.π (t : ℂ) (τ x)).re) *
                  ∏ x ∈ N_ext, (bk.π (t : ℂ) (lift τ x)).re :=
                mul_le_mul_of_nonneg_left hNprod (Finset.prod_nonneg fun _ _ => hk.π_nonneg _)
        have hpow_le : π_min ^ ((d + 1) * #S) ≤ π_min ^ #S * π_min ^ #N_ext := by
          rw [← pow_add]; exact pow_le_pow_of_le_one hπ_min_pos.le hπ_min_le1 (by linarith)
        calc π_min ^ ((d + 1) * #S) * ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (τ v)).re
            ≤ (π_min ^ #S * π_min ^ #N_ext) * ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (τ v)).re :=
              mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun _ _ => hk.π_nonneg _)
          _ = π_min ^ #S * (π_min ^ #N_ext * ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (τ v)).re) := by
              ring
          _ ≤ (∏ v ∈ S, (bk.π (t : ℂ) (lift τ v)).re) *
                ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (lift τ v)).re :=
              mul_le_mul hVS hVout (mul_nonneg (by positivity)
                (Finset.prod_nonneg fun _ _ => hk.π_nonneg _))
                (Finset.prod_nonneg fun _ _ => hk.π_nonneg _)
      have hE : m₀ ^ (d * #S) * (m₀ / M_max) ^ (d ^ 2 * #S) *
            (∏ e ∈ E_out, partialEdgeWt bk t τ e ^ edgeMult g e) ≤
          partialEdgeWeight bk g t (lift τ) := by
        rw [partialEdgeWeight_eq_prod_edgeMult, hE_part]
        have hEin : m₀ ^ (d * #S) ≤
            ∏ e ∈ E_in, partialEdgeWt bk t (lift τ) e ^ edgeMult g e := by
          have hpt_in : ∀ e ∈ E_in,
              m₀ ^ edgeMult g e ≤ partialEdgeWt bk t (lift τ) e ^ edgeMult g e :=
            fun e he => by
              by_cases hm0 : edgeMult g e = 0
              · simp [hm0]
              · have hm_pos : 0 < edgeMult g e := Nat.pos_of_ne_zero hm0
                refine pow_le_pow_left₀ hm₀_pos.le ?_ _
                induction e using Sym2.ind with | _ u v =>
                  have hcheck : ∀ x y : Fin n, x ∈ S → 0 < edgeMult g s(x, y) →
                      m₀ ≤ (bk.M (t : ℂ) (lift τ x) (lift τ y)).re := fun x y hxS hpos => by
                    by_cases hξx : ξ x = true
                    · by_cases hξy : ξ y = true
                      · have hσ_pos : 0 < (bk.M (t : ℂ) (σ x) (σ y)).re := by
                          by_contra hle; push Not at hle
                          have h0 : (bk.M (t : ℂ) (σ x) (σ y)).re = 0 :=
                            le_antisymm hle (hk.M_nonneg _ _)
                          have hpe0 : partialEdgeWeight bk g t σ = 0 := by
                            rw [partialEdgeWeight_eq_prod_edgeMult]
                            exact Finset.prod_eq_zero (Finset.mem_univ s(x, y))
                              (by change ((bk.M (t : ℂ) (σ x) (σ y)).re) ^ edgeMult g s(x, y) = 0
                                  rw [h0, zero_pow hpos.ne'])
                          have hcw0 : partialConfigWeight bk g t σ = 0 := by
                            rw [partialConfigWeight, hpe0, mul_zero]
                          linarith
                        have hly : lift τ y = σ y := by
                          by_cases hyS : y ∈ S
                          · simp [lift, hyS, hξy]
                          · have hyN : y ∉ N_ext := fun hN => by
                              have := (Finset.mem_filter.mp hN).2.2.1
                              rw [hξy] at this; exact Bool.noConfusion this
                            simp [lift, hyS, hyN, (Finset.mem_filter.mp hτ).2.2 y hyS hξy]
                        rw [show lift τ x = σ x by simp [lift, hxS, hξx], hly]
                        exact hm₀_le _ _ hσ_pos
                      · have hly : lift τ y = a₀ := by
                          by_cases hyS : y ∈ S
                          · simp [lift, hyS, hξy]
                          · have hyN : y ∈ N_ext := Finset.mem_filter.mpr
                              ⟨Finset.mem_univ _, hyS, Bool.eq_false_iff.mpr hξy, x, hxS, hpos⟩
                            simp [lift, hyS, hyN]
                        rw [hly, hk.M_symm]; exact hm₀_le _ _ (ha₀ _)
                    · rw [show lift τ x = a₀ by simp [lift, hxS, hξx]]
                      exact hm₀_le _ _ (ha₀ _)
                  rcases (Finset.mem_filter.mp he).2 with ⟨w, hwS, hwu⟩
                  rcases Sym2.mem_iff.mp hwu with hw | hw
                  · exact hcheck u v (hw ▸ hwS) hm_pos
                  · change m₀ ≤ (bk.M (t : ℂ) (lift τ u) (lift τ v)).re
                    rw [hk.M_symm]; exact hcheck v u (hw ▸ hwS) (by rwa [Sym2.eq_swap])
          exact (pow_le_pow_of_le_one hm₀_pos.le hm₀_le1 hsum_in).trans
            ((Finset.prod_pow_eq_pow_sum E_in (edgeMult g) m₀).symm.trans_le
              (Finset.prod_le_prod₀ (fun _ _ => by positivity) hpt_in))
        have hEout : (m₀ / M_max) ^ (d ^ 2 * #S) *
              (∏ e ∈ E_out, partialEdgeWt bk t τ e ^ edgeMult g e) ≤
            ∏ e ∈ E_out, partialEdgeWt bk t (lift τ) e ^ edgeMult g e := by
          let E_N := E_out.filter fun e => ∃ w ∈ N_ext, w ∈ e
          have hsubN : E_N ⊆ E_out := Finset.filter_subset _ _
          rw [← Finset.prod_sdiff hsubN, ← Finset.prod_sdiff hsubN]
          have heq_rest : ∏ e ∈ E_out \ E_N, partialEdgeWt bk t (lift τ) e ^ edgeMult g e =
              ∏ e ∈ E_out \ E_N, partialEdgeWt bk t τ e ^ edgeMult g e :=
            Finset.prod_congr rfl fun e he => by
              congr 1
              have heOut := (Finset.mem_sdiff.mp he).1
              have heNotN := (Finset.mem_sdiff.mp he).2
              induction e using Sym2.ind with | _ u v =>
                have huS : u ∉ S := fun h =>
                  (Finset.mem_filter.mp heOut).2 u h (Sym2.mem_mk_left u v)
                have hvS : v ∉ S := fun h =>
                  (Finset.mem_filter.mp heOut).2 v h (Sym2.mem_mk_right u v)
                have huN : u ∉ N_ext := fun h => heNotN (Finset.mem_filter.mpr
                  ⟨heOut, u, h, Sym2.mem_mk_left u v⟩)
                have hvN : v ∉ N_ext := fun h => heNotN (Finset.mem_filter.mpr
                  ⟨heOut, v, h, Sym2.mem_mk_right u v⟩)
                simp [partialEdgeWt, lift, huS, hvS, huN, hvN]
          rw [heq_rest]
          have hsum_EN : ∑ e ∈ E_N, edgeMult g e ≤ d ^ 2 * #S :=
            (Finset.sum_le_sum_of_subset fun e he => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩).trans hsum_Next
          have hEN_lo : (m₀ / M_max) ^ (d ^ 2 * #S) *
                (∏ e ∈ E_N, partialEdgeWt bk t τ e ^ edgeMult g e) ≤
              ∏ e ∈ E_N, partialEdgeWt bk t (lift τ) e ^ edgeMult g e := by
            have hpt_N : ∀ e ∈ E_N,
                (m₀ / M_max) ^ edgeMult g e * partialEdgeWt bk t τ e ^ edgeMult g e ≤
                partialEdgeWt bk t (lift τ) e ^ edgeMult g e := fun e he => by
              rw [← mul_pow]
              refine pow_le_pow_left₀ (mul_nonneg (by positivity) (hw_nn τ e)) ?_ _
              have h1 : (m₀ / M_max) * partialEdgeWt bk t τ e ≤ m₀ := by
                calc (m₀ / M_max) * partialEdgeWt bk t τ e
                    ≤ (m₀ / M_max) * M_max :=
                      mul_le_mul_of_nonneg_left (hw_le τ e) (by positivity)
                  _ = m₀ := div_mul_cancel₀ m₀ hM_max_pos.ne'
              refine h1.trans ?_
              have heOut := (Finset.mem_filter.mp he).1
              rcases (Finset.mem_filter.mp he).2 with ⟨w, hwN, hwe⟩
              induction e using Sym2.ind with | _ u v =>
                have huS : u ∉ S := fun h =>
                  (Finset.mem_filter.mp heOut).2 u h (Sym2.mem_mk_left u v)
                have hvS : v ∉ S := fun h =>
                  (Finset.mem_filter.mp heOut).2 v h (Sym2.mem_mk_right u v)
                rcases Sym2.mem_iff.mp hwe with hw | hw
                · change m₀ ≤ (bk.M (t : ℂ) (lift τ u) (lift τ v)).re
                  rw [show lift τ u = a₀ by simp [lift, huS, hw ▸ hwN]]; exact hm₀_le _ _ (ha₀ _)
                · change m₀ ≤ (bk.M (t : ℂ) (lift τ u) (lift τ v)).re
                  rw [show lift τ v = a₀ by simp [lift, hvS, hw ▸ hwN], hk.M_symm]
                  exact hm₀_le _ _ (ha₀ _)
            calc (m₀ / M_max) ^ (d ^ 2 * #S) * ∏ e ∈ E_N, partialEdgeWt bk t τ e ^ edgeMult g e
                ≤ (m₀ / M_max) ^ (∑ e ∈ E_N, edgeMult g e) *
                    ∏ e ∈ E_N, partialEdgeWt bk t τ e ^ edgeMult g e :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one (by positivity) hm₀_ratio_le1 hsum_EN)
                    (Finset.prod_nonneg fun _ _ => pow_nonneg (hw_nn _ _) _)
              _ = ∏ e ∈ E_N, ((m₀ / M_max) ^ edgeMult g e *
                    partialEdgeWt bk t τ e ^ edgeMult g e) := by
                  rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
              _ ≤ ∏ e ∈ E_N, partialEdgeWt bk t (lift τ) e ^ edgeMult g e :=
                  Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity)
                    (pow_nonneg (hw_nn _ _) _)) hpt_N
          calc (m₀ / M_max) ^ (d ^ 2 * #S) *
                ((∏ e ∈ E_out \ E_N, partialEdgeWt bk t τ e ^ edgeMult g e) *
                  ∏ e ∈ E_N, partialEdgeWt bk t τ e ^ edgeMult g e)
              = (∏ e ∈ E_out \ E_N, partialEdgeWt bk t τ e ^ edgeMult g e) *
                  ((m₀ / M_max) ^ (d ^ 2 * #S) *
                    ∏ e ∈ E_N, partialEdgeWt bk t τ e ^ edgeMult g e) := by ring
            _ ≤ (∏ e ∈ E_out \ E_N, partialEdgeWt bk t τ e ^ edgeMult g e) *
                  ∏ e ∈ E_N, partialEdgeWt bk t (lift τ) e ^ edgeMult g e :=
                mul_le_mul_of_nonneg_left hEN_lo
                  (Finset.prod_nonneg fun _ _ => pow_nonneg (hw_nn _ _) _)
        calc m₀ ^ (d * #S) * (m₀ / M_max) ^ (d ^ 2 * #S) *
              ∏ e ∈ E_out, partialEdgeWt bk t τ e ^ edgeMult g e
            = m₀ ^ (d * #S) * ((m₀ / M_max) ^ (d ^ 2 * #S) *
                ∏ e ∈ E_out, partialEdgeWt bk t τ e ^ edgeMult g e) := by ring
          _ ≤ (∏ e ∈ E_in, partialEdgeWt bk t (lift τ) e ^ edgeMult g e) *
                ∏ e ∈ E_out, partialEdgeWt bk t (lift τ) e ^ edgeMult g e :=
              mul_le_mul hEin hEout (mul_nonneg (by positivity)
                (Finset.prod_nonneg fun _ _ => pow_nonneg (hw_nn _ _) _))
                (Finset.prod_nonneg fun _ _ => pow_nonneg (hw_nn _ _) _)
      rw [partialConfigWeight, outsideConfigWeight]
      calc (π_min ^ (d + 1) * m₀ ^ d * (m₀ / M_max) ^ (d ^ 2)) ^ #S *
            ((∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (τ v)).re) *
              ∏ e ∈ E_out, partialEdgeWt bk t τ e ^ edgeMult g e)
          = (π_min ^ ((d + 1) * #S) * ∏ v ∈ Finset.univ \ S, (bk.π (t : ℂ) (τ v)).re) *
              (m₀ ^ (d * #S) * (m₀ / M_max) ^ (d ^ 2 * #S) *
                ∏ e ∈ E_out, partialEdgeWt bk t τ e ^ edgeMult g e) := by
            simp only [mul_pow, pow_mul]; ring
        _ ≤ (∏ v : Fin n, (bk.π (t : ℂ) (lift τ v)).re) * partialEdgeWeight bk g t (lift τ) :=
            mul_le_mul hV hE (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (hw_nn _ _) _))
              (Finset.prod_nonneg fun _ _ => hk.π_nonneg _)
    change c_lo ^ #S * ∑ τ ∈ F_out, outsideConfigWeight bk g t S τ ≤
      ∑ ς ∈ F_pin, partialConfigWeight bk g t ς
    have hsum_lo : ∑ τ ∈ F_out, c_lo ^ #S * outsideConfigWeight bk g t S τ ≤
        ∑ ς ∈ F_pin, partialConfigWeight bk g t ς := by
      rw [← Finset.sum_fiberwise_of_maps_to hlift_mem]
      refine Finset.sum_le_sum fun ς hς => ?_
      have hfib : #(F_out.filter fun τ => lift τ = ς) ≤ (Fintype.card Ω) ^ (d * #S) := by
        let τ₀ : Fin n → Ω := fun v => if v ∈ S then a₀ else ς v
        calc #(F_out.filter fun τ => lift τ = ς)
            ≤ #(Finset.univ.filter fun τ : Fin n → Ω => ∀ v, v ∉ N_ext → τ v = τ₀ v) :=
              Finset.card_le_card fun τ hτ =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hvN => by
                  rcases Finset.mem_filter.mp hτ with ⟨hτ_out, hτ_eq⟩
                  by_cases hvS : v ∈ S
                  · simp [τ₀, hvS, (Finset.mem_filter.mp hτ_out).2.1 v hvS]
                  · have hv := congrFun hτ_eq v
                    simp only [lift, hvS, hvN, ↓reduceIte] at hv
                    simp [τ₀, hvS, hv]⟩
          _ ≤ (Fintype.card Ω) ^ #N_ext := card_filter_agree_outside_le N_ext τ₀
          _ ≤ (Fintype.card Ω) ^ (d * #S) := Nat.pow_le_pow_right Fintype.card_pos hN_card
      calc ∑ τ ∈ F_out.filter (fun τ => lift τ = ς), c_lo ^ #S * outsideConfigWeight bk g t S τ
          ≤ ∑ _τ ∈ F_out.filter (fun τ => lift τ = ς),
              (qR ^ (d * #S))⁻¹ * partialConfigWeight bk g t ς :=
            Finset.sum_le_sum fun τ hτ => by
              rcases Finset.mem_filter.mp hτ with ⟨hτ_out, hτ_eq⟩
              have h1 := hpt_lo τ hτ_out
              rw [hτ_eq] at h1
              calc c_lo ^ #S * outsideConfigWeight bk g t S τ
                  = (qR ^ (d * #S))⁻¹ *
                      ((π_min ^ (d + 1) * m₀ ^ d * (m₀ / M_max) ^ (d ^ 2)) ^ #S *
                        outsideConfigWeight bk g t S τ) := by
                    simp only [c_lo, pow_mul, div_eq_mul_inv]; ring
                _ ≤ (qR ^ (d * #S))⁻¹ * partialConfigWeight bk g t ς :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (#(F_out.filter fun τ => lift τ = ς) : ℝ) *
              ((qR ^ (d * #S))⁻¹ * partialConfigWeight bk g t ς) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (qR ^ (d * #S)) * ((qR ^ (d * #S))⁻¹ * partialConfigWeight bk g t ς) :=
            mul_le_mul_of_nonneg_right (by dsimp only [qR]; exact_mod_cast hfib)
              (mul_nonneg (by positivity) (hk.partialConfigWeight_nonneg g ς))
        _ = partialConfigWeight bk g t ς := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [Finset.mul_sum]; exact hsum_lo
  have hZpin_pos : 0 < pinnedPartitionFn bk g t σ ξ := pinnedPartitionFn_pos_of_pos hk hσ ξ
  have hZout_pos : 0 < pinnedPartitionFnOutside bk g t σ ξ S a₀ := by
    by_contra hle; push Not at hle
    have h0 : pinnedPartitionFnOutside bk g t σ ξ S a₀ = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun τ _ => hout_nn τ)
    rw [h0, mul_zero] at h_upper; linarith
  refine ⟨hZout_pos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := Real.log_le_log (mul_pos (pow_pos hc_lo_pos #S) hZout_pos) h_lower
    rw [Real.log_mul (pow_pos hc_lo_pos #S).ne' hZout_pos.ne', Real.log_pow] at h1
    have hC : -Real.log c_lo ≤ C₀ := by
      dsimp only [C₀]; linarith [le_max_right (Real.log K_up) (-Real.log c_lo)]
    nlinarith [Nat.cast_nonneg (α := ℝ) #S]
  · have h1 := Real.log_le_log hZpin_pos h_upper
    rw [Real.log_mul (pow_pos (lt_of_lt_of_le zero_lt_one hK_up_ge1) #S).ne' hZout_pos.ne',
      Real.log_pow] at h1
    have hC : Real.log K_up ≤ C₀ := by
      dsimp only [C₀]; linarith [le_max_left (Real.log K_up) (-Real.log c_lo)]
    nlinarith [Nat.cast_nonneg (α := ℝ) #S]

/-- **Step 1 of Appendix E.3**: `pinnedFreeEnergy`, `log (partialPartitionFn)`, and `pinnedLogLik`
satisfy a global `L`-edit-Lipschitz bound across all supported partial-pairing realizations, with
constant `L` independent of `n`. -/
theorem pinned_observables_isEditLipschitz {d : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ,
      let S_supp : Set (RegPairing d n × (Fin n → Ω) × (Fin n → Bool)) :=
        {x | IsPartialPairing x.1 ∧ 0 < partialConfigWeight bk x.1 t x.2.1}
      IsEditLipschitz S_supp L (pinnedFreeEnergy bk t) ∧
      IsEditLipschitz S_supp L (fun x => Real.log (partialPartitionFn bk x.1 t)) ∧
      IsEditLipschitz S_supp (2 * L) (pinnedLogLik bk t) := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨a₀, C₀, hC₀_pos, hsdiff⟩ := pinnedPartitionFn_sdiff_bounds (d := d) hk
  let π_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a : Ω => (bk.π (t : ℂ) a).re
  have hπ_min_pos : 0 < π_min := (Finset.lt_inf'_iff _).mpr fun a _ => hk.π_pos a
  have hπ_min_le : ∀ a : Ω, π_min ≤ (bk.π (t : ℂ) a).re := fun a =>
    Finset.inf'_le (f := fun a : Ω => (bk.π (t : ℂ) a).re) (Finset.mem_univ a)
  have hlogπ_le : ∀ a : Ω, |Real.log ((bk.π (t : ℂ) a).re)| ≤ -Real.log π_min := fun a => by
    rw [abs_of_nonpos (Real.log_nonpos (hk.π_nonneg a) (hk.π_le_one a))]
    exact neg_le_neg (Real.log_le_log hπ_min_pos (hπ_min_le a))
  have hneg_log_nn : 0 ≤ -Real.log π_min := by
    have := Real.log_nonpos hπ_min_pos.le ((hπ_min_le a₀).trans (hk.π_le_one a₀)); linarith
  let L : ℝ := 4 * C₀ + 2 * (-Real.log π_min)
  refine ⟨L, by positivity, fun n => ?_⟩
  have hpin_lip : ∀ {g g' : RegPairing d n} (_hg : IsPartialPairing g) (_hg' : IsPartialPairing g')
      {σ σ' : Fin n → Ω} (_hσ : 0 < partialConfigWeight bk g t σ)
      (_hσ' : 0 < partialConfigWeight bk g' t σ') (ξ ξ' : Fin n → Bool),
      |Real.log (pinnedPartitionFn bk g t σ ξ) - Real.log (pinnedPartitionFn bk g' t σ' ξ')| ≤
        4 * C₀ * (editDist (g, σ, ξ) (g', σ', ξ') : ℝ) := by
    intro g g' hg hg' σ σ' hσ hσ' ξ ξ'
    let S_v : Finset (Fin n) := Finset.univ.filter fun v => σ v ≠ σ' v ∨ ξ v ≠ ξ' v
    let E_diff : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => edgeMult g e ≠ edgeMult g' e
    let S_e : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ E_diff, v ∈ e
    let S : Finset (Fin n) := S_v ∪ S_e
    have hSv_card : #S_v ≤ hammingDist σ σ' + hammingDist ξ ξ' := by
      have hsub : S_v ⊆ (Finset.univ.filter fun v => σ v ≠ σ' v) ∪
          (Finset.univ.filter fun v => ξ v ≠ ξ' v) := fun v hv => by
        simp only [S_v, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hv ⊢
        exact hv
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hSe_card : #S_e ≤ 2 * edgeSymDiff g g' := by
      have hsub : S_e ⊆ E_diff.biUnion (fun e => Sym2.lift ⟨fun u v => ({u, v} : Finset (Fin n)),
          fun u v => by ext w; simp [or_comm]⟩ e) := fun v hv => by
        rcases (Finset.mem_filter.mp hv).2 with ⟨e, he, hve⟩
        refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
        induction e using Sym2.ind with | _ a b =>
          simpa [Sym2.mem_iff] using hve
      have hbi : #(E_diff.biUnion (fun e => Sym2.lift ⟨fun u v => ({u, v} : Finset (Fin n)),
          fun u v => by ext w; simp [or_comm]⟩ e)) ≤ 2 * #E_diff :=
        (Finset.card_biUnion_le).trans ((Finset.sum_le_sum (g := fun _ => 2) fun e _ => by
          induction e using Sym2.ind with | _ a b =>
            change #({a, b} : Finset (Fin n)) ≤ 2; exact Finset.card_le_two).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
      have hEd : #E_diff ≤ edgeSymDiff g g' := by
        rw [edgeSymDiff]
        calc #E_diff = ∑ _e ∈ E_diff, 1 := by simp
          _ ≤ ∑ e ∈ E_diff, Int.natAbs ((edgeMult g e : ℤ) - (edgeMult g' e : ℤ)) :=
              Finset.sum_le_sum fun e he => by
                have hne : edgeMult g e ≠ edgeMult g' e := (Finset.mem_filter.mp he).2
                omega
          _ ≤ ∑ e : Sym2 (Fin n), Int.natAbs ((edgeMult g e : ℤ) - (edgeMult g' e : ℤ)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      exact ((Finset.card_le_card hsub).trans hbi).trans (Nat.mul_le_mul_left 2 hEd)
    have hS_card : #S ≤ 2 * editDist (g, σ, ξ) (g', σ', ξ') := by
      have hu := Finset.card_union_le S_v S_e
      change #(S_v ∪ S_e) ≤ 2 * (edgeSymDiff g g' + hammingDist σ σ' + hammingDist ξ ξ')
      omega
    have hout_eq : pinnedPartitionFnOutside bk g t σ ξ S a₀ =
        pinnedPartitionFnOutside bk g' t σ' ξ' S a₀ := by
      have hset : (Finset.univ.filter fun ς : Fin n → Ω =>
            (∀ v ∈ S, ς v = a₀) ∧ (∀ v, v ∉ S → ξ v = true → ς v = σ v)) =
          (Finset.univ.filter fun ς : Fin n → Ω =>
            (∀ v ∈ S, ς v = a₀) ∧ (∀ v, v ∉ S → ξ' v = true → ς v = σ' v)) := by
        ext ς; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hnotS : ∀ v, v ∉ S → σ v = σ' v ∧ ξ v = ξ' v := fun v hv => by
          have hv' : v ∉ S_v := fun h => hv (Finset.mem_union_left S_e h)
          simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hv'
          exact hv'
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun v hv hξ' => by
            obtain ⟨hσv, hξv⟩ := hnotS v hv; rw [← hσv]; exact h2 v hv (hξv.trans hξ')⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun v hv hξ => by
            obtain ⟨hσv, hξv⟩ := hnotS v hv; rw [hσv]; exact h2 v hv (hξv.symm.trans hξ)⟩⟩
      unfold pinnedPartitionFnOutside
      rw [hset]
      refine Finset.sum_congr rfl fun ς _ => ?_
      unfold outsideConfigWeight; congr 1
      refine Finset.prod_congr rfl fun e he => ?_
      congr 1
      by_contra hne
      have heD : e ∈ E_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      induction e using Sym2.ind with | _ u v =>
        have huS : u ∈ S := Finset.mem_union_right S_v (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, s(u, v), heD, Sym2.mem_mk_left u v⟩)
        exact (Finset.mem_filter.mp he).2 u huS (Sym2.mem_mk_left u v)
    have h1 := (hsdiff hg hσ ξ S).2
    have h2 := (hsdiff hg' hσ' ξ' S).2
    rw [hout_eq] at h1
    have htri : |Real.log (pinnedPartitionFn bk g t σ ξ) -
        Real.log (pinnedPartitionFn bk g' t σ' ξ')| ≤ 2 * C₀ * (#S : ℝ) := by
      have h := abs_sub_le (Real.log (pinnedPartitionFn bk g t σ ξ))
        (Real.log (pinnedPartitionFnOutside bk g' t σ' ξ' S a₀))
        (Real.log (pinnedPartitionFn bk g' t σ' ξ'))
      rw [abs_sub_comm (Real.log (pinnedPartitionFnOutside bk g' t σ' ξ' S a₀))] at h
      linarith
    have hSR : (#S : ℝ) ≤ 2 * (editDist (g, σ, ξ) (g', σ', ξ') : ℝ) := by exact_mod_cast hS_card
    calc |Real.log (pinnedPartitionFn bk g t σ ξ) - Real.log (pinnedPartitionFn bk g' t σ' ξ')|
        ≤ 2 * C₀ * (#S : ℝ) := htri
      _ ≤ 2 * C₀ * (2 * (editDist (g, σ, ξ) (g', σ', ξ') : ℝ)) :=
          mul_le_mul_of_nonneg_left hSR (by positivity)
      _ = 4 * C₀ * (editDist (g, σ, ξ) (g', σ', ξ') : ℝ) := by ring
  have hF_lip : IsEditLipschitz {x | IsPartialPairing x.1 ∧ 0 < partialConfigWeight bk x.1 t x.2.1}
      L (pinnedFreeEnergy bk t) := fun x hx x' hx' => by
    have h1 := hpin_lip hx.1 hx'.1 hx.2 hx'.2 x.2.2 x'.2.2
    have h2 : |(∑ v ∈ Finset.univ.filter (fun v : Fin n => x.2.2 v = true),
          Real.log ((bk.π (t : ℂ) (x.2.1 v)).re)) -
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => x'.2.2 v = true),
          Real.log ((bk.π (t : ℂ) (x'.2.1 v)).re))| ≤
        2 * (-Real.log π_min) * (hammingDist x.2.1 x'.2.1 + hammingDist x.2.2 x'.2.2 : ℝ) := by
      simp_rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      let D := Finset.univ.filter fun v : Fin n => x.2.1 v ≠ x'.2.1 v ∨ x.2.2 v ≠ x'.2.2 v
      have hterm : ∀ v : Fin n,
          |(if x.2.2 v = true then Real.log ((bk.π (t : ℂ) (x.2.1 v)).re) else 0) -
            (if x'.2.2 v = true then Real.log ((bk.π (t : ℂ) (x'.2.1 v)).re) else 0)| ≤
          if v ∈ D then 2 * (-Real.log π_min) else 0 := fun v => by
        by_cases hv : v ∈ D
        · simp only [hv, ↓reduceIte]
          have ha : |if x.2.2 v = true then Real.log ((bk.π (t : ℂ) (x.2.1 v)).re) else 0| ≤
              -Real.log π_min := by
            split_ifs
            · exact hlogπ_le _
            · rw [abs_zero]; exact hneg_log_nn
          have hb : |if x'.2.2 v = true then Real.log ((bk.π (t : ℂ) (x'.2.1 v)).re) else 0| ≤
              -Real.log π_min := by
            split_ifs
            · exact hlogπ_le _
            · rw [abs_zero]; exact hneg_log_nn
          exact (abs_sub _ _).trans (by linarith)
        · simp only [hv, ↓reduceIte]
          have hnot : x.2.1 v = x'.2.1 v ∧ x.2.2 v = x'.2.2 v := by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hv
            exact hv
          rw [hnot.1, hnot.2, sub_self, abs_zero]
      have hD_card : #D ≤ hammingDist x.2.1 x'.2.1 + hammingDist x.2.2 x'.2.2 := by
        have hsub : D ⊆ (Finset.univ.filter fun v => x.2.1 v ≠ x'.2.1 v) ∪
            (Finset.univ.filter fun v => x.2.2 v ≠ x'.2.2 v) := fun v hv => by
          simp only [D, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hv ⊢
          exact hv
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      calc ∑ v : Fin n, _ ≤ ∑ v : Fin n, if v ∈ D then 2 * (-Real.log π_min) else 0 :=
            Finset.sum_le_sum fun v _ => hterm v
        _ = (#D : ℝ) * (2 * (-Real.log π_min)) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((hammingDist x.2.1 x'.2.1 + hammingDist x.2.2 x'.2.2 : ℕ) : ℝ) *
              (2 * (-Real.log π_min)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card) (by linarith)
        _ = 2 * (-Real.log π_min) * (hammingDist x.2.1 x'.2.1 + hammingDist x.2.2 x'.2.2 : ℝ) := by
            push_cast; ring
    have hham_le : (hammingDist x.2.1 x'.2.1 + hammingDist x.2.2 x'.2.2 : ℝ) ≤
        (editDist x x' : ℝ) := by
      exact_mod_cast (by dsimp only [editDist]; omega :
        hammingDist x.2.1 x'.2.1 + hammingDist x.2.2 x'.2.2 ≤ editDist x x')
    let A₁ : ℝ := Real.log (pinnedPartitionFn bk x.1 t x.2.1 x.2.2)
    let A₂ : ℝ := Real.log (pinnedPartitionFn bk x'.1 t x'.2.1 x'.2.2)
    let B₁ : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Fin n => x.2.2 v = true),
      Real.log ((bk.π (t : ℂ) (x.2.1 v)).re)
    let B₂ : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Fin n => x'.2.2 v = true),
      Real.log ((bk.π (t : ℂ) (x'.2.1 v)).re)
    have hdiff : |pinnedFreeEnergy bk t x - pinnedFreeEnergy bk t x'| ≤ |A₁ - A₂| + |B₁ - B₂| := by
      change |(A₁ - B₁) - (A₂ - B₂)| ≤ |A₁ - A₂| + |B₁ - B₂|
      rw [show (A₁ - B₁) - (A₂ - B₂) = (A₁ - A₂) - (B₁ - B₂) by ring]
      exact abs_sub _ _
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hham_le (by linarith))
    calc |pinnedFreeEnergy bk t x - pinnedFreeEnergy bk t x'|
        ≤ 4 * C₀ * (editDist x x' : ℝ) + 2 * (-Real.log π_min) * (editDist x x' : ℝ) := by
          linarith
      _ = L * (editDist x x' : ℝ) := by dsimp only [L]; ring
  have hZ_lip : IsEditLipschitz {x | IsPartialPairing x.1 ∧ 0 < partialConfigWeight bk x.1 t x.2.1}
      L (fun x => Real.log (partialPartitionFn bk x.1 t)) := fun x hx x' hx' => by
    have h1 := hpin_lip hx.1 hx'.1 hx.2 hx'.2 (fun _ => false) (fun _ => false)
    rw [pinnedPartitionFn_false, pinnedPartitionFn_false] at h1
    have hed : (editDist (x.1, x.2.1, fun _ => false) (x'.1, x'.2.1, fun _ => false) : ℝ) ≤
        (editDist x x' : ℝ) := by
      exact_mod_cast (by
        have h0 : hammingDist (fun _ : Fin n => false) (fun _ : Fin n => false) = 0 := by
          simp [hammingDist]
        dsimp only [editDist]; omega)
    calc |Real.log (partialPartitionFn bk x.1 t) - Real.log (partialPartitionFn bk x'.1 t)|
        ≤ 4 * C₀ * (editDist x x' : ℝ) := h1.trans (mul_le_mul_of_nonneg_left hed (by positivity))
      _ ≤ L * (editDist x x' : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (Nat.cast_nonneg _)
  have hL_lip : IsEditLipschitz {x | IsPartialPairing x.1 ∧ 0 < partialConfigWeight bk x.1 t x.2.1}
      (2 * L) (pinnedLogLik bk t) := fun x hx x' hx' => by
    have h1 := hF_lip x hx x' hx'
    have h2 := hZ_lip x hx x' hx'
    have htri : |pinnedLogLik bk t x - pinnedLogLik bk t x'| ≤
        |pinnedFreeEnergy bk t x - pinnedFreeEnergy bk t x'| +
        |Real.log (partialPartitionFn bk x.1 t) - Real.log (partialPartitionFn bk x'.1 t)| := by
      unfold pinnedLogLik
      rw [show (pinnedFreeEnergy bk t x - Real.log (partialPartitionFn bk x.1 t)) -
          (pinnedFreeEnergy bk t x' - Real.log (partialPartitionFn bk x'.1 t)) =
          (pinnedFreeEnergy bk t x - pinnedFreeEnergy bk t x') -
          (Real.log (partialPartitionFn bk x.1 t) - Real.log (partialPartitionFn bk x'.1 t)) by
        ring]
      exact abs_sub _ _
    linarith
  exact ⟨hF_lip, hZ_lip, hL_lip⟩

/-- **First assertion of Lemma 4.20**: `|log a_n(t)| = O(log(n + 1))` for all large admissible
`n`. -/
theorem abs_log_cmFirstMoment_le {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
        0 < (cmFirstMoment d n bk (t : ℂ)).re ∧
        |Real.log (cmFirstMoment d n bk (t : ℂ)).re| ≤ C * Real.log ((n : ℝ) + 1) := by
  classical
  have : Nonempty Ω := hk.nonempty
  obtain ⟨C, _, _, hC, _, _, n₀, hn₀, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (show (0 : ℝ) < 1 / 2 by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  refine ⟨C, hC, n₀, hn₀, fun n hn heven => ?_⟩
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have h2j : 2 * (d * n / 2) = d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hθ : (1 / 2 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2j,
      div_self hdn_pos.ne']
    norm_num
  have h := hE3 n (d * n / 2) hn (by omega) hθ
  rw [partialFirstMoment_max_eq_cmFirstMoment_re heven bk hk.P_real] at h
  exact ⟨h.1, h.2.1⟩

/-- **Second assertion of Lemma 4.20**: exponential upper tail for `ℓ_s` under `ℚ_n`. -/
theorem pinnedLogLik_exp_tail {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
        let P := (plantedMeasure d n bk t).prod (revealMeasure n s)
        P.real {x | b * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
          ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P} ≤ Real.exp (-c * (n : ℝ)) := by
  have : Nonempty Ω := hk.nonempty
  have : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  obtain ⟨L, hL, hLip_all⟩ := pinned_observables_isEditLipschitz (d := d) hk
  obtain ⟨C, c, K, hC, hc, hK, n₁, hn₁, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (show (0 : ℝ) < 1 / 2 by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  obtain ⟨C', c', K', _, hC', hc', hK', _, hE1⟩ :=
    lemma_E1_profile_concentration (d := d) (Ω := Ω) hC hc hK.le
  let α : ℝ := c' * (b ^ 2 / (2 * L) ^ 2)
  have hα_pos : 0 < α := by positivity
  -- Pick n₀ large enough that both `K' log(n+1) ≤ n b² / (2L)²` and `C' exp(-α n) ≤ exp(-(α/2) n)`
  have hlog_o : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hadd : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    simpa using (h2.mul h3).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1' : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1'])
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlog_o.eventually (gt_mem_nhds
    (show (0 : ℝ) < (b ^ 2 / (2 * L) ^ 2) / K' by positivity)))
  let N₂ : ℕ := Nat.ceil (2 * Real.log (max C' 1) / α) + 1
  refine ⟨α / 2, half_pos hα_pos, max n₁ (max N₁ (max N₂ 1)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun n hn heven => ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_N2 : N₂ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn1' : 1 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1'
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn1')
  have h2j : 2 * (d * n / 2) = d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hθ : (1 / 2 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2j,
      div_self hdn_pos.ne']
    norm_num
  obtain ⟨ha_pos, _, hprof_tail⟩ := hE3 n (d * n / 2) hn_n1 (by omega) hθ
  have : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hsupp : ∀ y, 0 < (plantedMeasure d n bk t).real {y} → IsPartialPairing y.1 := fun y hy =>
    (plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg ha_pos hy).1
  have hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
      intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 →
      (plantedMeasure d n bk t).real {y₁} = (plantedMeasure d n bk t).real {y₂} :=
    fun y₁ y₂ h1 h2 hp => plantedPartialMeasure_real_profile_uniform hk.M_nonneg h1 h2 hp
  have hLip_sub : IsEditLipschitz
      {x | 0 < (plantedMeasure d n bk t).real {(x.1, x.2.1)} ∧
        ∀ v, 0 < (bernoulliBoolMeasure s).real {x.2.2 v}}
      (2 * L) (pinnedLogLik bk t) := fun x hx x' hx' => by
    have hcw : ∀ z : RegPairing d n × (Fin n → Ω) × (Fin n → Bool),
        0 < (plantedMeasure d n bk t).real {(z.1, z.2.1)} →
        IsPartialPairing z.1 ∧ 0 < partialConfigWeight bk z.1 t z.2.1 := fun z hz => by
      refine ⟨hsupp _ hz, ?_⟩
      rw [plantedMeasure, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos] at hz
      by_contra hle; push Not at hle
      have h0 : partialConfigWeight bk z.1 t z.2.1 = 0 :=
        le_antisymm hle (hk.partialConfigWeight_nonneg z.1 z.2.1)
      simp [h0] at hz
    exact (hLip_all n).2.2 x (hcw x hx.1) x' (hcw x' hx'.1)
  have hqK : K' * Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * b ^ 2 / (2 * L) ^ 2 := by
    have hlt := hN₁ n hn_N1
    have h1 := (div_lt_div_iff₀ hn_pos hK').mp hlt
    have h2 : K' * Real.log ((n : ℝ) + 1) < (b ^ 2 / (2 * L) ^ 2) * (n : ℝ) := by linarith
    calc K' * Real.log ((n : ℝ) + 1) ≤ (b ^ 2 / (2 * L) ^ 2) * (n : ℝ) := h2.le
      _ = (n : ℝ) * b ^ 2 / (2 * L) ^ 2 := by ring
  have htail := (hE1 (plantedMeasure d n bk t) (fun _ => bernoulliBoolMeasure s)
    (profileCenter d n (d * n / 2) bk t) hsupp hunif hprof_tail (by positivity : 0 < 2 * L)
    hLip_sub).2 b hb hqK
  let P := (plantedMeasure d n bk t).prod (revealMeasure n s)
  have hsub : {x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) |
        b * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
          ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P} ⊆
      {x | b * (n : ℝ) < |pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
          ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P|} := fun x hx => by
    have hx' : b * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
        ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P := hx
    exact lt_of_lt_of_le hx' (le_abs_self _)
  have habsorb : C' * Real.exp (-c' * ((n : ℝ) * b ^ 2 / (2 * L) ^ 2)) ≤
      Real.exp (-(α / 2) * (n : ℝ)) := by
    have h1 : Real.log (max C' 1) ≤ (α / 2) * (n : ℝ) := by
      have hceil : 2 * Real.log (max C' 1) / α ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
      have := (div_le_iff₀ hα_pos).mp hceil
      linarith
    have hC'le : C' ≤ Real.exp ((α / 2) * (n : ℝ)) :=
      (le_max_left C' 1).trans
        ((Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C' 1))).symm.trans_le
          (Real.exp_le_exp.mpr h1))
    calc C' * Real.exp (-c' * ((n : ℝ) * b ^ 2 / (2 * L) ^ 2))
        = C' * Real.exp (-α * (n : ℝ)) := by congr 2; dsimp only [α]; ring
      _ ≤ Real.exp ((α / 2) * (n : ℝ)) * Real.exp (-α * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC'le (Real.exp_pos _).le
      _ = Real.exp (-(α / 2) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have : IsProbabilityMeasure (revealMeasure n s) := isProbabilityMeasure_revealMeasure n hs0 hs1
  exact (measureReal_mono hsub).trans (htail.trans habsorb)

/-- **Uniform variance bound for `F = log 𝒵_G + ℓ_s` on partial pairings (Appendix E.3, Step 2)**:
`Var_{ℚ_{n,j}}(F) ≤ V n log(n + 1)` uniformly over `s ∈ [0, 1]` and `θ₀ ≤ 2j / (d n)`. -/
theorem variance_pinnedFreeEnergy_le {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t θ₀ : ℝ}
    (hk : SafeBetheKernel bk t) (hθ₀ : 0 < θ₀) :
    ∃ V : ℝ, 0 < V ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ n j : ℕ, n₀ ≤ n → 2 * j ≤ d * n →
        θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
        ∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
            ∫ z, pinnedFreeEnergy bk t (z.1.1, z.1.2, z.2) ∂P) ^ 2 ∂P ≤
          V * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨L, hL, hLip_all⟩ := pinned_observables_isEditLipschitz (d := d) hk
  obtain ⟨C, c, K, hC, hc, hK, n₀, hn₀, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t hθ₀
    hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum hk.quad_le_one hk.exists_switch
  obtain ⟨_, _, _, V₀, _, _, _, hV₀, hE1⟩ :=
    lemma_E1_profile_concentration (d := d) (Ω := Ω) hC hc hK.le
  refine ⟨V₀ * L ^ 2, by positivity, n₀, hn₀, fun s hs0 hs1 n j hn hj2 hθj => ?_⟩
  have : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  obtain ⟨ha_pos, _, hprof_tail⟩ := hE3 n j hn hj2 hθj
  have : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hsupp : ∀ y, 0 < (plantedPartialMeasure d n j bk t).real {y} → IsPartialPairing y.1 :=
    fun y hy => (plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg ha_pos hy).1
  have hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
      intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 →
      (plantedPartialMeasure d n j bk t).real {y₁} = (plantedPartialMeasure d n j bk t).real {y₂} :=
    fun y₁ y₂ h1 h2 hp => plantedPartialMeasure_real_profile_uniform hk.M_nonneg h1 h2 hp
  have hLip_sub : IsEditLipschitz
      {x | 0 < (plantedPartialMeasure d n j bk t).real {(x.1, x.2.1)} ∧
        ∀ v, 0 < (bernoulliBoolMeasure s).real {x.2.2 v}}
      L (pinnedFreeEnergy bk t) := fun x hx x' hx' => by
    have hcw : ∀ z : RegPairing d n × (Fin n → Ω) × (Fin n → Bool),
        0 < (plantedPartialMeasure d n j bk t).real {(z.1, z.2.1)} →
        IsPartialPairing z.1 ∧ 0 < partialConfigWeight bk z.1 t z.2.1 := fun z hz => by
      refine ⟨hsupp _ hz, ?_⟩
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos] at hz
      by_contra hle; push Not at hle
      have h0 : partialConfigWeight bk z.1 t z.2.1 = 0 :=
        le_antisymm hle (hk.partialConfigWeight_nonneg z.1 z.2.1)
      simp [h0] at hz
    exact (hLip_all n).1 x (hcw x hx.1) x' (hcw x' hx'.1)
  exact (hE1 (plantedPartialMeasure d n j bk t) (fun _ => bernoulliBoolMeasure s)
    (profileCenter d n j bk t) hsupp hunif hprof_tail hL hLip_sub).1

end Step1EditLipschitz

end Papers.arxiv_2610_40510
