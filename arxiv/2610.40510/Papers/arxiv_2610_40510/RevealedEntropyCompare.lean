module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.RevealedEntropyVar

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Revealed Entropy Comparison Bounds: Mask Representation, `s`-Lipschitzness, and Profile Comparison

Step 4 comparison bounds for **Lemma 4.20** (`lem:revealed-entropy-bound`, Appendix E.3) and mask
helpers reused in **Lemma 5.6** (`lem:exponential-overlap`, Section 5.2) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. **Reveal-mask representation**: `revealMask`, `maskProb`, `maskPrior`, and the pointwise
   monotonicity/Lipschitz bound on fixed graphs.
2. **Monotonicity and Lipschitz continuity in `s`**: `pinnedLogLik_expectation_mono_and_lip`
   (`0 ≤ 𝔼[ℓ_v] - 𝔼[ℓ_u] ≤ (v - u) n C_π` for `0 ≤ u ≤ v ≤ 1`).
3. **Profile-mean comparison across edge counts**: `abs_planted_pinnedFreeEnergy_sub_le`
   (`|g_{n,j} - g_{n,j'}| ≤ C₁ n |2j/n - 2j'/n| + C₂ n √(log(n+1)/n)`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Reveal-Mask Representation and `s`-Monotonicity / Lipschitz Bound -/

section RevealMaskAndSLip

/-- Revealed spin mask `v ↦ if ξ v = true then some (σ v) else none`. -/
@[expose] def revealMask {n : ℕ} {Ω : Type*} (ξ : Fin n → Bool) (σ : Fin n → Ω) :
    Fin n → Option Ω := fun v => if ξ v = true then some (σ v) else none

/-- Marginal Gibbs probability `μ_g(revealMask ξ · = m)` of a revealed spin mask `m`. -/
@[expose] noncomputable def maskProb {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (ξ : Fin n → Bool)
    (m : Fin n → Option Ω) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m), partialGibbsProb bk g t σ

/-- Product prior weight `∏_{v : m v = some a} π_a(t)` of a revealed spin mask `m`. -/
@[expose] noncomputable def maskPrior {n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) (m : Fin n → Option Ω) : ℝ :=
  ∏ v : Fin n, match m v with
    | some a => (bk.π (t : ℂ) a).re
    | none => 1

private lemma fixed_graph_pinnedLogLik_diff {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (g : RegPairing d n)
    {ξ ξ' : Fin n → Bool} (hle : ∀ v : Fin n, ξ v = true → ξ' v = true) :
    let E (η : Fin n → Bool) : ℝ :=
      ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ * pinnedLogLik bk t (g, σ, η)
    let Cπ : ℝ := ∑ a : Ω, (-Real.log ((bk.π (t : ℂ) a).re))
    0 ≤ E ξ' - E ξ ∧
      E ξ' - E ξ ≤
        (#(Finset.univ.filter fun v : Fin n => ξ v = false ∧ ξ' v = true) : ℝ) * Cπ := by
  intro E Cπ
  have hZ_pos : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
  have hμ_eq : ∀ σ, partialGibbsProb bk g t σ =
      partialConfigWeight bk g t σ / partialPartitionFn bk g t := fun σ => by
    simp [partialGibbsProb, hZ_pos.ne']
  have hμ_nn : ∀ σ, 0 ≤ partialGibbsProb bk g t σ := fun σ => by
    rw [hμ_eq]; exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZ_pos.le
  have hCπ_ge : ∀ a : Ω, -Real.log ((bk.π (t : ℂ) a).re) ≤ Cπ := fun a =>
    Finset.single_le_sum
      (fun b _ => neg_nonneg.mpr (Real.log_nonpos (hk.π_nonneg b) (hk.π_le_one b)))
      (Finset.mem_univ a)
  have hmaskPrior_pos : ∀ m : Fin n → Option Ω, 0 < maskPrior bk t m := fun m =>
    Finset.prod_pos fun v _ => by
      cases m v with | none => exact zero_lt_one | some a => exact hk.π_pos a
  have hmaskProb_nn : ∀ η m, 0 ≤ maskProb bk g t η m := fun η m =>
    Finset.sum_nonneg fun σ _ => hμ_nn σ
  let Valid (η : Fin n → Bool) : Finset (Fin n → Option Ω) :=
    Finset.univ.filter fun m => ∀ v : Fin n, (m v).isSome ↔ η v = true
  have hmask_valid : ∀ η σ, revealMask η σ ∈ Valid η := fun η σ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by cases h : η v <;> simp [revealMask, h]⟩
  have hE_eq : ∀ η : Fin n → Bool, E η = ∑ m ∈ Valid η,
      maskProb bk g t η m *
        (Real.log (maskProb bk g t η m) - Real.log (maskPrior bk t m)) := fun η => by
    dsimp only [E]
    rw [← Finset.sum_fiberwise_of_maps_to (g := revealMask η) (t := Valid η)
      (fun σ _ => hmask_valid η σ)]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm0 : maskProb bk g t η m = 0
    · rw [hm0, zero_mul]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have h0 : partialGibbsProb bk g t σ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ_nn τ).mp hm0 σ hσ
      rw [h0, zero_mul]
    · have hm_pos : 0 < maskProb bk g t η m := lt_of_le_of_ne (hmaskProb_nn η m) (Ne.symm hm0)
      have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask η σ = m),
          pinnedLogLik bk t (g, σ, η) =
            Real.log (maskProb bk g t η m) - Real.log (maskPrior bk t m) := fun σ hσ => by
        have hmeq : revealMask η σ = m := (Finset.mem_filter.mp hσ).2
        have hfilt_eq : Finset.univ.filter (fun ς : Fin n → Ω => ∀ v, η v = true → ς v = σ v) =
            Finset.univ.filter (fun ς : Fin n → Ω => revealMask η ς = m) := by
          ext ς; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hmeq,
            funext_iff, revealMask]
          exact ⟨fun h v => by by_cases hv : η v = true <;> simp [hv, h v],
            fun h v hv => by simpa [hv] using h v⟩
        have hpin_eq : pinnedPartitionFn bk g t σ η / partialPartitionFn bk g t =
            maskProb bk g t η m := by
          unfold pinnedPartitionFn maskProb
          rw [hfilt_eq, Finset.sum_div]
          exact Finset.sum_congr rfl fun ς _ => (hμ_eq ς).symm
        have hpin_pos : 0 < pinnedPartitionFn bk g t σ η := by
          have : pinnedPartitionFn bk g t σ η = maskProb bk g t η m * partialPartitionFn bk g t :=
            (div_eq_iff hZ_pos.ne').mp hpin_eq
          rw [this]; exact mul_pos hm_pos hZ_pos
        have hlog_prior : Real.log (maskPrior bk t m) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin n => η v = true),
              Real.log ((bk.π (t : ℂ) (σ v)).re) := by
          rw [maskPrior, Real.log_prod fun v _ => by
              cases m v with | none => exact one_ne_zero | some a => exact (hk.π_pos a).ne',
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hv := congrFun hmeq v
          dsimp only [revealMask] at hv
          by_cases hη : η v = true <;> simp [← hv, hη]
        unfold pinnedLogLik pinnedFreeEnergy
        rw [← hpin_eq, Real.log_div hpin_pos.ne' hZ_pos.ne', hlog_prior]; ring
      rw [Finset.sum_congr rfl fun σ hσ => by rw [hconst σ hσ], ← Finset.sum_mul]; rfl
  let coarsen (m' : Fin n → Option Ω) : Fin n → Option Ω :=
    fun v => if ξ v = true then m' v else none
  let diffPrior (m' : Fin n → Option Ω) : ℝ :=
    ∏ v : Fin n, if ξ v = true then 1 else match m' v with
      | some a => (bk.π (t : ℂ) a).re
      | none => 1
  have hcoarsen_mem : ∀ m' ∈ Valid ξ', coarsen m' ∈ Valid ξ := fun m' hm' =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by
      have hv := (Finset.mem_filter.mp hm').2 v
      by_cases hξ : ξ v = true
      · simp [coarsen, hξ, hv, hle v hξ]
      · simp [coarsen, hξ]⟩
  have hprior_split : ∀ m' : Fin n → Option Ω,
      maskPrior bk t m' = maskPrior bk t (coarsen m') * diffPrior m' := fun m' => by
    unfold maskPrior diffPrior coarsen
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hξ : ξ v = true <;> simp [hξ]
  have hdiffPrior_pos : ∀ m', 0 < diffPrior m' := fun m' =>
    Finset.prod_pos fun v _ => by
      by_cases hξ : ξ v = true
      · simp [hξ]
      · simp only [hξ]
        cases m' v with | none => exact zero_lt_one | some a => exact hk.π_pos a
  have hprob_marg : ∀ m ∈ Valid ξ,
      ∑ m' ∈ (Valid ξ').filter (fun m' => coarsen m' = m), maskProb bk g t ξ' m' =
        maskProb bk g t ξ m := fun m hm => by
    have hcomp : ∀ σ : Fin n → Ω, coarsen (revealMask ξ' σ) = revealMask ξ σ := fun σ =>
      funext fun v => by
        by_cases hξ : ξ v = true
        · simp [coarsen, revealMask, hξ, hle v hξ]
        · simp [coarsen, revealMask, hξ]
    unfold maskProb
    rw [← Finset.sum_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨m', ⟨_, hcm⟩, hrm⟩ => by rw [← hcomp σ, hrm, hcm],
        fun hrm => ⟨revealMask ξ' σ, ⟨hmask_valid ξ' σ, by rw [hcomp σ, hrm]⟩, rfl⟩⟩
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun σ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdiff_sum : ∀ m ∈ Valid ξ,
      ∑ m' ∈ (Valid ξ').filter (fun m' => coarsen m' = m), diffPrior m' = 1 := fun m hm => by
    have hD : ∀ v : Fin n, (∑ opt ∈ (Finset.univ : Finset (Option Ω)).filter
        (fun opt => (opt.isSome ↔ ξ' v = true) ∧ (ξ v = true → opt = m v)),
        if ξ v = true then (1 : ℝ) else match opt with
          | some a => (bk.π (t : ℂ) a).re
          | none => 1) = 1 := fun v => by
      by_cases hξ : ξ v = true
      · have hmv : (m v).isSome = true := (Finset.mem_filter.mp hm).2 v |>.mpr hξ
        have hfilt : (Finset.univ : Finset (Option Ω)).filter
            (fun opt => (opt.isSome ↔ ξ' v = true) ∧ (ξ v = true → opt = m v)) = {m v} := by
          ext opt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2 hξ, fun h => ⟨by rw [h, hmv, hle v hξ], fun _ => h⟩⟩
        rw [hfilt]; simp [hξ]
      · by_cases hξ' : ξ' v = true
        · have hfilt : (Finset.univ : Finset (Option Ω)).filter
              (fun opt => (opt.isSome ↔ ξ' v = true) ∧ (ξ v = true → opt = m v)) =
              Finset.univ.image Option.some := by
            ext opt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              hξ, hξ']
            cases opt <;> simp
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Option.some_injective Ω h)]
          simpa [hξ] using hk.π_sum
        · have hfilt : (Finset.univ : Finset (Option Ω)).filter
              (fun opt => (opt.isSome ↔ ξ' v = true) ∧ (ξ v = true → opt = m v)) = {none} := by
            ext opt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              hξ, hξ']
            cases opt <;> simp
          rw [hfilt]; simp [hξ]
    have hprod_sum := Fintype.prod_sum (fun (v : Fin n) (opt : Option Ω) =>
      if (opt.isSome ↔ ξ' v = true) ∧ (ξ v = true → opt = m v) then
        (if ξ v = true then (1 : ℝ) else match opt with
          | some a => (bk.π (t : ℂ) a).re
          | none => 1)
      else 0)
    have hprod1 : (∏ v : Fin n, ∑ opt : Option Ω,
        if (opt.isSome ↔ ξ' v = true) ∧ (ξ v = true → opt = m v) then
          (if ξ v = true then (1 : ℝ) else match opt with
            | some a => (bk.π (t : ℂ) a).re
            | none => 1)
        else 0) = 1 := Finset.prod_eq_one fun v _ => by rw [← Finset.sum_filter]; exact hD v
    rw [hprod1] at hprod_sum
    have hfilt_eq : (Valid ξ').filter (fun m' => coarsen m' = m) =
        Finset.univ.filter (fun m' => m' ∈ Valid ξ' ∧ coarsen m' = m) := by
      ext m'; simp
    rw [hprod_sum, hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m' _ => ?_
    by_cases hcond : ∀ v : Fin n, ((m' v).isSome ↔ ξ' v = true) ∧ (ξ v = true → m' v = m v)
    · have hm'V : m' ∈ Valid ξ' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => (hcond v).1⟩
      have hcm' : coarsen m' = m := funext fun v => by
        by_cases hξ : ξ v = true
        · simp [coarsen, hξ, (hcond v).2 hξ]
        · have hmnone : m v = none := Option.not_isSome_iff_eq_none.mp (fun hs =>
            hξ (((Finset.mem_filter.mp hm).2 v).mp hs))
          simp [coarsen, hξ, hmnone]
      simp only [hm'V, hcm', and_self, ↓reduceIte, diffPrior]
      exact Finset.prod_congr rfl fun v _ =>
        (ite_eq_left_iff.mpr fun hn => absurd (hcond v) hn).symm
    · have hnot : ¬ (m' ∈ Valid ξ' ∧ coarsen m' = m) := by
        rintro ⟨hm'V, hcm'⟩
        apply hcond; intro v
        refine ⟨(Finset.mem_filter.mp hm'V).2 v, fun hξ => ?_⟩
        simpa [coarsen, hξ] using congrFun hcm' v
      simp only [hnot, ↓reduceIte]
      push Not at hcond
      obtain ⟨v₀, hv₀⟩ := hcond
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      have : ¬ (((m' v₀).isSome ↔ ξ' v₀ = true) ∧ (ξ v₀ = true → m' v₀ = m v₀)) := by
        intro ⟨h1, h2⟩; exact (hv₀ h1).2 (h2 (hv₀ h1).1)
      exact ite_eq_right_iff.mpr fun h => absurd h this
  have hdiff_eq : E ξ' - E ξ = ∑ m' ∈ Valid ξ',
      maskProb bk g t ξ' m' * (Real.log (maskProb bk g t ξ' m') -
        Real.log (maskProb bk g t ξ (coarsen m') * diffPrior m')) := by
    rw [hE_eq ξ', hE_eq ξ]
    have hEξ : ∑ m ∈ Valid ξ,
        maskProb bk g t ξ m * (Real.log (maskProb bk g t ξ m) - Real.log (maskPrior bk t m)) =
        ∑ m' ∈ Valid ξ', maskProb bk g t ξ' m' *
          (Real.log (maskProb bk g t ξ (coarsen m')) - Real.log (maskPrior bk t (coarsen m'))) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := coarsen) (t := Valid ξ) hcoarsen_mem]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_congr rfl fun m' hm' => by rw [(Finset.mem_filter.mp hm').2],
        ← Finset.sum_mul, hprob_marg m hm]
    rw [hEξ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    by_cases hp0 : maskProb bk g t ξ' m' = 0
    · simp [hp0]
    · have hp_pos : 0 < maskProb bk g t ξ' m' := lt_of_le_of_ne (hmaskProb_nn ξ' m') (Ne.symm hp0)
      have hc_le : maskProb bk g t ξ' m' ≤ maskProb bk g t ξ (coarsen m') := by
        rw [← hprob_marg (coarsen m') (hcoarsen_mem m' hm')]
        exact Finset.single_le_sum (fun x _ => hmaskProb_nn ξ' x)
          (Finset.mem_filter.mpr ⟨hm', rfl⟩)
      have hc_pos : 0 < maskProb bk g t ξ (coarsen m') := lt_of_lt_of_le hp_pos hc_le
      rw [hprior_split m', Real.log_mul (hmaskPrior_pos _).ne' (hdiffPrior_pos m').ne',
        Real.log_mul hc_pos.ne' (hdiffPrior_pos m').ne']
      ring
  have hsum_P' : ∑ m' ∈ Valid ξ', maskProb bk g t ξ' m' = 1 := by
    unfold maskProb
    rw [Finset.sum_fiberwise_of_maps_to (g := revealMask ξ') (t := Valid ξ')
      (fun σ _ => hmask_valid ξ' σ)]
    simp_rw [hμ_eq, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  have hsum_P : ∑ m ∈ Valid ξ, maskProb bk g t ξ m = 1 := by
    unfold maskProb
    rw [Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid ξ)
      (fun σ _ => hmask_valid ξ σ)]
    simp_rw [hμ_eq, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  have hsum_W : ∑ m' ∈ Valid ξ', maskProb bk g t ξ (coarsen m') * diffPrior m' = 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := coarsen) (t := Valid ξ) hcoarsen_mem]
    have h1 : ∀ m ∈ Valid ξ,
        ∑ m' ∈ (Valid ξ').filter (fun m' => coarsen m' = m),
          maskProb bk g t ξ (coarsen m') * diffPrior m' = maskProb bk g t ξ m := fun m hm => by
      rw [Finset.sum_congr rfl fun m' hm' => by rw [(Finset.mem_filter.mp hm').2],
        ← Finset.mul_sum, hdiff_sum m hm, mul_one]
    rw [Finset.sum_congr rfl h1, hsum_P]
  constructor
  · rw [hdiff_eq]
    have hpt : ∀ m' ∈ Valid ξ',
        maskProb bk g t ξ' m' - maskProb bk g t ξ (coarsen m') * diffPrior m' ≤
        maskProb bk g t ξ' m' * (Real.log (maskProb bk g t ξ' m') -
          Real.log (maskProb bk g t ξ (coarsen m') * diffPrior m')) := fun m' hm' => by
      rw [mul_sub]
      refine gibbs_ineq_pointwise (hmaskProb_nn ξ' m')
        (mul_nonneg (hmaskProb_nn ξ _) (hdiffPrior_pos m').le) fun hw0 => ?_
      have hc0 : maskProb bk g t ξ (coarsen m') = 0 :=
        (mul_eq_zero.mp hw0).resolve_right (hdiffPrior_pos m').ne'
      have hle' : maskProb bk g t ξ' m' ≤ maskProb bk g t ξ (coarsen m') := by
        rw [← hprob_marg (coarsen m') (hcoarsen_mem m' hm')]
        exact Finset.single_le_sum (fun x _ => hmaskProb_nn ξ' x)
          (Finset.mem_filter.mpr ⟨hm', rfl⟩)
      exact le_antisymm (hc0 ▸ hle') (hmaskProb_nn ξ' m')
    have htot := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, hsum_P', hsum_W, sub_self] at htot
    exact htot
  · rw [hdiff_eq]
    have hpt : ∀ m' ∈ Valid ξ',
        maskProb bk g t ξ' m' * (Real.log (maskProb bk g t ξ' m') -
          Real.log (maskProb bk g t ξ (coarsen m') * diffPrior m')) ≤
        maskProb bk g t ξ' m' *
          ((#(Finset.univ.filter fun v : Fin n => ξ v = false ∧ ξ' v = true) : ℝ) * Cπ) := by
      intro m' hm'
      by_cases hp0 : maskProb bk g t ξ' m' = 0
      · simp [hp0]
      · have hp_pos : 0 < maskProb bk g t ξ' m' := lt_of_le_of_ne (hmaskProb_nn ξ' m') (Ne.symm hp0)
        have hle' : maskProb bk g t ξ' m' ≤ maskProb bk g t ξ (coarsen m') := by
          rw [← hprob_marg (coarsen m') (hcoarsen_mem m' hm')]
          exact Finset.single_le_sum (fun x _ => hmaskProb_nn ξ' x)
            (Finset.mem_filter.mpr ⟨hm', rfl⟩)
        have hc_pos : 0 < maskProb bk g t ξ (coarsen m') := lt_of_lt_of_le hp_pos hle'
        refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
        rw [Real.log_mul hc_pos.ne' (hdiffPrior_pos m').ne']
        have hlog_le : Real.log (maskProb bk g t ξ' m') ≤
            Real.log (maskProb bk g t ξ (coarsen m')) := Real.log_le_log hp_pos hle'
        have hdiff_log : -Real.log (diffPrior m') ≤
            (#(Finset.univ.filter fun v : Fin n => ξ v = false ∧ ξ' v = true) : ℝ) * Cπ := by
          dsimp only [diffPrior]
          rw [Real.log_prod fun v _ => by
              by_cases hξ : ξ v = true
              · simp [hξ]
              · simp only [hξ]
                cases m' v with | none => exact one_ne_zero | some a => exact (hk.π_pos a).ne',
            ← Finset.sum_neg_distrib]
          calc ∑ v : Fin n, -Real.log (if ξ v = true then 1 else match m' v with
                  | some a => (bk.π (t : ℂ) a).re | none => 1)
              ≤ ∑ v : Fin n, if ξ v = false ∧ ξ' v = true then Cπ else 0 :=
                Finset.sum_le_sum fun v _ => by
                  by_cases hξ : ξ v = true
                  · simp [hξ]
                  · have hξf : ξ v = false := Bool.eq_false_iff.mpr hξ
                    by_cases hξ' : ξ' v = true
                    · simp only [hξ, ↓reduceIte, hξ', and_self]
                      have his : (m' v).isSome = true := ((Finset.mem_filter.mp hm').2 v).mpr hξ'
                      cases hm'v : m' v with
                      | none => simp [hm'v] at his
                      | some a => exact hCπ_ge a
                    · have hnone : m' v = none := Option.not_isSome_iff_eq_none.mp fun hs =>
                        hξ' (((Finset.mem_filter.mp hm').2 v).mp hs)
                      simp [hξ, hξ', hnone]
            _ = (#(Finset.univ.filter fun v : Fin n => ξ v = false ∧ ξ' v = true) : ℝ) * Cπ := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        linarith
    exact (Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.sum_mul, hsum_P', one_mul])

/-- **Monotonicity and Lipschitz continuity of `s ↦ 𝔼[ℓ_s]` (Appendix E.3, Step 4)**:
for `0 ≤ u ≤ v ≤ 1`, `0 ≤ 𝔼[ℓ_v] - 𝔼[ℓ_u] ≤ (v - u) n C_π`. -/
theorem pinnedLogLik_expectation_mono_and_lip {d n j : ℕ} (hj : 2 * j ≤ d * n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (ha : 0 < partialFirstMoment d n j bk t) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    let Eu := ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2)
      ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n u))
    let Ev := ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2)
      ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n v))
    let Cπ : ℝ := ∑ a : Ω, (-Real.log ((bk.π (t : ℂ) a).re))
    0 ≤ Ev - Eu ∧ Ev - Eu ≤ (v - u) * (n : ℝ) * Cπ := by
  intro Eu Ev Cπ
  have hcm_prob : IsProbabilityMeasure (cmPartialMeasure d n j) :=
    isProbabilityMeasure_cmPartialMeasure hj
  have hq_prob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hu1 : u ≤ 1 := huv.trans hv1
  have hv0 : 0 ≤ v := hu0.trans huv
  let wG (g : RegPairing d n) : ℝ :=
    (cmPartialMeasure d n j).real {g} * partialPartitionFn bk g t / partialFirstMoment d n j bk t
  have hwG_nn : ∀ g, 0 ≤ wG g := fun g =>
    div_nonneg (mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) ha.le
  have hwG_sum : ∑ g : RegPairing d n, wG g = 1 := by
    simp only [wG, ← Finset.sum_div]
    have hint : (∑ g : RegPairing d n, (cmPartialMeasure d n j).real {g} *
        partialPartitionFn bk g t) = partialFirstMoment d n j bk t := by
      rw [partialFirstMoment, integral_fintype Integrable.of_finite]; rfl
    rw [hint, div_self ha.ne']
  let Eg (g : RegPairing d n) (η : Fin n → Bool) : ℝ :=
    ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ * pinnedLogLik bk t (g, σ, η)
  have hE_rewrite : ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
      ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2)
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) =
      ∑ g : RegPairing d n, wG g * ∑ η : Fin n → Bool,
        (∏ i : Fin n, if η i = true then s else 1 - s) * Eg g η := fun s hs0 hs1 => by
    have := isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
    rw [revealMeasure, integral_prod_pi_eq_sum (plantedPartialMeasure d n j bk t)
      (fun _ : Fin n => bernoulliBoolMeasure s)
      (fun x => pinnedLogLik bk t (x.1.1, x.1.2, x.2)), Fintype.sum_prod_type]
    have hber : ∀ b : Bool, (bernoulliBoolMeasure s).real {b} = if b = true then s else 1 - s := by
      intro b; cases b
      · simp [bernoulliBoolMeasure_real_false hs1]
      · simp [bernoulliBoolMeasure_real_true hs0]
    simp_rw [hber]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only [Eg]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha]
    have hZne : partialPartitionFn bk g t ≠ 0 := (hk.partialPartitionFn_pos g).ne'
    simp only [wG, partialGibbsProb, hZne, ↓reduceIte]
    field_simp [hZne, ha.ne']
  let w3 : Fin 3 → ℝ := fun k => if k = 0 then u else if k = 1 then v - u else 1 - v
  have hw3_nn : ∀ k : Fin 3, 0 ≤ w3 k := fun k => by
    fin_cases k <;> simp [w3] <;> linarith
  have hw3_sum : ∑ k : Fin 3, w3 k = 1 := by simp [Fin.sum_univ_three, w3]
  let ξOf (c : Fin n → Fin 3) : Fin n → Bool := fun i => decide (c i = 0)
  let ξ'Of (c : Fin n → Fin 3) : Fin n → Bool := fun i => decide (c i = 0 ∨ c i = 1)
  have hle_c : ∀ c : Fin n → Fin 3, ∀ i : Fin n, ξOf c i = true → ξ'Of c i = true := by
    intro c i h; simp only [ξOf, ξ'Of, decide_eq_true_eq] at h ⊢; exact .inl h
  have hmarg_u : ∀ (f : (Fin n → Bool) → ℝ),
      ∑ c : Fin n → Fin 3, (∏ i : Fin n, w3 (c i)) * f (ξOf c) =
        ∑ η : Fin n → Bool, (∏ i : Fin n, if η i = true then u else 1 - u) * f η := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ξOf) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2], ← Finset.sum_mul]
    congr 1
    have hprod := Fintype.prod_sum (fun (i : Fin n) (k : Fin 3) =>
      if decide (k = 0) = η i then w3 k else 0)
    rw [show (∏ i : Fin n, ∑ k : Fin 3, if decide (k = 0) = η i then w3 k else 0) =
        ∏ i : Fin n, if η i = true then u else 1 - u from Finset.prod_congr rfl fun i _ => by
      cases h : η i <;> simp [Fin.sum_univ_three, w3]] at hprod
    rw [hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hceq : ξOf c = η
    · simp only [hceq, ↓reduceIte]
      exact Finset.prod_congr rfl fun i _ => by
        have hi : decide (c i = 0) = η i := congrFun hceq i
        rw [ite_eq_left_iff.mpr fun hn => absurd hi hn]
    · simp only [hceq, ↓reduceIte]
      have hex : ∃ i, decide (c i = 0) ≠ η i := by
        by_contra hall; push Not at hall; exact hceq (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun hp => absurd hp hi₀)).symm
  have hmarg_v : ∀ (f : (Fin n → Bool) → ℝ),
      ∑ c : Fin n → Fin 3, (∏ i : Fin n, w3 (c i)) * f (ξ'Of c) =
        ∑ η : Fin n → Bool, (∏ i : Fin n, if η i = true then v else 1 - v) * f η := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ξ'Of) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2], ← Finset.sum_mul]
    congr 1
    have hprod := Fintype.prod_sum (fun (i : Fin n) (k : Fin 3) =>
      if decide (k = 0 ∨ k = 1) = η i then w3 k else 0)
    rw [show (∏ i : Fin n, ∑ k : Fin 3, if decide (k = 0 ∨ k = 1) = η i then w3 k else 0) =
        ∏ i : Fin n, if η i = true then v else 1 - v from Finset.prod_congr rfl fun i _ => by
      cases h : η i <;> simp [Fin.sum_univ_three, w3]] at hprod
    rw [hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hceq : ξ'Of c = η
    · simp only [hceq, ↓reduceIte]
      exact Finset.prod_congr rfl fun i _ => by
        have hi : decide (c i = 0 ∨ c i = 1) = η i := congrFun hceq i
        rw [ite_eq_left_iff.mpr fun hn => absurd hi hn]
    · simp only [hceq, ↓reduceIte]
      have hex : ∃ i, decide (c i = 0 ∨ c i = 1) ≠ η i := by
        by_contra hall; push Not at hall; exact hceq (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun hp => absurd hp hi₀)).symm
  have hcount_exp : ∑ c : Fin n → Fin 3, (∏ i : Fin n, w3 (c i)) *
      (#(Finset.univ.filter fun i : Fin n => ξOf c i = false ∧ ξ'Of c i = true) : ℝ) =
      (v - u) * (n : ℝ) := by
    have hcard : ∀ c : Fin n → Fin 3,
        (#(Finset.univ.filter fun i : Fin n => ξOf c i = false ∧ ξ'Of c i = true) : ℝ) =
          ∑ i : Fin n, if c i = 1 then (1 : ℝ) else 0 := fun c => by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : (ξOf c i = false ∧ ξ'Of c i = true) ↔ c i = 1 := by
        generalize hk : c i = k
        fin_cases k <;> simp [ξOf, ξ'Of, hk]
      by_cases hci : c i = 1
      · simp [hiff.mpr hci, hci]
      · simp [mt hiff.mp hci, hci]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin n,
        ∑ c : Fin n → Fin 3, (∏ j : Fin n, w3 (c j)) * (if c i = 1 then (1 : ℝ) else 0) =
          v - u := fun i => by
      have hprod := Fintype.prod_sum (fun (j : Fin n) (k : Fin 3) =>
        if j = i then (if k = 1 then w3 k else 0) else w3 k)
      have hlhs : (∏ j : Fin n, ∑ k : Fin 3,
          if j = i then (if k = 1 then w3 k else 0) else w3 k) = v - u := by
        rw [Finset.prod_eq_single i]
        · simp [w3]
        · intro j _ hji; simp [hji, hw3_sum]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hlhs] at hprod
      rw [hprod]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hci : c i = 1
      · simp only [hci, ↓reduceIte, mul_one]
        exact Finset.prod_congr rfl fun j _ => by
          by_cases hji : j = i
          · subst hji; simp [hci]
          · simp [hji]
      · simp only [hci, ↓reduceIte, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hci])).symm
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hdiff_rew : Ev - Eu = ∑ g : RegPairing d n, wG g *
      ∑ c : Fin n → Fin 3, (∏ i : Fin n, w3 (c i)) * (Eg g (ξ'Of c) - Eg g (ξOf c)) := by
    dsimp only [Ev, Eu]
    rw [hE_rewrite v hv0 hv1, hE_rewrite u hu0 hu1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← mul_sub, ← hmarg_v (Eg g), ← hmarg_u (Eg g), ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hdiff_rew]
  constructor
  · exact Finset.sum_nonneg fun g _ => mul_nonneg (hwG_nn g)
      (Finset.sum_nonneg fun c _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw3_nn _)
        (fixed_graph_pinnedLogLik_diff hk g (hle_c c)).1)
  · calc ∑ g : RegPairing d n, wG g *
            ∑ c : Fin n → Fin 3, (∏ i : Fin n, w3 (c i)) * (Eg g (ξ'Of c) - Eg g (ξOf c))
        ≤ ∑ g : RegPairing d n, wG g *
            ∑ c : Fin n → Fin 3, (∏ i : Fin n, w3 (c i)) *
              ((#(Finset.univ.filter fun i : Fin n => ξOf c i = false ∧ ξ'Of c i = true) : ℝ) *
                Cπ) :=
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
              (fixed_graph_pinnedLogLik_diff hk g (hle_c c)).2
              (Finset.prod_nonneg fun i _ => hw3_nn _)) (hwG_nn g)
      _ = (v - u) * (n : ℝ) * Cπ := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, hcount_exp]
          rw [hwG_sum, one_mul]

end RevealMaskAndSLip

/-! ### 2. Profile-Mean Comparison Across Pairing Counts (Appendix E.3, Step 4) -/

section ProfileComparison

/-- **Profile-mean comparison for `pinnedFreeEnergy` across pairing counts (Appendix E.3, Step 4)**:
`|g_{n,j} - g_{n,j'}| ≤ C₁ n |2j/n - 2j'/n| + C₂ n √(log(n+1)/n)` uniformly over
`θ₀ ≤ 2 j / (d n)` and `θ₀ ≤ 2 j' / (d n)`. -/
theorem abs_planted_pinnedFreeEnergy_sub_le {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t θ₀ : ℝ} (hk : SafeBetheKernel bk t) (hθ₀ : 0 < θ₀) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ n j j' : ℕ, n₀ ≤ n →
        2 * j ≤ d * n → θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) →
        2 * j' ≤ d * n → θ₀ ≤ (2 * (j' : ℝ)) / ((d * n : ℕ) : ℝ) →
        |∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
            ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) -
          ∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
            ∂((plantedPartialMeasure d n j' bk t).prod (revealMeasure n s))| ≤
          C₁ * (n : ℝ) * |(2 * (j : ℝ) / (n : ℝ)) - (2 * (j' : ℝ) / (n : ℝ))| +
            C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨L, hL, hLip_all⟩ := pinned_observables_isEditLipschitz (d := d) hk
  obtain ⟨_, _, _, _, _, _, n₁, hn₁, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t hθ₀
    hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum hk.quad_le_one hk.exists_switch
  obtain ⟨Cm, hCm, n₂, hn₂, hmom⟩ := plantedPartial_profile_moment_le hd hk hθ₀ (m := 1) le_rfl
  let K : ℝ := (2 * (d : ℝ) + 2) * L
  have hK_pos : 0 < K := by positivity
  refine ⟨2 * K, 2 * K * Cm, by positivity, by positivity, max n₁ n₂,
    le_trans hn₂ (le_max_right _ _), fun s hs0 hs1 n j j' hn hj2 hθj hj'2 hθj' => ?_⟩
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have ha_j : 0 < partialFirstMoment d n j bk t := (hE3 n j hn_n1 hj2 hθj).1
  have ha_j' : 0 < partialFirstMoment d n j' bk t := (hE3 n j' hn_n1 hj'2 hθj').1
  have hμ_prob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_j
  have hμ'_prob : IsProbabilityMeasure (plantedPartialMeasure d n j' bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_j'
  let μ := plantedPartialMeasure d n j bk t
  let μ' := plantedPartialMeasure d n j' bk t
  let ν : Fin n → Measure Bool := fun _ => bernoulliBoolMeasure s
  have : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  let H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ := pinnedFreeEnergy bk t
  let profs : Finset (IntProfile Ω) :=
    (Finset.univ : Finset (RegPairing d n × (Fin n → Ω))).image fun y => intProfileOf y.1 y.2
  let wP (m : Measure (RegPairing d n × (Fin n → Ω))) (p : IntProfile Ω) : ℝ :=
    ∑ y ∈ profileFiber d n p, m.real {y}
  have hdecomp : ∀ (jj : ℕ) (hjj : 0 < partialFirstMoment d n jj bk t),
      let m := plantedPartialMeasure d n jj bk t
      (∀ p, 0 ≤ wP m p) ∧
      (∑ p ∈ profs, wP m p = 1) ∧
      (∀ p, 0 < wP m p → (profileFiber d n p).Nonempty ∧
        ∀ y ∈ profileFiber d n p, IsPartialPairing y.1 ∧ 0 < partialConfigWeight bk y.1 t y.2) ∧
      (∫ x, H (x.1.1, x.1.2, x.2) ∂(m.prod (revealMeasure n s)) =
        ∑ p ∈ profs, wP m p * profileCondMean p ν H) := fun jj hjj => by
    intro m
    have hm_prob : IsProbabilityMeasure m :=
      isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg hjj
    have hnn : ∀ p, 0 ≤ wP m p := fun p => Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have hsupp_pp : ∀ y, 0 < m.real {y} → IsPartialPairing y.1 := fun y hy =>
      (plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg hjj hy).1
    have hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
        intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 → m.real {y₁} = m.real {y₂} :=
      fun y₁ y₂ h1 h2 hp => plantedPartialMeasure_real_profile_uniform hk.M_nonneg h1 h2 hp
    have hsum1 : ∑ p ∈ profs, wP m p = 1 := by
      have htot : ∑ y : RegPairing d n × (Fin n → Ω), m.real {y} = 1 := by simp
      rw [← htot, ← Finset.sum_fiberwise_of_maps_to (g := fun y : RegPairing d n × (Fin n → Ω) =>
        intProfileOf y.1 y.2) (t := profs)
        (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_subset (fun y hy => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_profileFiber.mp hy).2⟩) fun y hy hnot => ?_
      by_contra hne
      have hpos : 0 < m.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      exact hnot (mem_profileFiber.mpr ⟨hsupp_pp y hpos, (Finset.mem_filter.mp hy).2⟩)
    have hpos_fib : ∀ p, 0 < wP m p → (profileFiber d n p).Nonempty ∧
        ∀ y ∈ profileFiber d n p, IsPartialPairing y.1 ∧ 0 < partialConfigWeight bk y.1 t y.2 := by
      intro p hp
      have hex : ∃ y₀ ∈ profileFiber d n p, 0 < m.real {y₀} := by
        by_contra h; push Not at h
        have h0 : wP m p = 0 := Finset.sum_eq_zero fun y hy =>
          le_antisymm (h y hy) measureReal_nonneg
        linarith
      obtain ⟨y₀, hy₀, hmy₀⟩ := hex
      refine ⟨⟨y₀, hy₀⟩, fun y hy => ?_⟩
      obtain ⟨hg, hpy⟩ := mem_profileFiber.mp hy
      obtain ⟨hg₀, hpy₀⟩ := mem_profileFiber.mp hy₀
      have hmy : 0 < m.real {y} := by rwa [hunif y y₀ hg hg₀ (hpy.trans hpy₀.symm)]
      refine ⟨hg, ?_⟩
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg hjj] at hmy
      by_contra hle; push Not at hle
      have h0 : partialConfigWeight bk y.1 t y.2 = 0 :=
        le_antisymm hle (hk.partialConfigWeight_nonneg y.1 y.2)
      simp [h0] at hmy
    have hint : ∫ x, H (x.1.1, x.1.2, x.2) ∂(m.prod (revealMeasure n s)) =
        ∑ p ∈ profs, wP m p * profileCondMean p ν H := by
      rw [revealMeasure, integral_prod_pi_eq_sum m (fun _ : Fin n => bernoulliBoolMeasure s)
          (fun x => H (x.1.1, x.1.2, x.2)),
        ← Finset.sum_fiberwise_of_maps_to (g := fun y : RegPairing d n × (Fin n → Ω) =>
          intProfileOf y.1 y.2) (t := profs)
          (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsub_eq : ∑ y ∈ Finset.univ.filter (fun y : RegPairing d n × (Fin n → Ω) =>
            intProfileOf y.1 y.2 = p),
            m.real {y} * ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) * H (y.1, y.2, ξ) =
          ∑ y ∈ profileFiber d n p,
            m.real {y} * ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) * H (y.1, y.2, ξ) := by
        symm
        refine Finset.sum_subset (fun y hy => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_profileFiber.mp hy).2⟩) fun y hy hnot => ?_
        have hm0 : m.real {y} = 0 := by
          by_contra hne
          exact hnot (mem_profileFiber.mpr
            ⟨hsupp_pp y (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)),
              (Finset.mem_filter.mp hy).2⟩)
        simp [hm0]
      rw [hsub_eq]
      by_cases hfe : (profileFiber d n p).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hfe
        have hconst : ∀ y ∈ profileFiber d n p, m.real {y} = m.real {y₀} := fun y hy =>
          hunif y y₀ (mem_profileFiber.mp hy).1 (mem_profileFiber.mp hy₀).1
            ((mem_profileFiber.mp hy).2.trans (mem_profileFiber.mp hy₀).2.symm)
        have hwP_eq : wP m p = (#(profileFiber d n p) : ℝ) * m.real {y₀} := by
          unfold wP
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard_pos : (0 : ℝ) < (#(profileFiber d n p) : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y₀, hy₀⟩)
        rw [Finset.sum_congr rfl fun y hy => by rw [hconst y hy], ← Finset.mul_sum,
          hwP_eq, profileCondMean]
        field_simp [hcard_pos.ne']
      · rw [Finset.not_nonempty_iff_eq_empty] at hfe
        simp [wP, hfe]
    exact ⟨hnn, hsum1, hpos_fib, hint⟩
  obtain ⟨hw_nn, hw_sum, hw_pos, hI1⟩ := hdecomp j ha_j
  obtain ⟨hw'_nn, hw'_sum, hw'_pos, hI2⟩ := hdecomp j' ha_j'
  change |∫ x, H (x.1.1, x.1.2, x.2) ∂(μ.prod (revealMeasure n s)) -
      ∫ x, H (x.1.1, x.1.2, x.2) ∂(μ'.prod (revealMeasure n s))| ≤ _
  rw [hI1, hI2]
  have hdouble : (∑ p ∈ profs, wP μ p * profileCondMean p ν H) -
      (∑ p' ∈ profs, wP μ' p' * profileCondMean p' ν H) =
      ∑ p ∈ profs, ∑ p' ∈ profs,
        wP μ p * wP μ' p' * (profileCondMean p ν H - profileCondMean p' ν H) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ p ∈ profs, ∑ p' ∈ profs, wP μ p * wP μ' p' * profileCondMean p ν H) =
        ∑ p ∈ profs, wP μ p * profileCondMean p ν H :=
      Finset.sum_congr rfl fun p _ => by
        rw [show (∑ p' ∈ profs, wP μ p * wP μ' p' * profileCondMean p ν H) =
            (∑ p' ∈ profs, wP μ' p') * (wP μ p * profileCondMean p ν H) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p' _ => by ring,
          hw'_sum, one_mul]
    have h2 : (∑ p ∈ profs, ∑ p' ∈ profs, wP μ p * wP μ' p' * profileCondMean p' ν H) =
        ∑ p' ∈ profs, wP μ' p' * profileCondMean p' ν H := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p' _ => by
        rw [show (∑ p ∈ profs, wP μ p * wP μ' p' * profileCondMean p' ν H) =
            (∑ p ∈ profs, wP μ p) * (wP μ' p' * profileCondMean p' ν H) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring,
          hw_sum, one_mul]
    rw [h1, h2]
  have hP_sum : ∑ a : Ω, ∑ b : Ω, (bk.P (t : ℂ) a b).re = 1 := by
    calc ∑ a : Ω, ∑ b : Ω, (bk.P (t : ℂ) a b).re
        = ∑ a : Ω, (bk.π (t : ℂ) a).re * ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by rw [hk.P_eq a b]; ring
      _ = 1 := by simp [hk.M_row_sum, hk.π_sum]
  have hcenter_dist : profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t) =
      2 * |(2 * (j : ℝ) / (n : ℝ)) - (2 * (j' : ℝ) / (n : ℝ))| := by
    have hP_nn : ∀ a b, 0 ≤ (bk.P (t : ℂ) a b).re := fun a b => by
      rw [hk.P_eq a b]
      exact mul_nonneg (mul_nonneg (hk.π_nonneg a) (hk.π_nonneg b)) (hk.M_nonneg a b)
    unfold profileL1Dist profileCenter
    have h1 : ∑ a : Ω, |(bk.π (t : ℂ) a).re - (bk.π (t : ℂ) a).re| = 0 := by simp
    have h2 : ∑ a : Ω, ∑ b : Ω,
        |(2 * (j : ℝ) / (n : ℝ)) * (bk.P (t : ℂ) a b).re -
          (2 * (j' : ℝ) / (n : ℝ)) * (bk.P (t : ℂ) a b).re| =
        |(2 * (j : ℝ) / (n : ℝ)) - (2 * (j' : ℝ) / (n : ℝ))| := by
      simp_rw [← sub_mul, abs_mul, abs_of_nonneg (hP_nn _ _), ← Finset.mul_sum, hP_sum, mul_one]
    have h3 : ∑ a : Ω,
        |((d : ℝ) - 2 * (j : ℝ) / (n : ℝ)) * (bk.π (t : ℂ) a).re -
          ((d : ℝ) - 2 * (j' : ℝ) / (n : ℝ)) * (bk.π (t : ℂ) a).re| =
        |(2 * (j : ℝ) / (n : ℝ)) - (2 * (j' : ℝ) / (n : ℝ))| := by
      have hsub : ∀ a : Ω, ((d : ℝ) - 2 * (j : ℝ) / (n : ℝ)) * (bk.π (t : ℂ) a).re -
          ((d : ℝ) - 2 * (j' : ℝ) / (n : ℝ)) * (bk.π (t : ℂ) a).re =
          -((2 * (j : ℝ) / (n : ℝ)) - (2 * (j' : ℝ) / (n : ℝ))) * (bk.π (t : ℂ) a).re := fun _ =>
        by ring
      simp_rw [hsub, abs_mul, abs_neg, abs_of_nonneg (hk.π_nonneg _), ← Finset.mul_sum,
        hk.π_sum, mul_one]
    rw [h1, h2, h3]; ring
  have htri : ∀ p₁ p₂ p₃ : PairingProfile Ω,
      profileL1Dist p₁ p₃ ≤ profileL1Dist p₁ p₂ + profileL1Dist p₂ p₃ := fun p₁ p₂ p₃ => by
    unfold profileL1Dist
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      abs_sub_le (p₁.ρ a) (p₂.ρ a) (p₃.ρ a)
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
        abs_sub_le (p₁.W a b) (p₂.W a b) (p₃.W a b)
    have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      abs_sub_le (p₁.u a) (p₂.u a) (p₃.u a)
    simp_rw [Finset.sum_add_distrib] at h1 h2 h3; linarith
  have hsymm : ∀ p₁ p₂ : PairingProfile Ω,
      profileL1Dist p₁ p₂ = profileL1Dist p₂ p₁ := fun p₁ p₂ => by
    unfold profileL1Dist; simp_rw [abs_sub_comm]
  have hD_sum : ∀ (jj : ℕ) (hjj : 0 < partialFirstMoment d n jj bk t),
      let m := plantedPartialMeasure d n jj bk t
      ∑ p ∈ profs, wP m p * profileL1Dist (profileOfInt n p) (profileCenter d n jj bk t) =
        ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n jj bk t) ∂m := fun jj hjj => by
    intro m
    have hm_prob : IsProbabilityMeasure m :=
      isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg hjj
    have hsupp_pp : ∀ y, 0 < m.real {y} → IsPartialPairing y.1 := fun y hy =>
      (plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg hjj hy).1
    rw [integral_fintype Integrable.of_finite,
      ← Finset.sum_fiberwise_of_maps_to (g := fun y : RegPairing d n × (Fin n → Ω) =>
        intProfileOf y.1 y.2) (t := profs)
        (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y))]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold wP
    rw [Finset.sum_mul]
    refine Finset.sum_subset (fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_profileFiber.mp hy).2⟩) (fun y hy hnot => ?_) |>.trans
        (Finset.sum_congr rfl fun y hy => by
          rw [smul_eq_mul, profileOf, (Finset.mem_filter.mp hy).2])
    · have hm0 : m.real {y} = 0 := by
        by_contra hne
        exact hnot (mem_profileFiber.mpr
          ⟨hsupp_pp y (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)),
            (Finset.mem_filter.mp hy).2⟩)
      simp [hm0]
  rw [hdouble]
  calc |∑ p ∈ profs, ∑ p' ∈ profs,
          wP μ p * wP μ' p' * (profileCondMean p ν H - profileCondMean p' ν H)|
      ≤ ∑ p ∈ profs, ∑ p' ∈ profs,
          wP μ p * wP μ' p' * |profileCondMean p ν H - profileCondMean p' ν H| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p' _ => by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn p) (hw'_nn p'))]))
    _ ≤ ∑ p ∈ profs, ∑ p' ∈ profs,
          wP μ p * wP μ' p' * (K * (n : ℝ) *
            (profileL1Dist (profileOfInt n p) (profileCenter d n j bk t) +
              profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t) +
              profileL1Dist (profileOfInt n p') (profileCenter d n j' bk t))) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_
        by_cases hpp' : 0 < wP μ p ∧ 0 < wP μ' p'
        · obtain ⟨hfib, hok⟩ := hw_pos p hpp'.1
          obtain ⟨hfib', hok'⟩ := hw'_pos p' hpp'.2
          have hlip_sub : IsEditLipschitz {x | ((x.1, x.2.1) ∈ profileFiber d n p ∨
              (x.1, x.2.1) ∈ profileFiber d n p') ∧
              ∀ v, 0 < (bernoulliBoolMeasure s).real {x.2.2 v}} L H :=
            fun x hx x' hx' => (hLip_all n).1 x (hx.1.elim (hok _) (hok' _))
              x' (hx'.1.elim (hok _) (hok' _))
          have hlip := profile_condMean_lip hfib hfib' (fun _ : Fin n => bernoulliBoolMeasure s)
            hL.le hlip_sub
          have hdist_tri : profileL1Dist (profileOfInt n p) (profileOfInt n p') ≤
              profileL1Dist (profileOfInt n p) (profileCenter d n j bk t) +
                profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t) +
                profileL1Dist (profileOfInt n p') (profileCenter d n j' bk t) := by
            have h1 := htri (profileOfInt n p) (profileCenter d n j bk t) (profileOfInt n p')
            have h2 := htri (profileCenter d n j bk t) (profileCenter d n j' bk t)
              (profileOfInt n p')
            rw [hsymm (profileCenter d n j' bk t) (profileOfInt n p')] at h2
            linarith
          exact mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_left hdist_tri (by positivity)))
            (mul_nonneg (hw_nn p) (hw'_nn p'))
        · have h0 : wP μ p * wP μ' p' = 0 := by
            rcases not_and_or.mp hpp' with h1 | h2
            · rw [le_antisymm (not_lt.mp h1) (hw_nn p), zero_mul]
            · rw [le_antisymm (not_lt.mp h2) (hw'_nn p'), mul_zero]
          simp [h0]
    _ = K * (n : ℝ) *
          ((∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ∂μ) +
          2 * |(2 * (j : ℝ) / (n : ℝ)) - (2 * (j' : ℝ) / (n : ℝ))| +
          (∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j' bk t) ∂μ')) := by
        rw [← hD_sum j ha_j, ← hD_sum j' ha_j', ← hcenter_dist]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hA : (∑ p ∈ profs, ∑ p' ∈ profs,
              wP μ p * wP μ' p' * (K * (n : ℝ) *
                profileL1Dist (profileOfInt n p) (profileCenter d n j bk t))) =
            K * (n : ℝ) * ∑ p ∈ profs,
              wP μ p * profileL1Dist (profileOfInt n p) (profileCenter d n j bk t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show (∑ p' ∈ profs, wP μ p * wP μ' p' * (K * (n : ℝ) *
                profileL1Dist (profileOfInt n p) (profileCenter d n j bk t))) =
              (∑ p' ∈ profs, wP μ' p') * (K * (n : ℝ) * (wP μ p *
                profileL1Dist (profileOfInt n p) (profileCenter d n j bk t))) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p' _ => by ring,
            hw'_sum, one_mul]
        have hB : (∑ p ∈ profs, ∑ p' ∈ profs,
              wP μ p * wP μ' p' * (K * (n : ℝ) *
                profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t))) =
            K * (n : ℝ) *
              profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t) := by
          have h1 : ∀ p, ∑ p' ∈ profs, wP μ p * wP μ' p' * (K * (n : ℝ) *
              profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t)) =
              wP μ p * (K * (n : ℝ) *
                profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t)) := fun p => by
            rw [show (∑ p' ∈ profs, wP μ p * wP μ' p' * (K * (n : ℝ) *
                  profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t))) =
                (∑ p' ∈ profs, wP μ' p') * (wP μ p * (K * (n : ℝ) *
                  profileL1Dist (profileCenter d n j bk t) (profileCenter d n j' bk t))) by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p' _ => by ring,
              hw'_sum, one_mul]
          rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.sum_mul, hw_sum, one_mul]
        have hC : (∑ p ∈ profs, ∑ p' ∈ profs,
              wP μ p * wP μ' p' * (K * (n : ℝ) *
                profileL1Dist (profileOfInt n p') (profileCenter d n j' bk t))) =
            K * (n : ℝ) * ∑ p' ∈ profs,
              wP μ' p' * profileL1Dist (profileOfInt n p') (profileCenter d n j' bk t) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [show (∑ p ∈ profs, wP μ p * wP μ' p' * (K * (n : ℝ) *
                profileL1Dist (profileOfInt n p') (profileCenter d n j' bk t))) =
              (∑ p ∈ profs, wP μ p) * (K * (n : ℝ) * (wP μ' p' *
                profileL1Dist (profileOfInt n p') (profileCenter d n j' bk t))) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring,
            hw_sum, one_mul]
        rw [hA, hB, hC]
    _ ≤ 2 * K * (n : ℝ) * |(2 * (j : ℝ) / (n : ℝ)) - (2 * (j' : ℝ) / (n : ℝ))| +
          2 * K * Cm * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
        have hm1 : ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ∂μ ≤
            Cm * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
          simpa [pow_one] using hmom n j hn_n2 hj2 hθj
        have hm2 : ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j' bk t) ∂μ' ≤
            Cm * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
          simpa [pow_one] using hmom n j' hn_n2 hj'2 hθj'
        nlinarith [mul_pos hK_pos hn_pos]

end ProfileComparison

end Papers.arxiv_2610_40510
