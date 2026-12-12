module

/-
Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0).
-/

public import Papers.arxiv_2610_40510.RevealedEntropy

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coloring-Endpoint Quantitative Uniform Overlap (Appendix E.4 Step 3)

Proves the quantitative `x`-uniform planted exponential overlap decay `PottsUniformOverlapExpHyp`
near the proper `q`-coloring endpoint `β = 0` (`d ≥ 3`, `q ≥ 3`) for Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. Little-`o(s)` variational maximum at `β = 0` (`potts_coloring_maxRevealedBethe_little_o_s`) and
   uniform upper-semicontinuity of `maxRevealedBethe (pottsKernel d q) d x s` as `x ↓ 0`
   (`potts_maxRevealedBethe_unif_near_zero`).
2. Explicit `O_{d,q}(1 + log (1 / x))` edit-Lipschitz bound for `pinnedLogLik (pottsKernel d q) x`
   (`potts_pinnedLogLik_isEditLipschitz`) and `x`-explicit exponential upper tail with rate
   `c_tail * (1 + log (1 / x)) ^ (-2 : ℤ)` via `lemma_E3_potts_uniform` and
   `lemma_E1_profile_concentration` (`potts_pinnedLogLik_exp_tail_uniform`).
3. Assembly into `potts_uniform_exponential_overlap : PottsUniformOverlapExpHyp d q`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

section PottsUniformOverlap

private lemma integrable_continuous_compact_unif {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  let g : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  exact Integrable.of_bound hf.aestronglyMeasurable ‖g‖
    (ae_of_all _ fun x => BoundedContinuousFunction.norm_coe_le_norm g x)

private lemma abs_fin_prod_sub_le_unif {k : ℕ} {A B : Fin k → ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i, |A i| ≤ M) (hB : ∀ i, |B i| ≤ M) (hAB : ∀ i, |A i - B i| ≤ δ) :
    |∏ i : Fin k, A i - ∏ i : Fin k, B i| ≤ (k : ℝ) * M ^ (k - 1) * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : A 0 * (∏ i : Fin k, A i.succ) - B 0 * (∏ i : Fin k, B i.succ) =
        (A 0 - B 0) * (∏ i : Fin k, A i.succ) +
        B 0 * ((∏ i : Fin k, A i.succ) - (∏ i : Fin k, B i.succ)) := by ring
    rw [hsplit]
    have hprodA : |∏ i : Fin k, A i.succ| ≤ M ^ k := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hA i.succ).trans_eq
        (by simp)
    have hih := ih (fun i => hA i.succ) (fun i => hB i.succ) (fun i => hAB i.succ)
    have h1 : |(A 0 - B 0) * ∏ i : Fin k, A i.succ| ≤ δ * M ^ k := by
      rw [abs_mul]; exact mul_le_mul (hAB 0) hprodA (abs_nonneg _) ((abs_nonneg _).trans (hAB 0))
    have h2 : |B 0 * ((∏ i : Fin k, A i.succ) - (∏ i : Fin k, B i.succ))| ≤
        M * ((k : ℝ) * M ^ (k - 1) * δ) := by
      rw [abs_mul]; exact mul_le_mul (hB 0) hih (abs_nonneg _) hM
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Nat.zero_add, Nat.sub_self, pow_zero, Nat.cast_one,
        one_mul, mul_one] at h1 h2 ⊢
      exact (abs_add_le _ _).trans (by linarith)
    | succ m =>
      have hpow : M * ((m + 1 : ℕ) * M ^ m * δ) = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * δ := by
        rw [pow_succ]; ring
      have hcast : (((m + 1 + 1 : ℕ) : ℝ)) * M ^ (m + 1) * δ =
          δ * M ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * δ := by
        push_cast; ring
      simp only [Nat.add_sub_cancel] at h2 ⊢
      rw [hpow] at h2
      exact (abs_add_le _ _).trans (by linarith)

/-- Little-`o(s)` variational maximum at the proper `q`-coloring endpoint `β = 0` (`q ≥ 3`)
under `UniqueVariationalMaximizer (pottsKernel d q) d 0`. -/
private lemma potts_coloring_maxRevealedBethe_little_o_s {d q : ℕ} (hq : 3 ≤ q)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d 0) :
    Tendsto (fun s : ℝ => maxRevealedBethe (pottsKernel d q) d 0 s / s) (𝓝[>] 0) (𝓝 0) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hπ_eq : ∀ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re = 1 / (q : ℝ) :=
    pottsKernel_π_re d (by omega) le_rfl
  have hπ_pos : ∀ a : Fin q, 0 < ((pottsKernel d q).π (0 : ℂ) a).re := fun a => by
    rw [hπ_eq a]; positivity
  have hπ_sum : ∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re = 1 := by
    simp only [hπ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hqpos.ne'
  let π₀ : Simplex (Fin q) := ⟨fun a => ((pottsKernel d q).π (0 : ℂ) a).re,
    fun a => (hπ_pos a).le, hπ_sum⟩
  let Pπ := CavityMessageDist (fun a : Fin q => ((pottsKernel d q).π (0 : ℂ) a).re)
  have hne : Pπ.Nonempty := ⟨diracMessageDist π₀, diracMessageDist_mem π₀⟩
  have hB_dirac : betheFunctionalInt (pottsKernel d q) d 0 (diracMessageDist π₀) = 0 := by
    simpa using betheFunctional_dirac (pottsKernel d q) (pottsKernel_P_im d q 0)
      hπ_pos hπ_sum (d : ℝ)
  have hP_dirac : bethePinningTerm (pottsKernel d q) 0 (diracMessageDist π₀) = 0 := by
    simp only [bethePinningTerm, diracMessageDist, ProbabilityMeasure.coe_mk, integral_dirac]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hrow : ∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * π₀.1 b = 1 := by
      have hma := potts_M_apply d (q := q) (by omega) le_rfl a π₀
      simp only [Complex.ofReal_zero] at hma
      rw [hma]; simp [π₀, hπ_eq a]
    simp [hrow]
  have hmax_att : ∀ s : ℝ, ∃ ν₀ ∈ Pπ,
      (∀ ν ∈ Pπ, revealedBetheFunctional (pottsKernel d q) d 0 s ν ≤
        revealedBetheFunctional (pottsKernel d q) d 0 s ν₀) ∧
      maxRevealedBethe (pottsKernel d q) d 0 s =
        revealedBetheFunctional (pottsKernel d q) d 0 s ν₀ := fun s => by
    obtain ⟨ν₀, hν₀_mem, hν₀_max⟩ := (isCompact_cavityMessageDist _).exists_isMaxOn hne
      (continuous_revealedBetheFunctional (pottsKernel d q) d 0 s).continuousOn
    refine ⟨ν₀, hν₀_mem, fun ν hν => hν₀_max hν, ?_⟩
    unfold maxRevealedBethe
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ hne) ?_
      rintro _ ⟨ν, hν, rfl⟩; exact hν₀_max hν
    · refine le_csSup ?_ ⟨ν₀, hν₀_mem, rfl⟩
      exact ⟨revealedBetheFunctional (pottsKernel d q) d 0 s ν₀,
        by rintro _ ⟨ν, hν, rfl⟩; exact hν₀_max hν⟩
  have hmax_nn : ∀ s : ℝ, 0 ≤ maxRevealedBethe (pottsKernel d q) d 0 s := fun s => by
    obtain ⟨ν₀, _, hmax, heq⟩ := hmax_att s
    rw [heq]
    have h0 : revealedBetheFunctional (pottsKernel d q) d 0 s (diracMessageDist π₀) = 0 := by
      simp [revealedBetheFunctional, hB_dirac, hP_dirac]
    calc (0 : ℝ) = revealedBetheFunctional (pottsKernel d q) d 0 s (diracMessageDist π₀) := h0.symm
      _ ≤ revealedBetheFunctional (pottsKernel d q) d 0 s ν₀ := hmax _ (diracMessageDist_mem π₀)
  have hB_le0 : ∀ ν ∈ Pπ, betheFunctionalInt (pottsKernel d q) d 0 ν ≤ 0 := fun ν hν => by
    by_cases hdir : ν = diracMessageDist π₀
    · rw [hdir]; exact hB_dirac.le
    · refine (huniq ν hν fun π' hπ' hEq => hdir ?_).le
      have hπeq : π' = π₀ := Subtype.ext hπ'
      exact hπeq ▸ hEq
  have hpin_le1 : ∀ ν : ProbabilityMeasure (Simplex (Fin q)),
      bethePinningTerm (pottsKernel d q) 0 ν ≤ 1 := fun ν => by
    have hpt : ∀ μ : Simplex (Fin q),
        ∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re *
          ((∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b) - 1) ^ 2 ≤ 1 := fun μ => by
      calc ∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re *
              ((∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b) - 1) ^ 2
          ≤ ∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re * 1 := Finset.sum_le_sum fun a _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hπ_pos a).le
            obtain ⟨hlo, hhi⟩ := potts_M_apply_bounds d (q := q) (by omega) le_rfl zero_le_one a μ
            simp only [Complex.ofReal_zero] at hlo hhi
            nlinarith
        _ = 1 := by simp [hπ_sum]
    have hcont : Continuous (fun μ : Simplex (Fin q) =>
        ∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re *
          ((∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b) - 1) ^ 2) :=
      continuous_finsetSum _ fun a _ => continuous_const.mul
        (((continuous_finsetSum _ fun b _ =>
          continuous_const.mul (continuous_simplex_coord b)).sub continuous_const).pow 2)
    have hmono := integral_mono (integrable_continuous_compact_unif (ν : Measure _) hcont)
      (integrable_const (1 : ℝ)) hpt
    simpa [bethePinningTerm] using hmono
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : Set (ProbabilityMeasure (Simplex (Fin q))) :=
    Pπ ∩ {ν | ε / 2 ≤ (d : ℝ) * bethePinningTerm (pottsKernel d q) 0 ν}
  have hK_cpt : IsCompact K :=
    ((isClosed_cavityMessageDist _).inter
      (isClosed_le continuous_const
        (continuous_const.mul (continuous_bethePinningTerm (pottsKernel d q) 0)))).isCompact
  let B : ℝ := (d : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hB_le : ∀ ν, (d : ℝ) * bethePinningTerm (pottsKernel d q) 0 ν ≤ B := fun ν => by
    have := mul_le_mul_of_nonneg_left (hpin_le1 ν) (Nat.cast_nonneg d)
    dsimp only [B]; linarith
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
      maxRevealedBethe (pottsKernel d q) d 0 s ≤ (ε / 2) * s := by
    by_cases hKe : K.Nonempty
    · obtain ⟨νK, hνKK, hνK_max⟩ := hK_cpt.exists_isMaxOn hKe
        (continuous_betheFunctionalInt (pottsKernel d q) d 0).continuousOn
      have hνK_ne : νK ≠ diracMessageDist π₀ := by
        intro hEq
        have hge : ε / 2 ≤ (d : ℝ) * bethePinningTerm (pottsKernel d q) 0 νK := hνKK.2
        rw [hEq, hP_dirac, mul_zero] at hge
        linarith
      have hmK_neg : betheFunctionalInt (pottsKernel d q) d 0 νK < 0 :=
        huniq νK hνKK.1 fun π' hπ' hEq =>
          hνK_ne (by rw [show π' = π₀ from Subtype.ext hπ'] at hEq; exact hEq)
      let δ : ℝ := (-betheFunctionalInt (pottsKernel d q) d 0 νK) / B
      refine ⟨δ, div_pos (neg_pos.mpr hmK_neg) hB_pos, fun s hs0 hsδ => ?_⟩
      obtain ⟨νs, hνs_mem, _, hmax_eq⟩ := hmax_att s
      rw [hmax_eq]
      by_cases hνsK : νs ∈ K
      · have hB1 : betheFunctionalInt (pottsKernel d q) d 0 νs ≤
            betheFunctionalInt (pottsKernel d q) d 0 νK := hνK_max hνsK
        have hP1 : (d : ℝ) * s * bethePinningTerm (pottsKernel d q) 0 νs ≤ s * B := by
          have := mul_le_mul_of_nonneg_left (hB_le νs) hs0.le; linarith
        have hsB : s * B < -betheFunctionalInt (pottsKernel d q) d 0 νK := by
          have := (lt_div_iff₀ hB_pos).mp hsδ; linarith
        have hval : revealedBetheFunctional (pottsKernel d q) d 0 s νs < 0 := by
          unfold revealedBetheFunctional; linarith
        linarith [mul_pos (half_pos hε) hs0]
      · have hnot : (d : ℝ) * bethePinningTerm (pottsKernel d q) 0 νs < ε / 2 := by
          by_contra hge; push Not at hge; exact hνsK ⟨hνs_mem, hge⟩
        have hB1 := hB_le0 νs hνs_mem
        unfold revealedBetheFunctional
        have hmul : (d : ℝ) * s * bethePinningTerm (pottsKernel d q) 0 νs ≤ (ε / 2) * s := by
          have := mul_le_mul_of_nonneg_right hnot.le hs0.le; linarith
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKe
      refine ⟨1, zero_lt_one, fun s hs0 _ => ?_⟩
      obtain ⟨νs, hνs_mem, _, hmax_eq⟩ := hmax_att s
      rw [hmax_eq]
      have hnot : (d : ℝ) * bethePinningTerm (pottsKernel d q) 0 νs < ε / 2 := by
        by_contra hge; push Not at hge
        have : νs ∈ K := ⟨hνs_mem, hge⟩
        rw [hKe] at this; exact this
      have hB1 := hB_le0 νs hνs_mem
      unfold revealedBetheFunctional
      have hmul : (d : ℝ) * s * bethePinningTerm (pottsKernel d q) 0 νs ≤ (ε / 2) * s := by
        have := mul_le_mul_of_nonneg_right hnot.le hs0.le; linarith
      linarith
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hmax_nn s) hs.1.le)]
  have hle : maxRevealedBethe (pottsKernel d q) d 0 s / s ≤ ε / 2 :=
    (div_le_iff₀ hs.1).mpr (hδ_le s hs.1 hs.2)
  linarith

/-- Uniform upper-semicontinuity of `maxRevealedBethe (pottsKernel d q) d x s` as `x ↓ 0`
(Appendix E.4 Step 3). -/
private lemma potts_maxRevealedBethe_unif_near_zero {d q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q)
    {s ε : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ x_star : ℝ, 0 < x_star ∧ x_star ≤ 1 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) x_star,
      maxRevealedBethe (pottsKernel d q) d x s ≤
        maxRevealedBethe (pottsKernel d q) d 0 s + ε := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have huc : UniformContinuousOn (fun u : ℝ => u * Real.log u) (Set.Icc (0 : ℝ) ((2 : ℝ) ^ d)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_mul_log.continuousOn
  let ε' : ℝ := ε / (3 * (d : ℝ) + 3)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  let M_V : ℝ := 2 * (d : ℝ) * (2 : ℝ) ^ d + 2
  have hMV_pos : 0 < M_V := by positivity
  let x_star : ℝ := min 1 (min (δ' / (2 * M_V)) (ε / (12 * (d : ℝ) + 12)))
  have hx_star0 : 0 < x_star := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hx_star1 : x_star ≤ 1 := min_le_left _ _
  refine ⟨x_star, hx_star0, hx_star1, fun x hx => ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.trans hx_star1
  have hkx := safeBetheKernel_potts d (q := q) (by omega) hx0 hx1
  obtain ⟨νx, hνx_mem, _, hmax_x⟩ := exists_maximizer_revealedBetheFunctional hkx d s
  rw [hmax_x]
  have hπ0 : ∀ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re = 1 / (q : ℝ) := fun a => by
    simpa only [Complex.ofReal_zero] using pottsKernel_π_re d (q := q) (by omega) le_rfl a
  have hM0 : ∀ a b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re =
      (q : ℝ) * (if a = b then (0 : ℝ) else 1) / ((q : ℝ) - 1 + 0) := fun a b => by
    simpa only [Complex.ofReal_zero] using pottsKernel_M_re d (q := q) (by omega) le_rfl a b
  have hπ_eq_x : (fun a : Fin q => ((pottsKernel d q).π (x : ℂ) a).re) =
      fun a : Fin q => ((pottsKernel d q).π (0 : ℂ) a).re := funext fun a => by
    rw [pottsKernel_π_re d (q := q) (by omega) hx0.le a, hπ0 a]
  have hνx_mem0 : νx ∈ CavityMessageDist (fun a : Fin q => ((pottsKernel d q).π (0 : ℂ) a).re) := by
    rwa [← hπ_eq_x]
  have hbdd0 : BddAbove (revealedBetheFunctional (pottsKernel d q) d 0 s ''
      CavityMessageDist (fun a : Fin q => ((pottsKernel d q).π (0 : ℂ) a).re)) :=
    ((isCompact_cavityMessageDist _).image
      (continuous_revealedBetheFunctional (pottsKernel d q) d 0 s)).bddAbove
  have hle_max0 : revealedBetheFunctional (pottsKernel d q) d 0 s νx ≤
      maxRevealedBethe (pottsKernel d q) d 0 s := le_csSup hbdd0 ⟨νx, hνx_mem0, rfl⟩
  have hM_diff : ∀ a b : Fin q,
      |((pottsKernel d q).M (x : ℂ) a b).re - ((pottsKernel d q).M (0 : ℂ) a b).re| ≤ 2 * x := by
    intro a b
    rw [pottsKernel_M_re d (q := q) (by omega) hx0.le a b, hM0 a b]
    have hden1 : 0 < (q : ℝ) - 1 + x := by linarith
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, mul_zero, zero_div, sub_zero,
        abs_of_nonneg (div_nonneg (mul_nonneg hqpos.le hx0.le) hden1.le)]
      rw [div_le_iff₀ hden1]; nlinarith
    · simp only [hab, ↓reduceIte, mul_one, add_zero]
      have hsub : (q : ℝ) / ((q : ℝ) - 1 + x) - (q : ℝ) / ((q : ℝ) - 1) =
          -((q : ℝ) * x / (((q : ℝ) - 1 + x) * ((q : ℝ) - 1))) := by
        field_simp [hden1.ne', show (q : ℝ) - 1 ≠ 0 by linarith]; ring
      have hq1 : 0 < (q : ℝ) - 1 := by linarith
      have hprod_pos : 0 < ((q : ℝ) - 1 + x) * ((q : ℝ) - 1) := mul_pos hden1 hq1
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hqpos.le hx0.le) hprod_pos.le),
        div_le_iff₀ hprod_pos]
      have hq_sq : (q : ℝ) ≤ 2 * ((q : ℝ) - 1 + x) * ((q : ℝ) - 1) := by nlinarith
      nlinarith
  have hr_diff : ∀ (a : Fin q) (μ : Simplex (Fin q)),
      |(∑ b : Fin q, ((pottsKernel d q).M (x : ℂ) a b).re * μ.1 b) -
        (∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b)| ≤ 2 * x := fun a μ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : Fin q, |((pottsKernel d q).M (x : ℂ) a b).re * μ.1 b -
            ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b|
        = ∑ b : Fin q, |((pottsKernel d q).M (x : ℂ) a b).re -
            ((pottsKernel d q).M (0 : ℂ) a b).re| * μ.1 b := Finset.sum_congr rfl fun b _ => by
            rw [← sub_mul, abs_mul, abs_of_nonneg (μ.2.1 b)]
      _ ≤ ∑ b : Fin q, (2 * x) * μ.1 b :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hM_diff a b) (μ.2.1 b)
      _ = 2 * x := by rw [← Finset.mul_sum, μ.2.2, mul_one]
  have h2x_lt : 2 * x < δ' := by
    have h1 : x ≤ δ' / (2 * M_V) := hx.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : x * (2 * M_V) ≤ δ' := (le_div_iff₀ (by positivity)).mp h1
    have hMV2 : (2 : ℝ) ≤ M_V := by
      dsimp only [M_V]; linarith [show (0 : ℝ) ≤ 2 * (d : ℝ) * (2 : ℝ) ^ d by positivity]
    nlinarith [hx0, h2, hMV2]
  have hV_diff : ∀ μ : Fin d → Simplex (Fin q),
      |cavityVertexFactor (pottsKernel d q) d x μ *
          Real.log (cavityVertexFactor (pottsKernel d q) d x μ) -
        cavityVertexFactor (pottsKernel d q) d 0 μ *
          Real.log (cavityVertexFactor (pottsKernel d q) d 0 μ)| ≤ ε' := fun μ => by
    have hV_mem : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        cavityVertexFactor (pottsKernel d q) d t μ ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ d) :=
      fun t ht0 ht1 => by
        unfold cavityVertexFactor
        refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg
            (by rw [pottsKernel_π_re d (q := q) (by omega) ht0]; positivity)
            (Finset.prod_nonneg fun i _ =>
              (potts_M_apply_bounds d (q := q) (by omega) ht0 ht1 a (μ i)).1), ?_⟩
        calc ∑ a : Fin q, ((pottsKernel d q).π (t : ℂ) a).re *
                ∏ i : Fin d, ∑ b : Fin q, ((pottsKernel d q).M (t : ℂ) a b).re * (μ i).1 b
            ≤ ∑ _a : Fin q, (1 / (q : ℝ)) * (2 : ℝ) ^ d := Finset.sum_le_sum fun a _ => by
              rw [pottsKernel_π_re d (q := q) (by omega) ht0 a]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc ∏ i : Fin d, ∑ b : Fin q, ((pottsKernel d q).M (t : ℂ) a b).re * (μ i).1 b
                  ≤ ∏ _i : Fin d, (2 : ℝ) := Finset.prod_le_prod₀
                    (fun i _ => (potts_M_apply_bounds d (q := q) (by omega) ht0 ht1 a (μ i)).1)
                    (fun i _ => (potts_M_apply_bounds d (q := q) (by omega) ht0 ht1 a (μ i)).2)
                _ = (2 : ℝ) ^ d := by simp
          _ = (2 : ℝ) ^ d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                mul_one_div_cancel hqpos.ne', one_mul]
    have hV_dist : |cavityVertexFactor (pottsKernel d q) d x μ -
        cavityVertexFactor (pottsKernel d q) d 0 μ| < δ' := by
      unfold cavityVertexFactor
      simp_rw [pottsKernel_π_re d (q := q) (by omega) hx0.le,
        pottsKernel_π_re d (q := q) (by omega) le_rfl, Complex.ofReal_zero]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      have hterm : ∀ a : Fin q,
          |(1 / (q : ℝ)) * (∏ i : Fin d, ∑ b : Fin q,
              ((pottsKernel d q).M (x : ℂ) a b).re * (μ i).1 b) -
            (1 / (q : ℝ)) * (∏ i : Fin d, ∑ b : Fin q,
              ((pottsKernel d q).M (0 : ℂ) a b).re * (μ i).1 b)| ≤
          (1 / (q : ℝ)) * ((d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 * x)) := fun a => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact abs_fin_prod_sub_le_unif (M := 2) zero_le_two
          (fun i => by
            obtain ⟨h1, h2⟩ := potts_M_apply_bounds d (q := q) (by omega) hx0.le hx1 a (μ i)
            rw [abs_of_nonneg h1]; exact h2)
          (fun i => by
            obtain ⟨h1, h2⟩ := potts_M_apply_bounds d (q := q) (by omega) le_rfl zero_le_one a (μ i)
            simp only [Complex.ofReal_zero] at h1 h2
            rw [abs_of_nonneg h1]; exact h2)
          (fun i => hr_diff a (μ i))
      have hsum_le : ∑ a : Fin q,
            |(1 / (q : ℝ)) * (∏ i : Fin d, ∑ b : Fin q,
                ((pottsKernel d q).M (x : ℂ) a b).re * (μ i).1 b) -
              (1 / (q : ℝ)) * (∏ i : Fin d, ∑ b : Fin q,
                ((pottsKernel d q).M (0 : ℂ) a b).re * (μ i).1 b)| ≤
          (d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 * x) :=
        (Finset.sum_le_sum fun a _ => hterm a).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_one_div_cancel hqpos.ne', one_mul])
      have hpow_le : (2 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
      have h1 : x ≤ δ' / (2 * M_V) := hx.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : x * (2 * M_V) ≤ δ' := (le_div_iff₀ (by positivity)).mp h1
      have h3 : (d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 * x) ≤ (2 * (d : ℝ) * (2 : ℝ) ^ d) * x := by
        have := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg d)
        nlinarith [hx0]
      dsimp only [M_V] at h2
      nlinarith [hx0, hsum_le, h3, h2]
    have hdist_res := hδ' _ (hV_mem x hx0.le hx1) _ (hV_mem 0 le_rfl zero_le_one)
      (by rwa [Real.dist_eq])
    simpa only [Real.dist_eq] using hdist_res.le
  have hE_diff : ∀ p : Simplex (Fin q) × Simplex (Fin q),
      |cavityEdgeFactor (pottsKernel d q) x p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) x p.1 p.2) -
        cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2)| ≤ ε' := fun p => by
    have hE_mem : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        cavityEdgeFactor (pottsKernel d q) t p.1 p.2 ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ d) :=
      fun t ht0 ht1 => by
        have hrew : cavityEdgeFactor (pottsKernel d q) t p.1 p.2 =
            ∑ a : Fin q, p.1.1 a * ∑ b : Fin q, ((pottsKernel d q).M (t : ℂ) a b).re * p.2.1 b := by
          unfold cavityEdgeFactor
          exact Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [hrew]
        refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (p.1.2.1 a)
            (potts_M_apply_bounds d (q := q) (by omega) ht0 ht1 a p.2).1, ?_⟩
        calc ∑ a : Fin q, p.1.1 a * ∑ b : Fin q, ((pottsKernel d q).M (t : ℂ) a b).re * p.2.1 b
            ≤ ∑ a : Fin q, p.1.1 a * 2 := Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (potts_M_apply_bounds d (q := q) (by omega) ht0 ht1 a p.2).2
                (p.1.2.1 a)
          _ = 2 := by rw [← Finset.sum_mul, p.1.2.2, one_mul]
          _ ≤ (2 : ℝ) ^ d := by
              simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    have hE_dist : |cavityEdgeFactor (pottsKernel d q) x p.1 p.2 -
        cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2| < δ' := by
      have hrew : ∀ (t : ℝ), cavityEdgeFactor (pottsKernel d q) t p.1 p.2 =
          ∑ a : Fin q, p.1.1 a * ∑ b : Fin q, ((pottsKernel d q).M (t : ℂ) a b).re * p.2.1 b :=
        fun t => by
          unfold cavityEdgeFactor
          exact Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [hrew x, hrew 0, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      calc ∑ a : Fin q, |p.1.1 a * (∑ b : Fin q, ((pottsKernel d q).M (x : ℂ) a b).re * p.2.1 b) -
              p.1.1 a * (∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * p.2.1 b)|
          ≤ ∑ a : Fin q, p.1.1 a * (2 * x) := Finset.sum_le_sum fun a _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (p.1.2.1 a)]
            exact mul_le_mul_of_nonneg_left (hr_diff a p.2) (p.1.2.1 a)
        _ = 2 * x := by rw [← Finset.sum_mul, p.1.2.2, one_mul]
        _ < δ' := h2x_lt
    have hdist_res := hδ' _ (hE_mem x hx0.le hx1) _ (hE_mem 0 le_rfl zero_le_one)
      (by rwa [Real.dist_eq])
    simpa only [Real.dist_eq] using hdist_res.le
  have hP_diff : ∀ μ : Simplex (Fin q),
      |(∑ a : Fin q, ((pottsKernel d q).π (x : ℂ) a).re *
            ((∑ b : Fin q, ((pottsKernel d q).M (x : ℂ) a b).re * μ.1 b) - 1) ^ 2) -
        (∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re *
            ((∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b) - 1) ^ 2)| ≤
        4 * x := fun μ => by
    simp_rw [pottsKernel_π_re d (q := q) (by omega) hx0.le, hπ0]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin q, |(1 / (q : ℝ)) *
            ((∑ b : Fin q, ((pottsKernel d q).M (x : ℂ) a b).re * μ.1 b) - 1) ^ 2 -
            (1 / (q : ℝ)) *
            ((∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b) - 1) ^ 2|
        ≤ ∑ _a : Fin q, (1 / (q : ℝ)) * (4 * x) := Finset.sum_le_sum fun a _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let r1 := ∑ b : Fin q, ((pottsKernel d q).M (x : ℂ) a b).re * μ.1 b
          let r0 := ∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b
          obtain ⟨h1lo, h1hi⟩ := potts_M_apply_bounds d (q := q) (by omega) hx0.le hx1 a μ
          obtain ⟨h0lo, h0hi⟩ := potts_M_apply_bounds d (q := q) (by omega) le_rfl zero_le_one a μ
          simp only [Complex.ofReal_zero] at h0lo h0hi
          have hfac : (r1 - 1) ^ 2 - (r0 - 1) ^ 2 = (r1 - r0) * (r1 + r0 - 2) := by ring
          have hsum_abs : |r1 + r0 - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [hfac, abs_mul]
          calc |r1 - r0| * |r1 + r0 - 2| ≤ (2 * x) * 2 :=
                mul_le_mul (hr_diff a μ) hsum_abs (abs_nonneg _) (by positivity)
            _ = 4 * x := by ring
      _ = 4 * x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_one_div_cancel hqpos.ne', one_mul]
  have hcont_V : ∀ t : ℝ, Continuous (fun μ : Fin d → Simplex (Fin q) =>
      cavityVertexFactor (pottsKernel d q) d t μ *
        Real.log (cavityVertexFactor (pottsKernel d q) d t μ)) := fun t =>
    Real.continuous_mul_log.comp (continuous_finsetSum _ fun _ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((continuous_simplex_coord b).comp (continuous_apply i))))
  have hcont_E : ∀ t : ℝ, Continuous (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      cavityEdgeFactor (pottsKernel d q) t p.1 p.2 *
        Real.log (cavityEdgeFactor (pottsKernel d q) t p.1 p.2)) := fun t =>
    Real.continuous_mul_log.comp (continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ =>
        (((continuous_simplex_coord a).comp continuous_fst).mul continuous_const).mul
          ((continuous_simplex_coord b).comp continuous_snd))
  have hcont_P : ∀ t : ℝ, Continuous (fun μ : Simplex (Fin q) =>
      ∑ a : Fin q, ((pottsKernel d q).π (t : ℂ) a).re *
        ((∑ b : Fin q, ((pottsKernel d q).M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2) := fun t =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul
      (((continuous_finsetSum _ fun b _ =>
        continuous_const.mul (continuous_simplex_coord b)).sub continuous_const).pow 2)
  have hI_V : |(∫ μ : Fin d → Simplex (Fin q),
        cavityVertexFactor (pottsKernel d q) d x μ *
          Real.log (cavityVertexFactor (pottsKernel d q) d x μ)
        ∂Measure.pi (fun _ : Fin d => (νx : Measure (Simplex (Fin q))))) -
      (∫ μ : Fin d → Simplex (Fin q),
        cavityVertexFactor (pottsKernel d q) d 0 μ *
          Real.log (cavityVertexFactor (pottsKernel d q) d 0 μ)
        ∂Measure.pi (fun _ : Fin d => (νx : Measure (Simplex (Fin q)))))| ≤ ε' := by
    let P := Measure.pi (fun _ : Fin d => (νx : Measure (Simplex (Fin q))))
    rw [← integral_sub (integrable_continuous_compact_unif P (hcont_V x))
      (integrable_continuous_compact_unif P (hcont_V 0))]
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := P) (C := ε')
      (f := fun μ => cavityVertexFactor (pottsKernel d q) d x μ *
          Real.log (cavityVertexFactor (pottsKernel d q) d x μ) -
        cavityVertexFactor (pottsKernel d q) d 0 μ *
          Real.log (cavityVertexFactor (pottsKernel d q) d 0 μ))
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hV_diff μ)
    simpa [Real.norm_eq_abs, probReal_univ] using hnorm
  have hI_E : |(∫ p : Simplex (Fin q) × Simplex (Fin q),
        cavityEdgeFactor (pottsKernel d q) x p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) x p.1 p.2)
        ∂((νx : Measure (Simplex (Fin q))).prod (νx : Measure (Simplex (Fin q))))) -
      (∫ p : Simplex (Fin q) × Simplex (Fin q),
        cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2)
        ∂((νx : Measure (Simplex (Fin q))).prod (νx : Measure (Simplex (Fin q)))))| ≤ ε' := by
    let P := (νx : Measure (Simplex (Fin q))).prod (νx : Measure (Simplex (Fin q)))
    rw [← integral_sub (integrable_continuous_compact_unif P (hcont_E x))
      (integrable_continuous_compact_unif P (hcont_E 0))]
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := P) (C := ε')
      (f := fun p => cavityEdgeFactor (pottsKernel d q) x p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) x p.1 p.2) -
        cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2))
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hE_diff p)
    simpa [Real.norm_eq_abs, probReal_univ] using hnorm
  have hI_P : |bethePinningTerm (pottsKernel d q) x νx -
      bethePinningTerm (pottsKernel d q) 0 νx| ≤ 4 * x := by
    unfold bethePinningTerm
    rw [← integral_sub (integrable_continuous_compact_unif (νx : Measure _) (hcont_P x))
      (integrable_continuous_compact_unif (νx : Measure _) (hcont_P 0))]
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := (νx : Measure _))
      (C := 4 * x)
      (f := fun μ : Simplex (Fin q) => (∑ a : Fin q, ((pottsKernel d q).π (x : ℂ) a).re *
          ((∑ b : Fin q, ((pottsKernel d q).M (x : ℂ) a b).re * μ.1 b) - 1) ^ 2) -
        (∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re *
          ((∑ b : Fin q, ((pottsKernel d q).M (0 : ℂ) a b).re * μ.1 b) - 1) ^ 2))
      (ae_of_all _ fun μ => by simpa [Real.norm_eq_abs] using hP_diff μ)
    simpa [Real.norm_eq_abs, probReal_univ] using hnorm
  have hfunc_diff : revealedBetheFunctional (pottsKernel d q) d x s νx -
      revealedBetheFunctional (pottsKernel d q) d 0 s νx ≤ ε := by
    unfold revealedBetheFunctional betheFunctionalInt
    have h1 := (abs_le.mp hI_V).2
    have h2 := (abs_le.mp hI_E).1
    have h3 := (abs_le.mp hI_P).2
    have hε'_bd : (1 + (d : ℝ) / 2) * ε' ≤ 2 * ε / 3 := by
      dsimp only [ε']
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hε]
    have hx_bd : (d : ℝ) * s * (4 * x) ≤ ε / 3 := by
      have hx_e : x ≤ ε / (12 * (d : ℝ) + 12) :=
        hx.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hx_e' : x * (12 * (d : ℝ) + 12) ≤ ε := (le_div_iff₀ (by positivity)).mp hx_e
      have hds : (d : ℝ) * s ≤ (d : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith [hx0, hx_e', hds]
    nlinarith [h1, h2, h3, hε'_bd, hx_bd, show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity,
      show (0 : ℝ) ≤ (d : ℝ) * s by positivity]
  linarith

private lemma sum_edgeMult_touching_le_potts {d n : ℕ} {g : RegPairing d n}
    (hg : IsPartialPairing g) (S : Finset (Fin n)) :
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
    rcases mem_partialPairingEdges_iff.mp hmem with ⟨x, _, rfl⟩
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

private lemma card_agree_outside_le_potts {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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

/-- Explicit `O_{d,q}(1 + log (1 / x))` edit-Lipschitz bound for `pinnedLogLik (pottsKernel d q) x`
across all partial pairings and `x ∈ (0, 1]` (Appendix E.4 Step 3). -/
private lemma potts_pinnedLogLik_isEditLipschitz {d q : ℕ} (hq : 2 ≤ q) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) :
    IsEditLipschitz {z : RegPairing d n × (Fin n → Fin q) × (Fin n → Bool) | IsPartialPairing z.1}
      (((d : ℝ) + 2 * Real.log (q : ℝ) + 2) * (1 + Real.log (1 / x)))
      (pinnedLogLik (pottsKernel d q) x) := by
  have hk := safeBetheKernel_potts d hq hx0 hx1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hdenR : (0 : ℝ) < (q : ℝ) - 1 + x := by linarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hlog1x_nn : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx0).mpr hx1)
  let K_x : ℝ := 1 + Real.log (1 / x)
  have hKx_ge1 : 1 ≤ K_x := by dsimp only [K_x]; linarith
  have hKx_pos : 0 < K_x := lt_of_lt_of_le zero_lt_one hKx_ge1
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hM_bounds : ∀ a b : Fin q,
      x ≤ ((pottsKernel d q).M (x : ℂ) a b).re ∧
      ((pottsKernel d q).M (x : ℂ) a b).re ≤ 2 := fun a b => by
    rw [pottsKernel_M_re d hq hx0.le a b]
    constructor
    · rw [le_div_iff₀ hdenR]; split_ifs <;> nlinarith
    · rw [div_le_iff₀ hdenR]; split_ifs <;> nlinarith
  have hcw_pos : ∀ (h : RegPairing d n) (ς : Fin n → Fin q),
      0 < partialConfigWeight (pottsKernel d q) h x ς := fun h ς =>
    mul_pos (Finset.prod_pos fun v _ => hk.π_pos (ς v))
      (Finset.prod_pos fun e _ => by
        induction e using Sym2.ind with | _ u v => exact hx0.trans_le (hM_bounds _ _).1)
  have hpin_pos : ∀ (h : RegPairing d n) (σ : Fin n → Fin q) (ξ : Fin n → Bool),
      0 < pinnedPartitionFn (pottsKernel d q) h x σ ξ := fun h σ ξ =>
    pinnedPartitionFn_pos_of_pos hk (hcw_pos h σ) ξ
  have hgraph_lip : ∀ (g g' : RegPairing d n) (σ : Fin n → Fin q) (ξ : Fin n → Bool),
      |Real.log (pinnedPartitionFn (pottsKernel d q) g x σ ξ) -
          Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ ξ)| ≤
        K_x * (edgeSymDiff g g' : ℝ) := fun g g' σ ξ => by
    have habs_log_M : ∀ a b : Fin q,
        |Real.log ((pottsKernel d q).M (x : ℂ) a b).re| ≤ K_x := fun a b => by
      obtain ⟨hlo, hhi⟩ := hM_bounds a b
      have hpos : 0 < ((pottsKernel d q).M (x : ℂ) a b).re := hx0.trans_le hlo
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 := Real.log_le_log hx0 hlo
        dsimp only [K_x]; rw [one_div, Real.log_inv]; linarith
      · have h2 := Real.log_le_log hpos hhi
        dsimp only [K_x]; linarith
    have hone : ∀ h₁ h₂ : RegPairing d n,
        Real.log (pinnedPartitionFn (pottsKernel d q) h₁ x σ ξ) -
            Real.log (pinnedPartitionFn (pottsKernel d q) h₂ x σ ξ) ≤
          K_x * (edgeSymDiff h₁ h₂ : ℝ) := fun h₁ h₂ => by
      have hZ_le : pinnedPartitionFn (pottsKernel d q) h₁ x σ ξ ≤
          Real.exp (K_x * (edgeSymDiff h₁ h₂ : ℝ)) *
            pinnedPartitionFn (pottsKernel d q) h₂ x σ ξ := by
        rw [pinnedPartitionFn, pinnedPartitionFn, Finset.mul_sum]
        refine Finset.sum_le_sum fun ς _ => ?_
        rw [partialConfigWeight, partialConfigWeight, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ => hk.π_nonneg (ς v))
        rw [partialEdgeWeight_eq_prod_edgeMult, partialEdgeWeight_eq_prod_edgeMult, edgeSymDiff,
          Nat.cast_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun e _ => pow_nonneg (by
          induction e using Sym2.ind with | _ u v => exact hk.M_nonneg _ _) _) fun e _ => ?_
        induction e using Sym2.ind with | _ u v =>
          let w := ((pottsKernel d q).M (x : ℂ) (ς u) (ς v)).re
          have hw_pos : 0 < w := hx0.trans_le (hM_bounds (ς u) (ς v)).1
          change w ^ edgeMult h₁ s(u, v) ≤
            Real.exp (K_x * (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) -
              (edgeMult h₂ s(u, v) : ℤ)) : ℝ)) * w ^ edgeMult h₂ s(u, v)
          rw [show w ^ edgeMult h₁ s(u, v) = Real.exp (Real.log (w ^ edgeMult h₁ s(u, v))) from
                (Real.exp_log (pow_pos hw_pos _)).symm,
              show w ^ edgeMult h₂ s(u, v) = Real.exp (Real.log (w ^ edgeMult h₂ s(u, v))) from
                (Real.exp_log (pow_pos hw_pos _)).symm,
              ← Real.exp_add, Real.log_pow, Real.log_pow]
          refine Real.exp_le_exp.mpr ?_
          have habs_cast : |(edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)| =
              (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℝ) := by
            rw [show ((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) =
                ((((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℤ) : ℝ) by
                  push_cast; rfl,
              ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          have hdiff : ((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) * Real.log w ≤
              K_x * (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℝ) := by
            calc ((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) * Real.log w
                ≤ |((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) * Real.log w| :=
                  le_abs_self _
              _ = |(edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)| * |Real.log w| :=
                  abs_mul _ _
              _ ≤ |(edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)| * K_x :=
                  mul_le_mul_of_nonneg_left (habs_log_M _ _) (abs_nonneg _)
              _ = K_x * (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) -
                    (edgeMult h₂ s(u, v) : ℤ)) : ℝ) := by rw [habs_cast, mul_comm]
          linarith
      have hlog := Real.log_le_log (hpin_pos h₁ σ ξ) hZ_le
      rw [Real.log_mul (Real.exp_pos _).ne' (hpin_pos h₂ σ ξ).ne', Real.log_exp] at hlog
      linarith
    have hsymm : edgeSymDiff g' g = edgeSymDiff g g' := by
      unfold edgeSymDiff
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [show (edgeMult g' e : ℤ) - (edgeMult g e : ℤ) =
          -((edgeMult g e : ℤ) - (edgeMult g' e : ℤ)) by ring, Int.natAbs_neg]
    exact abs_le.mpr ⟨by have := hone g' g; rw [hsymm] at this; linarith, hone g g'⟩
  have hspin_lip : ∀ (g' : RegPairing d n), IsPartialPairing g' →
      ∀ (σ σ' : Fin n → Fin q) (ξ ξ' : Fin n → Bool),
        |Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ ξ) -
            Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ' ξ')| ≤
          ((d : ℝ) + Real.log (q : ℝ)) * K_x *
            ((hammingDist σ σ' : ℝ) + (hammingDist ξ ξ' : ℝ)) := fun g' hg' σ σ' ξ ξ' => by
    have hone : ∀ (σ₁ σ₂ : Fin n → Fin q) (ξ₁ ξ₂ : Fin n → Bool),
        Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ₁ ξ₁) -
            Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ₂ ξ₂) ≤
          ((d : ℝ) + Real.log (q : ℝ)) * K_x *
            ((hammingDist σ₁ σ₂ : ℝ) + (hammingDist ξ₁ ξ₂ : ℝ)) := fun σ₁ σ₂ ξ₁ ξ₂ => by
      let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => σ₁ v ≠ σ₂ v ∨ ξ₁ v ≠ ξ₂ v
      have hS_card : #S ≤ hammingDist σ₁ σ₂ + hammingDist ξ₁ ξ₂ := by
        have hsub : S ⊆ (Finset.univ.filter fun v => σ₁ v ≠ σ₂ v) ∪
            (Finset.univ.filter fun v => ξ₁ v ≠ ξ₂ v) := fun v hv => by
          simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hv ⊢
          exact hv
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      let A : Finset (Fin n → Fin q) := Finset.univ.filter fun ς => ∀ v, ξ₁ v = true → ς v = σ₁ v
      let B : Finset (Fin n → Fin q) := Finset.univ.filter fun τ => ∀ v, ξ₂ v = true → τ v = σ₂ v
      let φ : (Fin n → Fin q) → (Fin n → Fin q) := fun ς v => if v ∈ S then σ₂ v else ς v
      have hφ_maps : ∀ ς ∈ A, φ ς ∈ B := fun ς hς => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hξ₂ => ?_⟩
        by_cases hv : v ∈ S
        · simp [φ, hv]
        · have hnot : σ₁ v = σ₂ v ∧ ξ₁ v = ξ₂ v := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hv
            exact hv
          simp only [φ, hv, ↓reduceIte]
          rw [(Finset.mem_filter.mp hς).2 v (hnot.2.trans hξ₂), hnot.1]
      have h2x_ge1 : (1 : ℝ) ≤ 2 / x := by rw [le_div_iff₀ hx0]; linarith
      have hw_ratio : ∀ ς : Fin n → Fin q,
          partialConfigWeight (pottsKernel d q) g' x ς ≤
            (2 / x) ^ (d * #S) * partialConfigWeight (pottsKernel d q) g' x (φ ς) := fun ς => by
        unfold partialConfigWeight
        have hπeq : (∏ v : Fin n, ((pottsKernel d q).π (x : ℂ) (ς v)).re) =
            ∏ v : Fin n, ((pottsKernel d q).π (x : ℂ) (φ ς v)).re :=
          Finset.prod_congr rfl fun v _ => by
            rw [pottsKernel_π_re d hq hx0.le, pottsKernel_π_re d hq hx0.le]
        rw [hπeq, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ => hk.π_nonneg _)
        rw [partialEdgeWeight_eq_prod_edgeMult, partialEdgeWeight_eq_prod_edgeMult]
        let E_in : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e => ∃ v ∈ S, v ∈ e
        have hsplit_prod : ∀ τ : Fin n → Fin q,
            (∏ e : Sym2 (Fin n), partialEdgeWt (pottsKernel d q) x τ e ^ edgeMult g' e) =
            (∏ e ∈ E_in, partialEdgeWt (pottsKernel d q) x τ e ^ edgeMult g' e) *
            (∏ e ∈ E_inᶜ, partialEdgeWt (pottsKernel d q) x τ e ^ edgeMult g' e) := fun τ =>
          (Finset.prod_mul_prod_compl E_in _).symm
        rw [hsplit_prod ς, hsplit_prod (φ ς), ← mul_assoc]
        have hout : ∏ e ∈ E_inᶜ, partialEdgeWt (pottsKernel d q) x ς e ^ edgeMult g' e =
            ∏ e ∈ E_inᶜ, partialEdgeWt (pottsKernel d q) x (φ ς) e ^ edgeMult g' e := by
          refine Finset.prod_congr rfl fun e he => ?_
          have hnot : ∀ v ∈ S, v ∉ e := by
            have := Finset.mem_compl.mp he
            simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
              not_and] at this
            exact this
          congr 1
          induction e using Sym2.ind with | _ u v =>
            have hu : u ∉ S := fun h => hnot u h (Sym2.mem_mk_left u v)
            have hv : v ∉ S := fun h => hnot v h (Sym2.mem_mk_right u v)
            simp [partialEdgeWt, φ, hu, hv]
        rw [hout]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ => pow_nonneg (by
          induction e using Sym2.ind with | _ u v => exact hk.M_nonneg _ _) _)
        have hin : ∏ e ∈ E_in, partialEdgeWt (pottsKernel d q) x ς e ^ edgeMult g' e ≤
            (∏ e ∈ E_in, (2 / x) ^ edgeMult g' e) *
              ∏ e ∈ E_in, partialEdgeWt (pottsKernel d q) x (φ ς) e ^ edgeMult g' e := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun e _ => pow_nonneg (by
            induction e using Sym2.ind with | _ u v => exact hk.M_nonneg _ _) _) fun e _ => ?_
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by
            induction e using Sym2.ind with | _ u v => exact hk.M_nonneg _ _) ?_ _
          induction e using Sym2.ind with | _ u v =>
            change ((pottsKernel d q).M (x : ℂ) (ς u) (ς v)).re ≤
              (2 / x) * ((pottsKernel d q).M (x : ℂ) (φ ς u) (φ ς v)).re
            have h1 := (hM_bounds (ς u) (ς v)).2
            have h2 := (hM_bounds (φ ς u) (φ ς v)).1
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / x)
            rw [div_mul_cancel₀ _ hx0.ne'] at h3
            linarith
        have hpow_le : (∏ e ∈ E_in, (2 / x) ^ edgeMult g' e) ≤ (2 / x) ^ (d * #S) := by
          rw [Finset.prod_pow_eq_pow_sum]
          exact pow_le_pow_right₀ h2x_ge1 (sum_edgeMult_touching_le_potts hg' S)
        exact hin.trans (mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun e _ =>
          pow_nonneg (by induction e using Sym2.ind with | _ u v => exact hk.M_nonneg _ _) _))
      have hZ_le : pinnedPartitionFn (pottsKernel d q) g' x σ₁ ξ₁ ≤
          (2 / x) ^ (d * #S) * (q : ℝ) ^ #S * pinnedPartitionFn (pottsKernel d q) g' x σ₂ ξ₂ := by
        change ∑ ς ∈ A, partialConfigWeight (pottsKernel d q) g' x ς ≤
          (2 / x) ^ (d * #S) * (q : ℝ) ^ #S *
            ∑ τ ∈ B, partialConfigWeight (pottsKernel d q) g' x τ
        calc ∑ ς ∈ A, partialConfigWeight (pottsKernel d q) g' x ς
            ≤ ∑ ς ∈ A, (2 / x) ^ (d * #S) *
                partialConfigWeight (pottsKernel d q) g' x (φ ς) :=
              Finset.sum_le_sum fun ς _ => hw_ratio ς
          _ = (2 / x) ^ (d * #S) *
                ∑ ς ∈ A, partialConfigWeight (pottsKernel d q) g' x (φ ς) :=
              (Finset.mul_sum _ _ _).symm
          _ = (2 / x) ^ (d * #S) * ∑ τ ∈ B,
                (#(A.filter fun ς => φ ς = τ) : ℝ) *
                  partialConfigWeight (pottsKernel d q) g' x τ := by
              congr 1
              rw [← Finset.sum_fiberwise_of_maps_to hφ_maps]
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Finset.sum_congr rfl fun ς hς => by rw [(Finset.mem_filter.mp hς).2],
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 / x) ^ (d * #S) * ∑ τ ∈ B,
                (q : ℝ) ^ #S * partialConfigWeight (pottsKernel d q) g' x τ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ =>
                mul_le_mul_of_nonneg_right ?_ (hcw_pos g' τ).le) (by positivity)
              have hsub : A.filter (fun ς => φ ς = τ) ⊆
                  Finset.univ.filter (fun ς : Fin n → Fin q => ∀ v, v ∉ S → ς v = τ v) := by
                intro ς hς
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
                have hfv := congrFun (Finset.mem_filter.mp hς).2 v
                simpa [φ, hv] using hfv
              have hcard : #(A.filter fun ς => φ ς = τ) ≤ q ^ #S := by
                simpa using (Finset.card_le_card hsub).trans (card_agree_outside_le_potts S τ)
              exact_mod_cast hcard
          _ = (2 / x) ^ (d * #S) * (q : ℝ) ^ #S *
                ∑ τ ∈ B, partialConfigWeight (pottsKernel d q) g' x τ := by
              rw [← Finset.mul_sum, mul_assoc]
      have hlog := Real.log_le_log (hpin_pos g' σ₁ ξ₁) hZ_le
      rw [Real.log_mul (by positivity) (hpin_pos g' σ₂ ξ₂).ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
      have hlog2x : Real.log (2 / x) ≤ K_x := by
        rw [show (2 : ℝ) / x = 2 * (1 / x) by ring, Real.log_mul two_ne_zero (by positivity)]
        dsimp only [K_x]; linarith
      have hSR : (#S : ℝ) ≤ (hammingDist σ₁ σ₂ : ℝ) + (hammingDist ξ₁ ξ₂ : ℝ) := by
        exact_mod_cast hS_card
      calc Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ₁ ξ₁) -
              Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ₂ ξ₂)
          ≤ ((d * #S : ℕ) : ℝ) * Real.log (2 / x) + (#S : ℝ) * Real.log (q : ℝ) := by linarith
        _ ≤ ((d : ℝ) * (#S : ℝ)) * K_x + (#S : ℝ) * (Real.log (q : ℝ) * K_x) := by
            push_cast
            refine add_le_add (mul_le_mul_of_nonneg_left hlog2x (by positivity))
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlogq_nn hKx_ge1)
                (Nat.cast_nonneg _))
        _ = ((d : ℝ) + Real.log (q : ℝ)) * K_x * (#S : ℝ) := by ring
        _ ≤ ((d : ℝ) + Real.log (q : ℝ)) * K_x *
              ((hammingDist σ₁ σ₂ : ℝ) + (hammingDist ξ₁ ξ₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left hSR (by positivity)
    have hhs : hammingDist σ' σ = hammingDist σ σ' := by
      unfold hammingDist; congr 1; ext v; simp [ne_comm]
    have hhx : hammingDist ξ' ξ = hammingDist ξ ξ' := by
      unfold hammingDist; congr 1; ext v; simp [ne_comm]
    exact abs_le.mpr ⟨by have := hone σ' σ ξ' ξ; rw [hhs, hhx] at this; linarith, hone σ σ' ξ ξ'⟩
  intro z₁ hz₁ z₂ hz₂
  rcases z₁ with ⟨g, σ, ξ⟩
  rcases z₂ with ⟨g', σ', ξ'⟩
  have h1 := hgraph_lip g g' σ ξ
  have h2 := hspin_lip g' hz₂ σ σ' ξ ξ'
  have h3 : |Real.log (partialPartitionFn (pottsKernel d q) g x) -
      Real.log (partialPartitionFn (pottsKernel d q) g' x)| ≤ K_x * (edgeSymDiff g g' : ℝ) :=
    potts_log_partialPartitionFn_edgeLip hq hx0 hx1 n g g'
  have h4 : |(∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
        Real.log (((pottsKernel d q).π (x : ℂ) (σ v)).re)) -
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ' v = true),
        Real.log (((pottsKernel d q).π (x : ℂ) (σ' v)).re))| ≤
      Real.log (q : ℝ) * (hammingDist ξ ξ' : ℝ) := by
    simp_rw [pottsKernel_π_re d hq hx0.le, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v : Fin n, |(if ξ v = true then Real.log (1 / (q : ℝ)) else 0) -
            (if ξ' v = true then Real.log (1 / (q : ℝ)) else 0)|
        ≤ ∑ v : Fin n, if ξ v ≠ ξ' v then Real.log (q : ℝ) else 0 := Finset.sum_le_sum fun v _ => by
          by_cases hξ : ξ v = ξ' v
          · simp [hξ]
          · simp only [hξ, ne_eq, not_false_eq_true, ↓reduceIte]
            cases h1 : ξ v <;> cases h2 : ξ' v
            · exact absurd (h1.trans h2.symm) hξ
            · simp only [Bool.false_eq_true, ↓reduceIte, one_div, Real.log_inv, sub_neg_eq_add,
                zero_add, abs_of_nonneg hlogq_nn, le_rfl]
            · simp only [↓reduceIte, one_div, Real.log_inv, Bool.false_eq_true, sub_zero, abs_neg,
                abs_of_nonneg hlogq_nn, le_rfl]
            · exact absurd (h1.trans h2.symm) hξ
      _ = Real.log (q : ℝ) * (hammingDist ξ ξ' : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have hpin_tot : |Real.log (pinnedPartitionFn (pottsKernel d q) g x σ ξ) -
      Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ' ξ')| ≤
      K_x * (edgeSymDiff g g' : ℝ) +
        ((d : ℝ) + Real.log (q : ℝ)) * K_x *
          ((hammingDist σ σ' : ℝ) + (hammingDist ξ ξ' : ℝ)) := by
    have htri := abs_sub_le (Real.log (pinnedPartitionFn (pottsKernel d q) g x σ ξ))
      (Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ ξ))
      (Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ' ξ'))
    linarith
  have hll_tri : |pinnedLogLik (pottsKernel d q) x (g, σ, ξ) -
      pinnedLogLik (pottsKernel d q) x (g', σ', ξ')| ≤
      |Real.log (pinnedPartitionFn (pottsKernel d q) g x σ ξ) -
        Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ' ξ')| +
      |(∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
          Real.log (((pottsKernel d q).π (x : ℂ) (σ v)).re)) -
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ' v = true),
          Real.log (((pottsKernel d q).π (x : ℂ) (σ' v)).re))| +
      |Real.log (partialPartitionFn (pottsKernel d q) g x) -
        Real.log (partialPartitionFn (pottsKernel d q) g' x)| := by
    unfold pinnedLogLik pinnedFreeEnergy
    set A₁ := Real.log (pinnedPartitionFn (pottsKernel d q) g x σ ξ)
    set A₂ := Real.log (pinnedPartitionFn (pottsKernel d q) g' x σ' ξ')
    set B₁ := ∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
      Real.log (((pottsKernel d q).π (x : ℂ) (σ v)).re)
    set B₂ := ∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ' v = true),
      Real.log (((pottsKernel d q).π (x : ℂ) (σ' v)).re)
    set C₁ := Real.log (partialPartitionFn (pottsKernel d q) g x)
    set C₂ := Real.log (partialPartitionFn (pottsKernel d q) g' x)
    rw [show (A₁ - B₁ - C₁) - (A₂ - B₂ - C₂) = ((A₁ - A₂) - (B₁ - B₂)) - (C₁ - C₂) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have h4' : Real.log (q : ℝ) * (hammingDist ξ ξ' : ℝ) ≤
      Real.log (q : ℝ) * K_x * (hammingDist ξ ξ' : ℝ) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hlogq_nn hKx_ge1) (Nat.cast_nonneg _)
  have hed_cast : (editDist (g, σ, ξ) (g', σ', ξ') : ℝ) =
      (edgeSymDiff g g' : ℝ) + (hammingDist σ σ' : ℝ) + (hammingDist ξ ξ' : ℝ) := by
    unfold editDist; push_cast; ring
  change |pinnedLogLik (pottsKernel d q) x (g, σ, ξ) -
      pinnedLogLik (pottsKernel d q) x (g', σ', ξ')| ≤
    ((d : ℝ) + 2 * Real.log (q : ℝ) + 2) * K_x * (editDist (g, σ, ξ) (g', σ', ξ') : ℝ)
  rw [hed_cast]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have he_nn : (0 : ℝ) ≤ (edgeSymDiff g g' : ℝ) := Nat.cast_nonneg _
  have hs_nn : (0 : ℝ) ≤ (hammingDist σ σ' : ℝ) := Nat.cast_nonneg _
  have hx_nn : (0 : ℝ) ≤ (hammingDist ξ ξ' : ℝ) := Nat.cast_nonneg _
  have hsum_le : K_x * (edgeSymDiff g g' : ℝ) +
      ((d : ℝ) + Real.log (q : ℝ)) * K_x * ((hammingDist σ σ' : ℝ) + (hammingDist ξ ξ' : ℝ)) +
      Real.log (q : ℝ) * K_x * (hammingDist ξ ξ' : ℝ) +
      K_x * (edgeSymDiff g g' : ℝ) ≤
      ((d : ℝ) + 2 * Real.log (q : ℝ) + 2) * K_x *
        ((edgeSymDiff g g' : ℝ) + (hammingDist σ σ' : ℝ) + (hammingDist ξ ξ' : ℝ)) := by
    have hdK : 0 ≤ ((d : ℝ) + 2 * Real.log (q : ℝ)) * K_x := by positivity
    have h2K : 0 ≤ (Real.log (q : ℝ) + 2) * K_x := by positivity
    have h2K' : 0 ≤ 2 * K_x := by positivity
    nlinarith only [hdK, h2K, h2K', he_nn, hs_nn, hx_nn]
  linarith only [hll_tri, hpin_tot, h3, h4, h4', hsum_le]

/-- `x`-explicit exponential upper tail for `pinnedLogLik (pottsKernel d q) x` (`q ≥ 3`) with
decay rate `c_tail * (1 + log (1 / x)) ^ (-2 : ℤ)` (Appendix E.4 Step 3). -/
private lemma potts_pinnedLogLik_exp_tail_uniform {d q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q)
    {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 < b) :
    ∃ c_tail : ℝ, 0 < c_tail ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
        let P := plantedRevealProd d n (pottsKernel d q) x s
        P.real {z | b * (n : ℝ) < pinnedLogLik (pottsKernel d q) x (z.1.1, z.1.2, z.2) -
            ∫ w, pinnedLogLik (pottsKernel d q) x (w.1.1, w.1.2, w.2) ∂P} ≤
          Real.exp (-(c_tail * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) * (n : ℝ)) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  obtain ⟨C, c, K, hC, hc, hK, n₁, _, hE3⟩ := lemma_E3_potts_uniform hd hq
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨C', c', K', _, hC', hc', hK', _, hE1⟩ :=
    lemma_E1_profile_concentration (d := d) (Ω := Fin q) hC hc hK.le
  let A_dq : ℝ := (d : ℝ) + 2 * Real.log (q : ℝ) + 2
  have hAdq_pos : 0 < A_dq := by dsimp only [A_dq]; positivity
  let c_tail : ℝ := c' * b ^ 2 / (2 * A_dq ^ 2)
  have hctail_pos : 0 < c_tail := by positivity
  refine ⟨c_tail, hctail_pos, fun x hx => ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hk := safeBetheKernel_potts d (q := q) (by omega) hx0 hx1
  let K_x : ℝ := 1 + Real.log (1 / x)
  have hKx_ge1 : 1 ≤ K_x := by
    have : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx0).mpr hx1)
    dsimp only [K_x]; linarith
  have hKx_pos : 0 < K_x := lt_of_lt_of_le zero_lt_one hKx_ge1
  let L_x : ℝ := A_dq * K_x
  have hLx_pos : 0 < L_x := by positivity
  let α_x : ℝ := c_tail * K_x ^ (-2 : ℤ)
  have hαx_pos : 0 < α_x := mul_pos hctail_pos (zpow_pos hKx_pos (-2))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_log_add_one_div_nat.eventually
    (gt_mem_nhds (show (0 : ℝ) < (b ^ 2 / L_x ^ 2) / K' by positivity)))
  let N₂ : ℕ := Nat.ceil (Real.log (max C' 1) / α_x) + 1
  refine ⟨max n₁ (max N₁ (max N₂ 1)), by omega, fun n hn heven => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn1)
  have h2j : 2 * (d * n / 2) = d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hθ : (1 / 2 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2j,
      div_self hdn_pos.ne']
    norm_num
  obtain ⟨ha_pos, _, hprof_tail⟩ := hE3 x hx0.le hx1 n (d * n / 2) (by omega) (by omega) hθ
  have : IsProbabilityMeasure (plantedMeasure d n (pottsKernel d q) x) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0 hs1
  have hsupp : ∀ y, 0 < (plantedMeasure d n (pottsKernel d q) x).real {y} →
      IsPartialPairing y.1 := fun y hy =>
    (plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg ha_pos hy).1
  have hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
      intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 →
      (plantedMeasure d n (pottsKernel d q) x).real {y₁} =
        (plantedMeasure d n (pottsKernel d q) x).real {y₂} :=
    fun y₁ y₂ h1 h2 hp => plantedPartialMeasure_real_profile_uniform hk.M_nonneg h1 h2 hp
  have hLip_sub : IsEditLipschitz
      {z | 0 < (plantedMeasure d n (pottsKernel d q) x).real {(z.1, z.2.1)} ∧
        ∀ v, 0 < (bernoulliBoolMeasure s).real {z.2.2 v}}
      L_x (pinnedLogLik (pottsKernel d q) x) := fun z₁ hz₁ z₂ hz₂ =>
    potts_pinnedLogLik_isEditLipschitz (by omega) hx0 hx1 n z₁ (hsupp _ hz₁.1) z₂ (hsupp _ hz₂.1)
  have hqK : K' * Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * b ^ 2 / L_x ^ 2 := by
    have hlt := hN₁ n (by omega)
    have h1 := (div_lt_div_iff₀ hn_pos hK').mp hlt
    have h2 : K' * Real.log ((n : ℝ) + 1) < (b ^ 2 / L_x ^ 2) * (n : ℝ) := by linarith
    calc K' * Real.log ((n : ℝ) + 1) ≤ (b ^ 2 / L_x ^ 2) * (n : ℝ) := h2.le
      _ = (n : ℝ) * b ^ 2 / L_x ^ 2 := by ring
  have htail := (hE1 (plantedMeasure d n (pottsKernel d q) x) (fun _ => bernoulliBoolMeasure s)
    (profileCenter d n (d * n / 2) (pottsKernel d q) x) hsupp hunif hprof_tail hLx_pos
    hLip_sub).2 b hb hqK
  let P := plantedRevealProd d n (pottsKernel d q) x s
  have : IsProbabilityMeasure P := isProbabilityMeasure_plantedRevealProd hk ha_pos hs0 hs1
  have hsub : {z : (RegPairing d n × (Fin n → Fin q)) × (Fin n → Bool) |
        b * (n : ℝ) < pinnedLogLik (pottsKernel d q) x (z.1.1, z.1.2, z.2) -
          ∫ w, pinnedLogLik (pottsKernel d q) x (w.1.1, w.1.2, w.2) ∂P} ⊆
      {z | b * (n : ℝ) < |pinnedLogLik (pottsKernel d q) x (z.1.1, z.1.2, z.2) -
          ∫ w, pinnedLogLik (pottsKernel d q) x (w.1.1, w.1.2, w.2) ∂P|} := fun z hz => by
    have hz' : b * (n : ℝ) < pinnedLogLik (pottsKernel d q) x (z.1.1, z.1.2, z.2) -
        ∫ w, pinnedLogLik (pottsKernel d q) x (w.1.1, w.1.2, w.2) ∂P := hz
    exact lt_of_lt_of_le hz' (le_abs_self _)
  have hexp_eq : c' * ((n : ℝ) * b ^ 2 / L_x ^ 2) = 2 * α_x * (n : ℝ) := by
    dsimp only [α_x, c_tail, L_x]
    rw [zpow_neg, zpow_two, ← sq]
    field_simp [hAdq_pos.ne', hKx_pos.ne']
  have habsorb : C' * Real.exp (-c' * ((n : ℝ) * b ^ 2 / L_x ^ 2)) ≤
      Real.exp (-α_x * (n : ℝ)) := by
    have h1 : Real.log (max C' 1) ≤ α_x * (n : ℝ) := by
      have hceil : Real.log (max C' 1) / α_x ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
      rw [mul_comm]
      exact (div_le_iff₀ hαx_pos).mp hceil
    have hC'le : C' ≤ Real.exp (α_x * (n : ℝ)) :=
      (le_max_left C' 1).trans
        ((Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C' 1))).symm.trans_le
          (Real.exp_le_exp.mpr h1))
    calc C' * Real.exp (-c' * ((n : ℝ) * b ^ 2 / L_x ^ 2))
        = C' * Real.exp (-(2 * α_x * (n : ℝ))) := by rw [neg_mul, hexp_eq]
      _ ≤ Real.exp (α_x * (n : ℝ)) * Real.exp (-(2 * α_x * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hC'le (Real.exp_pos _).le
      _ = Real.exp (-α_x * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  exact (measureReal_mono hsub).trans (htail.trans habsorb)

/-- **Coloring-endpoint quantitative uniform exponential overlap (Lemma 5.6 uniform version,
Appendix E.4 Step 3)**: for `d ≥ 3` and `q ≥ 3` under `UniqueVariationalMaximizer` at `β = 0`,
establishes `PottsUniformOverlapExpHyp d q`. -/
theorem potts_uniform_exponential_overlap {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d 0) :
    PottsUniformOverlapExpHyp d q := by
  intro η hη
  let η' : ℝ := min η 1
  have hη'_pos : 0 < η' := lt_min hη zero_lt_one
  have ho := potts_coloring_maxRevealedBethe_little_o_s hq huniq
  have hev_s : ∀ᶠ s : ℝ in 𝓝[>] 0,
      |maxRevealedBethe (pottsKernel d q) d 0 s / s| < η' ^ 2 / 512 := by
    have h := (Metric.tendsto_nhds.mp ho) (η' ^ 2 / 512) (by positivity)
    filter_upwards [h] with s hs
    simpa only [Real.dist_eq, sub_zero] using hs
  have hioo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨s, ⟨hs0, hs1⟩, hs_small⟩ := (Filter.Eventually.and hioo hev_s).exists
  let b : ℝ := s * η' ^ 2 / 16
  have hb_pos : 0 < b := by positivity
  have hmax0_le : maxRevealedBethe (pottsKernel d q) d 0 s ≤ b / 32 := by
    have h1 : maxRevealedBethe (pottsKernel d q) d 0 s / s < η' ^ 2 / 512 :=
      lt_of_le_of_lt (le_abs_self _) hs_small
    have h2 := (div_lt_iff₀ hs0).mp h1
    dsimp only [b]; linarith
  obtain ⟨x_star, hx_star0, hx_star1, hmax_unif⟩ :=
    potts_maxRevealedBethe_unif_near_zero (d := d) (q := q) (by omega) hq hs0.le hs1.le
      (ε := b / 32) (by positivity)
  obtain ⟨c_tail, hc_tail_pos, htail_unif⟩ :=
    potts_pinnedLogLik_exp_tail_uniform (d := d) (q := q) (by omega) hq hs0.le hs1.le
      (b := b / 8) (by positivity)
  let c_γ : ℝ := min (b / 2) c_tail / 2
  have hc_γ_pos : 0 < c_γ := half_pos (lt_min (by positivity) hc_tail_pos)
  refine ⟨x_star, c_γ, hx_star0, hx_star1, hc_γ_pos, fun x hx => ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.trans hx_star1
  have hk := safeBetheKernel_potts d (q := q) (by omega) hx0 hx1
  let K_x : ℝ := 1 + Real.log (1 / x)
  have hKx_ge1 : 1 ≤ K_x := by
    have : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx0).mpr hx1)
    dsimp only [K_x]; linarith
  have hKx_pos : 0 < K_x := lt_of_lt_of_le zero_lt_one hKx_ge1
  have hKinv_pos : 0 < K_x ^ (-2 : ℤ) := zpow_pos hKx_pos (-2)
  have hKinv_le1 : K_x ^ (-2 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_two, ← sq, inv_le_one₀ (sq_pos_of_pos hKx_pos)]
    nlinarith [hKx_ge1]
  let c_x : ℝ := c_tail * K_x ^ (-2 : ℤ)
  have hc_x_pos : 0 < c_x := mul_pos hc_tail_pos hKinv_pos
  have hmax_x : maxRevealedBethe (pottsKernel d q) d x s ≤ b / 16 := by
    have := hmax_unif x hx; linarith
  obtain ⟨N₁, _, h420⟩ := eventually_planted_pinnedLogLik_div_le (d := d) (by omega) hk
    hs0.le hs1.le (ε := b / 16) (by positivity)
  obtain ⟨N₂, _, htail_x⟩ := htail_unif x ⟨hx0, hx1⟩
  obtain ⟨n₀, _, hmain⟩ := overlap_exp_bound_of_params (d := d) (by omega) hk hs0 hs1 hη hc_x_pos
    hmax_x ⟨N₁, h420⟩ ⟨N₂, htail_x⟩
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop n₀),
    Filter.mem_inf_of_right (Filter.mem_principal_self {n | AdmissibleN d n})] with n hn hadm
  have hrate : c_γ * K_x ^ (-2 : ℤ) ≤ min (b / 2) c_x / 2 := by
    dsimp only [c_γ]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    refine le_min ?_ ?_
    · calc min (b / 2) c_tail * K_x ^ (-2 : ℤ)
          ≤ (b / 2) * K_x ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hKinv_pos.le
        _ ≤ (b / 2) * 1 := mul_le_mul_of_nonneg_left hKinv_le1 (by positivity)
        _ = b / 2 := mul_one _
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hKinv_pos.le
  convert (hmain n hn hadm.2.2).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg n))) using 1
  congr 1; ext y
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
  congr 1
  by_cases h : ∃ a b : Fin q,
      η < |empiricalOverlap σ σ' a b -
        ((pottsKernel d q).π (x : ℂ) a).re * ((pottsKernel d q).π (x : ℂ) b).re|
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

end PottsUniformOverlap

end Papers.arxiv_2610_40510
