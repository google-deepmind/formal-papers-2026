module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Del Vecchio Del Vecchio, "On the
   relaxation problem in statistical mechanics", arXiv:2608.30871 (v2),
   https://arxiv.org/abs/2608.30871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30871.OccupationDynamics
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite-Resolution Information, Log-Loss Optimality, and Relaxation Consequences

Formalizes the information-theoretic results of *On the relaxation problem in statistical
mechanics* (`arXiv:2608.30871v2`, Main Text Eqs. (8)–(9), End Matter §3, and Supplementary
Material §§3–5): finite measurable partitions and binned probabilities, log-loss decomposition
into Shannon entropy plus KL divergence and Gibbs optimality, identification of optimal log-loss
with the mutual information $I(\Phi_{s_0}(Z_0); s_0)$, time-reversal invariance of discrete
entropy under $R$-symmetric partitions (with an explicit asymmetric-bin counterexample), and
convergence of $L^1$ error, expectations, marginals, and entropy under global relaxation.

## Main declarations
- `Papers.arxiv_2608_30871.MeasurablePartition`, `Papers.arxiv_2608_30871.binnedProb`,
  `Papers.arxiv_2608_30871.binOf`: finite measurable partitions and binned probabilities.
- `Papers.arxiv_2608_30871.discreteShannonEntropy`, `Papers.arxiv_2608_30871.discreteLogLoss`,
  `Papers.arxiv_2608_30871.discreteLogLoss_eq_entropy_add_klDiv`,
  `Papers.arxiv_2608_30871.discreteShannonEntropy_le_discreteLogLoss`,
  `Papers.arxiv_2608_30871.discreteLogLoss_eq_entropy_iff`,
  `Papers.arxiv_2608_30871.discreteLogLossEffectiveDomain`,
  `Papers.arxiv_2608_30871.discreteLogLossEReal`,
  `Papers.arxiv_2608_30871.discreteShannonEntropy_le_discreteLogLossEReal`,
  `Papers.arxiv_2608_30871.discreteLogLossEReal_eq_entropy_iff`: log-loss decomposition and Gibbs
  optimality (Main Text Eqs. (8)–(9)).
- `Papers.arxiv_2608_30871.mutualInfoRV_id_eq_shannonEntropyRV`,
  `Papers.arxiv_2608_30871.mutualInfoRV_binOf_flow_eq_shannonEntropyRV`,
  `Papers.arxiv_2608_30871.mutualInfoRV_binOf_flow_eq_ofReal_discreteShannonEntropy`:
  optimal log-loss as mutual information with the unknown shift $s_0$ (EM §3, SM Eq. (25)).
- `Papers.arxiv_2608_30871.IsTimeReversalSymmetricPartition`,
  `Papers.arxiv_2608_30871.binnedProb_backwardOccupationMeasure_eq`,
  `Papers.arxiv_2608_30871.discreteShannonEntropy_backwardOccupationMeasure_eq`,
  `Papers.arxiv_2608_30871.exists_asymmetric_partition_entropy_ne`: time-reversal invariance of
  binned entropy under $R$-symmetric partitions and asymmetric-bin counterexample (SM §5).
- `Papers.arxiv_2608_30871.tendsto_l1_of_pointwise`,
  `Papers.arxiv_2608_30871.abs_sum_mul_sub_sum_mul_le`,
  `Papers.arxiv_2608_30871.abs_sum_mul_sub_sum_mul_le_sup`,
  `Papers.arxiv_2608_30871.tendsto_expectation_of_pointwise`,
  `Papers.arxiv_2608_30871.tendsto_marginal_of_pointwise`,
  `Papers.arxiv_2608_30871.tendsto_entropy_of_pointwise`: global relaxation consequences (SM §4).
-/

public section

namespace Papers.arxiv_2608_30871

open MeasureTheory Set Filter InformationTheory
open scoped ENNReal NNReal Topology

section MeasurablePartitions

/-- A finite measurable partition of a state space $\Omega$ into measurement bins indexed by
$\iota$ (SM §§3–5). -/
@[ext]
structure MeasurablePartition (Ω ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  /-- The measurement bin $B_i \subseteq \Omega$ associated with outcome $i \in \iota$. -/
  bin : ι → Set Ω
  /-- Measurability of each bin $B_i$. -/
  measurableSet_bin : ∀ i : ι, MeasurableSet (bin i)
  /-- Distinct bins are pairwise disjoint: $B_i \cap B_j = \emptyset$ for $i \neq j$. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint bin)
  /-- The bins cover the entire state space: $\bigcup_{i \in \iota} B_i = \Omega$. -/
  iUnion_eq_univ : (⋃ i : ι, bin i) = Set.univ

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Binned probability $P_i = \mu.\mathrm{real}(B_i)$ assigned by a measure $\mu$ to bin $i$ of
a finite measurable partition $P$. -/
@[expose] noncomputable def binnedProb (μ : Measure Ω) (P : MeasurablePartition Ω ι) (i : ι) : ℝ :=
  μ.real (P.bin i)

/-- Definitional unfolding of `binnedProb`. -/
lemma binnedProb_def (μ : Measure Ω) (P : MeasurablePartition Ω ι) (i : ι) :
    binnedProb μ P i = μ.real (P.bin i) := rfl

/-- Every binned probability is non-negative. -/
theorem binnedProb_nonneg (μ : Measure Ω) (P : MeasurablePartition Ω ι) (i : ι) :
    0 ≤ binnedProb μ P i := ENNReal.toReal_nonneg

/-- Under a probability measure $\mu$, every binned probability satisfies $P_i \le 1$. -/
theorem binnedProb_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : MeasurablePartition Ω ι) (i : ι) : binnedProb μ P i ≤ 1 := by
  have h := measureReal_mono (μ := μ) (Set.subset_univ (P.bin i)); rwa [probReal_univ] at h

/-- Under a probability measure $\mu$, the binned probabilities sum to $1$: $\sum_i P_i = 1$. -/
theorem sum_binnedProb (μ : Measure Ω) [IsProbabilityMeasure μ] (P : MeasurablePartition Ω ι) :
    ∑ i : ι, binnedProb μ P i = 1 := by
  have huniv : μ (⋃ i : ι, P.bin i) = 1 := by rw [P.iUnion_eq_univ, measure_univ]
  rw [measure_iUnion P.pairwiseDisjoint P.measurableSet_bin, tsum_fintype] at huniv
  simp only [binnedProb_def, Measure.real]
  rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _, huniv, ENNReal.toReal_one]

/-- Discretization map sending each state $z \in \Omega$ to the unique bin index $i \in \iota$
such that $z \in B_i$. -/
noncomputable def binOf (P : MeasurablePartition Ω ι) (z : Ω) : ι :=
  Classical.choose (Set.mem_iUnion.mp (P.iUnion_eq_univ ▸ Set.mem_univ z))

/-- Every state $z \in \Omega$ belongs to the bin selected by `binOf P z`. -/
theorem binOf_mem (P : MeasurablePartition Ω ι) (z : Ω) : z ∈ P.bin (binOf P z) :=
  Classical.choose_spec (Set.mem_iUnion.mp (P.iUnion_eq_univ ▸ Set.mem_univ z))

/-- `binOf P z = i` if and only if $z \in B_i$. -/
@[simp] theorem binOf_eq_iff (P : MeasurablePartition Ω ι) (z : Ω) (i : ι) :
    binOf P z = i ↔ z ∈ P.bin i := by
  refine ⟨fun h ↦ h ▸ binOf_mem P z, fun hz ↦ ?_⟩
  by_contra hne; exact Set.disjoint_left.mp (P.pairwiseDisjoint hne) (binOf_mem P z) hz

/-- Preimage of a singleton `{i}` under `binOf P` is `P.bin i`. -/
@[simp] theorem preimage_binOf_singleton (P : MeasurablePartition Ω ι) (i : ι) :
    binOf P ⁻¹' ({i} : Set ι) = P.bin i := by ext z; simp

/-- The discretization map `binOf P : Ω → ι` is measurable for any measurable space structure on
$\iota$. -/
theorem measurable_binOf [MeasurableSpace ι] (P : MeasurablePartition Ω ι) :
    Measurable (binOf P) := by
  intro s _
  have hpre : binOf P ⁻¹' s = ⋃ i ∈ s, P.bin i := by
    ext z; simp only [mem_preimage, mem_iUnion, exists_prop, ← binOf_eq_iff]
    exact ⟨fun h ↦ ⟨binOf P z, h, rfl⟩, fun ⟨i, his, hi⟩ ↦ hi ▸ his⟩
  rw [hpre]; exact MeasurableSet.biUnion (Set.toFinite s).countable fun i _ ↦ P.measurableSet_bin i

/-- Pushing a measure $\mu$ forward along `binOf P` assigns mass $\mu(B_i)$ to `{i}`. -/
@[simp] theorem map_binOf_apply_singleton [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure Ω) (P : MeasurablePartition Ω ι) (i : ι) :
    (μ.map (binOf P)) ({i} : Set ι) = μ (P.bin i) := by
  rw [Measure.map_apply (measurable_binOf P) (measurableSet_singleton i), preimage_binOf_singleton]

end MeasurablePartitions

section LogLossAndGibbs

variable {ι : Type*} [Fintype ι]

/-- Discrete Shannon entropy $S[p] = \sum_{i \in \iota} -p_i \log p_i$ (with $0 \log 0 = 0$) of
a real-valued probability vector $p : \iota \to \mathbb{R}$ (Main Text Eq. (8) and SM Eq. (17)).
-/
@[expose] noncomputable def discreteShannonEntropy (p : ι → ℝ) : ℝ := ∑ i : ι, Real.negMulLog (p i)

/-- Definitional unfolding of `discreteShannonEntropy`. -/
lemma discreteShannonEntropy_def (p : ι → ℝ) :
    discreteShannonEntropy p = ∑ i : ι, Real.negMulLog (p i) := rfl

/-- Discrete Shannon entropy is non-negative for weights $p_i \in [0, 1]$. -/
theorem discreteShannonEntropy_nonneg {p : ι → ℝ}
    (hp0 : ∀ i : ι, 0 ≤ p i) (hp1 : ∀ i : ι, p i ≤ 1) : 0 ≤ discreteShannonEntropy p :=
  Finset.sum_nonneg fun i _ ↦ Real.negMulLog_nonneg (hp0 i) (hp1 i)

/-- Real-valued expected negative log-likelihood (log-loss / cross-entropy)
$L_p[q] = -\sum_{i \in \iota} p_i \log q_i$ of predictor probabilities $q$ under data
probabilities $p$ (Main Text Eq. (8)).

Because `Real.log 0 = 0` in Lean, this real-valued carrier assigns `0` to terms with
$p_i \neq 0$ and $q_i = 0$ and is only faithful on `discreteLogLossEffectiveDomain p q`; see
`discreteLogLossEReal` for the extended-real cross-entropy returning `⊤` outside that domain. -/
@[expose] noncomputable def discreteLogLoss (p q : ι → ℝ) : ℝ := -∑ i : ι, p i * Real.log (q i)

/-- Definitional unfolding of `discreteLogLoss`. -/
lemma discreteLogLoss_def (p q : ι → ℝ) :
    discreteLogLoss p q = -∑ i : ι, p i * Real.log (q i) := rfl

/-- When $q = p$, the log-loss coincides with the Shannon entropy: $L_p[p] = S[p]$
(Main Text Eq. (9)). -/
@[simp, grind =]
theorem discreteLogLoss_self (p : ι → ℝ) : discreteLogLoss p p = discreteShannonEntropy p := by
  rw [discreteLogLoss_def, discreteShannonEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.negMulLog]; ring

/-- **Log-loss decomposition** (Main Text Eq. (8)): whenever $\mathrm{supp}(p) \subseteq
\mathrm{supp}(q)$, $L_p[q] = S[p] + D_{\mathrm{KL}}(p \Vert q)$. -/
theorem discreteLogLoss_eq_entropy_add_klDiv {p q : ι → ℝ}
    (hsupp : ∀ i : ι, q i = 0 → p i = 0) :
    discreteLogLoss p q = discreteShannonEntropy p + discreteKLDiv p q := by
  rw [discreteLogLoss_def, discreteShannonEntropy_def, discreteKLDiv_eq_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : p i = 0
  · simp [hpi]
  · rw [Real.negMulLog, Real.log_div hpi fun hq0 ↦ hpi (hsupp i hq0)]; ring

/-- **Gibbs' inequality for log-loss** (Main Text Eqs. (8)–(9)): for probability distributions
$p, q$ with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, $S[p] \le L_p[q]$. -/
theorem discreteShannonEntropy_le_discreteLogLoss {p q : ι → ℝ}
    (hp0 : ∀ i : ι, 0 ≤ p i) (hq0 : ∀ i : ι, 0 ≤ q i)
    (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1)
    (hsupp : ∀ i : ι, q i = 0 → p i = 0) :
    discreteShannonEntropy p ≤ discreteLogLoss p q := by
  rw [discreteLogLoss_eq_entropy_add_klDiv hsupp]
  exact le_add_of_nonneg_right (discreteKLDiv_nonneg hp0 hq0 hp1 hq1 hsupp)

private lemma log_ratio_sub_diff_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : 0 ≤ u * Real.log (u / v) - (u - v) := by
  by_cases hu0 : u = 0
  · simp [hu0, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

/-- **Unique optimality of the true distribution under log-loss** (Main Text Eq. (9)): on the
probability simplex with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, $L_p[q] = S[p]$ if and
only if $q = p$. -/
theorem discreteLogLoss_eq_entropy_iff {p q : ι → ℝ}
    (hp0 : ∀ i : ι, 0 ≤ p i) (hq0 : ∀ i : ι, 0 ≤ q i)
    (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1)
    (hsupp : ∀ i : ι, q i = 0 → p i = 0) :
    discreteLogLoss p q = discreteShannonEntropy p ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ discreteLogLoss_self p⟩
  rw [discreteLogLoss_eq_entropy_add_klDiv hsupp] at heq
  have hsum_zero : ∑ i : ι, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hp1, hq1]
    linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ log_ratio_sub_diff_nonneg (hp0 i) (hq0 i) (hsupp i)).mp hsum_zero
  ext i; have hi := hterm_zero i (Finset.mem_univ i)
  by_cases hp_zero : p i = 0
  · simp [hp_zero] at hi; exact hp_zero.trans hi.symm
  · have hp_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hp_zero)
    have hq_pos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm (mt (hsupp i) hp_zero))
    set r : ℝ := q i / p i; have hr_pos : 0 < r := div_pos hq_pos hp_pos
    have hqi : q i = p i * r := by simp [r, mul_div_cancel₀ _ hp_pos.ne']
    have hlog_r : Real.log r = r - 1 := by
      have hinv : p i / q i = r⁻¹ := by simp [r, inv_div]
      rw [hinv, Real.log_inv] at hi
      have hmul : p i * (-Real.log r - (1 - r)) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hp_pos.ne']
    have hr_one : r = 1 := by
      by_contra hne
      have hexp := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      rw [← hlog_r, Real.exp_log hr_pos] at hexp; linarith
    rw [hqi, hr_one, mul_one]

/-- Effective domain of `discreteLogLoss`: $q_i > 0$ on every bin where $p_i \neq 0$. -/
@[expose] def discreteLogLossEffectiveDomain (p q : ι → ℝ) : Prop :=
  ∀ i : ι, p i ≠ 0 → 0 < q i

/-- Extended-real expected negative log-likelihood returning `(discreteLogLoss p q : EReal)` on
`discreteLogLossEffectiveDomain p q` and `⊤` outside it. -/
noncomputable def discreteLogLossEReal (p q : ι → ℝ) : EReal := by
  classical
  exact if discreteLogLossEffectiveDomain p q then (discreteLogLoss p q : EReal) else ⊤

theorem discreteLogLossEReal_eq_coe_of_mem {p q : ι → ℝ}
    (h : discreteLogLossEffectiveDomain p q) :
    discreteLogLossEReal p q = (discreteLogLoss p q : EReal) := by
  classical simp [discreteLogLossEReal, h]

theorem discreteLogLossEReal_eq_top_of_not_mem {p q : ι → ℝ}
    (h : ¬discreteLogLossEffectiveDomain p q) :
    discreteLogLossEReal p q = ⊤ := by
  classical simp [discreteLogLossEReal, h]

/-- For nonnegative weights $p$, `discreteLogLossEReal p p` equals `(discreteShannonEntropy p)`.
-/
theorem discreteLogLossEReal_self {p : ι → ℝ} (hp0 : ∀ i : ι, 0 ≤ p i) :
    discreteLogLossEReal p p = (discreteShannonEntropy p : EReal) := by
  have hdom : discreteLogLossEffectiveDomain p p := fun i hi ↦
    lt_of_le_of_ne (hp0 i) (Ne.symm hi)
  rw [discreteLogLossEReal_eq_coe_of_mem hdom, discreteLogLoss_self]

theorem discreteLogLossEReal_lt_of_mem_of_not_mem {p q₁ q₂ : ι → ℝ}
    (h₁ : discreteLogLossEffectiveDomain p q₁) (h₂ : ¬discreteLogLossEffectiveDomain p q₂) :
    discreteLogLossEReal p q₁ < discreteLogLossEReal p q₂ := by
  rw [discreteLogLossEReal_eq_coe_of_mem h₁, discreteLogLossEReal_eq_top_of_not_mem h₂]
  exact EReal.coe_lt_top _

/-- **Unconditional Gibbs' inequality for extended-real log-loss** (Main Text Eqs. (8)–(9)):
holds over the entire probability simplex with no support restriction on $q$. -/
theorem discreteShannonEntropy_le_discreteLogLossEReal {p q : ι → ℝ}
    (hp0 : ∀ i : ι, 0 ≤ p i) (hq0 : ∀ i : ι, 0 ≤ q i)
    (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1) :
    (discreteShannonEntropy p : EReal) ≤ discreteLogLossEReal p q := by
  by_cases hdom : discreteLogLossEffectiveDomain p q
  · rw [discreteLogLossEReal_eq_coe_of_mem hdom]
    have hsupp : ∀ i : ι, q i = 0 → p i = 0 := fun i hq ↦
      by_contra fun hp ↦ (hdom i hp).ne' hq
    exact EReal.coe_le_coe_iff.mpr (discreteShannonEntropy_le_discreteLogLoss hp0 hq0 hp1 hq1 hsupp)
  · rw [discreteLogLossEReal_eq_top_of_not_mem hdom]
    exact le_top

/-- **Unconditional unique optimality under extended-real log-loss** (Main Text Eq. (9)):
on the entire probability simplex, `discreteLogLossEReal p q = (discreteShannonEntropy p)` iff
$p = q$, with no support assumption on $q$. -/
theorem discreteLogLossEReal_eq_entropy_iff {p q : ι → ℝ}
    (hp0 : ∀ i : ι, 0 ≤ p i) (hq0 : ∀ i : ι, 0 ≤ q i)
    (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1) :
    discreteLogLossEReal p q = (discreteShannonEntropy p : EReal) ↔ p = q := by
  constructor
  · intro heq
    by_cases hdom : discreteLogLossEffectiveDomain p q
    · rw [discreteLogLossEReal_eq_coe_of_mem hdom, EReal.coe_eq_coe_iff] at heq
      have hsupp : ∀ i : ι, q i = 0 → p i = 0 := fun i hq ↦
        by_contra fun hp ↦ (hdom i hp).ne' hq
      exact (discreteLogLoss_eq_entropy_iff hp0 hq0 hp1 hq1 hsupp).mp heq
    · rw [discreteLogLossEReal_eq_top_of_not_mem hdom] at heq
      exact absurd heq (EReal.top_ne_coe _)
  · rintro rfl
    exact discreteLogLossEReal_self hp0

/-- Real-valued Shannon entropy of the `binOf P` pushforward coincides with
`discreteShannonEntropy (binnedProb μ P)`. -/
theorem shannonEntropyReal_map_binOf {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure Ω) (P : MeasurablePartition Ω ι) :
    shannonEntropyReal (μ.map (binOf P)) = discreteShannonEntropy (binnedProb μ P) := by
  rw [shannonEntropyReal_def, discreteShannonEntropy_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.real, map_binOf_apply_singleton, binnedProb_def, Measure.real]

/-- Extended Shannon entropy of `binOf P` under a probability measure $\mu$ equals
`ENNReal.ofReal (discreteShannonEntropy (binnedProb μ P))`. -/
theorem shannonEntropy_map_binOf {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : MeasurablePartition Ω ι) :
    shannonEntropy (μ.map (binOf P)) =
      ENNReal.ofReal (discreteShannonEntropy (binnedProb μ P)) := by
  have : IsProbabilityMeasure (μ.map (binOf P)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_binOf P).aemeasurable).mpr inferInstance
  rw [shannonEntropy_eq_ofReal_shannonEntropyReal, shannonEntropyReal_map_binOf]

end LogLossAndGibbs

section MutualInformationIdentity

private lemma lintegral_fintype_measure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ν : Measure ι) (g : ι → ℝ≥0∞) :
    ∫⁻ i : ι, g i ∂ν = ∑ i : ι, g i * ν {i} := by
  rw [← setLIntegral_univ, ← Finset.coe_univ,
    lintegral_countable g (Finset.univ : Finset ι).countable_toSet, tsum_fintype]
  exact (Finset.sum_subtype Finset.univ (fun _ ↦ by simp) (fun i : ι ↦ g i * ν {i})).symm

private lemma lintegral_prod_fintype_left {ι α : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α] (ν : Measure ι) (μ : Measure α)
    [SFinite μ] {g : ι × α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : ι × α, g p ∂(ν.prod μ) = ∑ i : ι, ν {i} * ∫⁻ a : α, g (i, a) ∂μ := by
  rw [lintegral_prod g hg.aemeasurable, lintegral_fintype_measure]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma preimage_pair_eq_iUnion {α ι : Type*} (f : α → ι) (s : Set (ι × α)) :
    (fun a ↦ (f a, a)) ⁻¹' s = ⋃ i : ι, (f ⁻¹' ({i} : Set ι) ∩ (fun a ↦ (f a, a)) ⁻¹' s) := by
  ext a; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ⟨f a, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

private lemma map_pair_ac_prod_map {α ι : Type*} [MeasurableSpace α] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ι} (hf : Measurable f) :
    (μ.map fun a ↦ (f a, a)) ≪ (μ.map f).prod μ := by
  have := Fintype.ofFinite ι
  have hpair : Measurable fun a : α ↦ (f a, a) := hf.prodMk measurable_id
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [Measure.prod_apply hs, lintegral_fintype_measure] at hzero
  rw [Measure.map_apply hpair hs, preimage_pair_eq_iUnion, measure_iUnion_null_iff]
  intro i
  rcases mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)) with h1 | h2
  · refine measure_mono_null (fun a ha ↦ ?_) h1
    rcases ha with ⟨hfa, hsa⟩; simp only [mem_preimage, mem_singleton_iff] at hfa
    have hsa' : (f a, a) ∈ s := hsa; rwa [hfa] at hsa'
  · rw [Measure.map_apply hf (measurableSet_singleton i)] at h2
    exact measure_mono_null Set.inter_subset_left h2

private lemma measurable_graphDensity {α ι : Type*} [MeasurableSpace α] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (ν : Measure ι) {f : α → ι}
    (hf : Measurable f) :
    Measurable fun p : ι × α ↦ by
      classical exact if p.1 = f p.2 ∧ ν ({p.1} : Set ι) ≠ 0 then (ν {p.1})⁻¹ else 0 := by
  classical
  have := Fintype.ofFinite ι
  have hdiag : MeasurableSet (Set.diagonal ι) := by
    have hdeq : Set.diagonal ι = ⋃ i : ι, ({i} : Set ι) ×ˢ ({i} : Set ι) := by
      ext p; simp only [mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨p.1, rfl, h.symm⟩, fun ⟨i, h1, h2⟩ ↦ h1.trans h2.symm⟩
    rw [hdeq]
    exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (measurableSet_singleton i)
  have hS : MeasurableSet {p : ι × α | p.1 = f p.2 ∧ ν ({p.1} : Set ι) ≠ 0} :=
    ((measurable_fst.prodMk (hf.comp measurable_snd)) hdiag).inter
      (measurable_fst (Set.toFinite {i : ι | ν ({i} : Set ι) ≠ 0}).measurableSet)
  have hfn : Measurable fun p : ι × α ↦ (ν ({p.1} : Set ι))⁻¹ := fun u _ ↦
    measurable_fst (Set.toFinite ((fun i : ι ↦ (ν ({i} : Set ι))⁻¹) ⁻¹' u)).measurableSet
  have heq : (fun p : ι × α ↦ if p.1 = f p.2 ∧ ν ({p.1} : Set ι) ≠ 0 then (ν {p.1})⁻¹ else 0) =
      {p : ι × α | p.1 = f p.2 ∧ ν ({p.1} : Set ι) ≠ 0}.indicator
        (fun p : ι × α ↦ (ν ({p.1} : Set ι))⁻¹) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.indicator_apply]
  rw [heq]; exact hfn.indicator hS

private lemma prod_map_withDensity_graph {α ι : Type*} [MeasurableSpace α] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ι} (hf : Measurable f) :
    ((μ.map f).prod μ).withDensity (fun p : ι × α ↦ by
      classical
      exact if p.1 = f p.2 ∧ (μ.map f) ({p.1} : Set ι) ≠ 0 then ((μ.map f) {p.1})⁻¹ else 0) =
      μ.map fun a ↦ (f a, a) := by
  classical
  have := Fintype.ofFinite ι
  have hpair : Measurable fun a : α ↦ (f a, a) := hf.prodMk measurable_id
  let ν : Measure ι := μ.map f
  let g : ι × α → ℝ≥0∞ := fun p ↦ if p.1 = f p.2 ∧ ν {p.1} ≠ 0 then (ν {p.1})⁻¹ else 0
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod_fintype_left ν μ ((measurable_graphDensity ν hf).indicator hs),
    Measure.map_apply hpair hs]
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ι ↦
      f ⁻¹' ({i} : Set ι) ∩ (fun a ↦ (f a, a)) ⁻¹' s) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ ha1 ha2 ↦ hij (ha1.1.symm.trans ha2.1)
  rw [preimage_pair_eq_iUnion,
    measure_iUnion hdisj fun i ↦ (hf (measurableSet_singleton i)).inter (hpair hs), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ν {i} = 0
  · have hfi0 : μ (f ⁻¹' ({i} : Set ι)) = 0 := by
      rwa [← Measure.map_apply hf (measurableSet_singleton i)]
    rw [hi, zero_mul, measure_mono_null Set.inter_subset_left hfi0]
  · have hind_slice : (fun a : α ↦ s.indicator g (i, a)) =
        (f ⁻¹' ({i} : Set ι) ∩ (fun a ↦ (f a, a)) ⁻¹' s).indicator (fun _ ↦ (ν {i})⁻¹) := by
      ext a; by_cases hfa : f a = i
      · by_cases hsa : (i, a) ∈ s <;> simp [g, hfa, hi, hsa]
      · have hne : i ≠ f a := Ne.symm hfa; simp [g, hfa, hne]
    rw [hind_slice, lintegral_indicator_const ((hf (measurableSet_singleton i)).inter (hpair hs)),
      ENNReal.mul_inv_cancel_left hi (measure_ne_top ν {i})]

private lemma single_atom_kl_integral {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ι} (hf : Measurable f) (g : ι × α → ℝ≥0∞) (i : ι)
    (hi : (μ.map f) ({i} : Set ι) ≠ 0)
    (hg_eq : ∀ a : α, g (i, a) = by classical exact if i = f a then ((μ.map f) {i})⁻¹ else 0) :
    (μ.map f) {i} * ∫⁻ a : α, ENNReal.ofReal (klFun (g (i, a)).toReal) ∂μ =
      ENNReal.ofReal (Real.negMulLog ((μ.map f).real {i})) := by
  classical
  let ν : Measure ι := μ.map f; let p : ℝ := ν.real {i}
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hp_pos : 0 < p := ENNReal.toReal_pos hi (measure_ne_top ν {i})
  have hp_le_one : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hν_eq : ν {i} = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top ν {i})).symm
  let F : α → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (klFun (g (i, a)).toReal)
  have hfi_meas : MeasurableSet (f ⁻¹' ({i} : Set ι)) := hf (measurableSet_singleton i)
  have h_on : ∫⁻ a in f ⁻¹' ({i} : Set ι), F a ∂μ = ENNReal.ofReal (klFun p⁻¹) * ν {i} := by
    rw [setLIntegral_congr_fun hfi_meas fun a ha ↦ ?_, setLIntegral_const,
      Measure.map_apply hf (measurableSet_singleton i)]
    simp only [mem_preimage, mem_singleton_iff] at ha; dsimp only [F]
    rw [hg_eq a, ite_eq_left_iff.mpr fun hne ↦ absurd ha.symm hne, ENNReal.toReal_inv]; rfl
  have h_off : ∫⁻ a in (f ⁻¹' ({i} : Set ι))ᶜ, F a ∂μ = ENNReal.ofReal (1 - p) := by
    rw [setLIntegral_congr_fun hfi_meas.compl fun a ha ↦ ?_, setLIntegral_const,
      prob_compl_eq_one_sub hfi_meas, ← Measure.map_apply hf (measurableSet_singleton i), one_mul,
      hν_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp_pos.le]
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff] at ha; dsimp only [F]
    rw [hg_eq a, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm ha]; simp [klFun_apply]
  rw [← lintegral_add_compl F hfi_meas, h_on, h_off, hν_eq,
    ← ENNReal.ofReal_mul (klFun_nonneg (inv_nonneg.mpr hp_pos.le)),
    ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg (inv_nonneg.mpr hp_pos.le)) hp_pos.le)
      (sub_nonneg.mpr hp_le_one), ← ENNReal.ofReal_mul hp_pos.le]
  congr 1; rw [klFun_apply, Real.log_inv, Real.negMulLog]; field_simp [hp_pos.ne']; ring

/-- **Deterministic mutual information identity** (End Matter §3 and SM Eq. (25)): for any
measurable map $f : \alpha \to \iota$ into a finite discrete space $\iota$ on a probability space
$(\alpha, \mu)$, the mutual information between $f$ and the underlying outcome $\mathrm{id}$ equals
the Shannon entropy of $f$: $I_\mu(f; \mathrm{id}) = H_\mu(f)$. -/
theorem mutualInfoRV_id_eq_shannonEntropyRV {α ι : Type*} [MeasurableSpace α]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ι} (hf : Measurable f) :
    mutualInfoRV f id μ = shannonEntropyRV f μ := by
  classical
  have := Fintype.ofFinite ι
  have hpair : Measurable fun a : α ↦ (f a, a) := hf.prodMk measurable_id
  let ρ : Measure (ι × α) := μ.map fun a ↦ (f a, a); let ν : Measure ι := μ.map f
  have hfst : ρ.fst = ν := by
    dsimp [ρ, ν]; rw [Measure.fst, Measure.map_map measurable_fst hpair]; rfl
  have hsnd : ρ.snd = μ := by
    dsimp [ρ]; rw [Measure.snd, Measure.map_map measurable_snd hpair]; exact Measure.map_id
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let g : ι × α → ℝ≥0∞ := fun p ↦ if p.1 = f p.2 ∧ ν {p.1} ≠ 0 then (ν {p.1})⁻¹ else 0
  have hg_meas : Measurable g := measurable_graphDensity ν hf
  have hrn : ρ.rnDeriv (ν.prod μ) =ᵐ[ν.prod μ] g := by
    dsimp [ρ, ν]; rw [← prod_map_withDensity_graph μ hf]
    exact Measure.rnDeriv_withDensity ((μ.map f).prod μ) hg_meas
  have hmeas_int : Measurable fun p : ι × α ↦ ENNReal.ofReal (klFun (g p).toReal) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp hg_meas.ennreal_toReal)
  rw [mutualInfoRV_def, mutualInfo_def]
  change klDiv ρ (ρ.fst.prod ρ.snd) = shannonEntropyRV f μ
  rw [hfst, hsnd, klDiv_eq_lintegral_klFun_of_ac (map_pair_ac_prod_map μ hf),
    lintegral_congr_ae (hrn.mono fun p hp ↦ by rw [hp]),
    lintegral_prod_fintype_left ν μ hmeas_int,
    shannonEntropyRV_def, shannonEntropy_def, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : ν {i} = 0
    · simp [ν, hi, Measure.real]
    · exact single_atom_kl_integral μ hf g i hi fun a ↦ by simp [g, ν, hi]

/-- **Learning interpretation of entropy** (End Matter §3): for $T > 0$ and a hidden preparation
time shift $s_0 \sim \mathrm{Unif}((0, T])$, the mutual information between the recorded bin
$B(s_0) = \mathrm{binOf}\,P\,(\Phi_{s_0}(Z_0))$ and $s_0$ equals the Shannon entropy of $B(s_0)$. -/
theorem mutualInfoRV_binOf_flow_eq_shannonEntropyRV {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ} (hT : 0 < T)
    (hΦ : Measurable fun s₀ : ℝ ↦ Φ s₀ Z₀) (P : MeasurablePartition Ω ι) :
    mutualInfoRV (fun s₀ : ℝ ↦ binOf P (Φ s₀ Z₀)) id (uniformWindowMeasure T) =
      shannonEntropyRV (fun s₀ : ℝ ↦ binOf P (Φ s₀ Z₀)) (uniformWindowMeasure T) := by
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  exact mutualInfoRV_id_eq_shannonEntropyRV (uniformWindowMeasure T) ((measurable_binOf P).comp hΦ)

/-- **Optimal generalization error as mutual information** (End Matter §3 and SM Eq. (25)):
$I(\mathrm{binOf}\,P\,(\Phi_{s_0}(Z_0)); s_0) = S[P_T]$ where $P_T$ is the binned forward
occupation distribution over $(0, T]$. -/
theorem mutualInfoRV_binOf_flow_eq_ofReal_discreteShannonEntropy {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ} (hT : 0 < T)
    (hΦ : Measurable fun s₀ : ℝ ↦ Φ s₀ Z₀) (P : MeasurablePartition Ω ι) :
    mutualInfoRV (fun s₀ : ℝ ↦ binOf P (Φ s₀ Z₀)) id (uniformWindowMeasure T) =
      ENNReal.ofReal (discreteShannonEntropy (binnedProb (forwardOccupationMeasure Φ Z₀ T) P)) := by
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  have : IsProbabilityMeasure (forwardOccupationMeasure Φ Z₀ T) :=
    isProbabilityMeasure_forwardOccupationMeasure hT hΦ
  rw [mutualInfoRV_binOf_flow_eq_shannonEntropyRV hT hΦ P, shannonEntropyRV_def,
    show ((uniformWindowMeasure T).map fun s₀ : ℝ ↦ binOf P (Φ s₀ Z₀)) =
      (forwardOccupationMeasure Φ Z₀ T).map (binOf P) by
      rw [forwardOccupationMeasure_def, Measure.map_map (measurable_binOf P) hΦ]; rfl,
    shannonEntropy_map_binOf]

end MutualInformationIdentity

section TimeReversalEntropy

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- A finite measurable partition $P$ is **time-reversal symmetric** under $R : \Omega \to \Omega$
when $R$ permutes the measurement bins: there exists a permutation $\pi$ of $\iota$ such that
$R^{-1}(B_i) = B_{\pi(i)}$ for every $i \in \iota$ (SM Eq. (37)). -/
@[expose] def IsTimeReversalSymmetricPartition (R : Ω → Ω) (P : MeasurablePartition Ω ι) : Prop :=
  ∃ π : Equiv.Perm ι, ∀ i : ι, R ⁻¹' (P.bin i) = P.bin (π i)

/-- Unfolding characterization of `IsTimeReversalSymmetricPartition`. -/
lemma isTimeReversalSymmetricPartition_iff (R : Ω → Ω) (P : MeasurablePartition Ω ι) :
    IsTimeReversalSymmetricPartition R P ↔
      ∃ π : Equiv.Perm ι, ∀ i : ι, R ⁻¹' (P.bin i) = P.bin (π i) := Iff.rfl

/-- Under time-reversal symmetry $R \circ \Phi_t \circ R = \Phi_{-t}$ and an $R$-equivariant bin
permutation $R^{-1}(B_i) = B_{\pi(i)}$, backward occupation probabilities from $Z_0$ equal
permuted forward occupation probabilities from $R Z_0$ (SM Eq. (38)). -/
theorem binnedProb_backwardOccupationMeasure_eq {Φ : ℝ → Ω → Ω} {R : Ω → Ω}
    (hR : IsTimeReversal Φ R) (hR_meas : Measurable R)
    (Z₀ : Ω) (T : ℝ) (hΦ_fwd : Measurable fun t : ℝ ↦ Φ t (R Z₀))
    (P : MeasurablePartition Ω ι) (π : Equiv.Perm ι)
    (hsym : ∀ i : ι, R ⁻¹' (P.bin i) = P.bin (π i)) (i : ι) :
    binnedProb (backwardOccupationMeasure Φ Z₀ T) P i =
      binnedProb (forwardOccupationMeasure Φ (R Z₀) T) P (π i) := by
  rw [binnedProb_def, binnedProb_def, Measure.real, Measure.real,
    backwardOccupationMeasure_apply_eq hR hR_meas Z₀ T hΦ_fwd (P.measurableSet_bin i), hsym i]

/-- **Time-reversal invariance of finite-resolution Shannon entropy** (SM Eq. (39)): for any
time-reversal symmetric partition $P$, the binned entropy of backward occupation from $Z_0$ equals
the binned entropy of forward occupation from $R Z_0$. -/
theorem discreteShannonEntropy_backwardOccupationMeasure_eq {Φ : ℝ → Ω → Ω} {R : Ω → Ω}
    (hR : IsTimeReversal Φ R) (hR_meas : Measurable R)
    (Z₀ : Ω) (T : ℝ) (hΦ_fwd : Measurable fun t : ℝ ↦ Φ t (R Z₀))
    (P : MeasurablePartition Ω ι) (hsym : IsTimeReversalSymmetricPartition R P) :
    discreteShannonEntropy (binnedProb (backwardOccupationMeasure Φ Z₀ T) P) =
      discreteShannonEntropy (binnedProb (forwardOccupationMeasure Φ (R Z₀) T) P) := by
  obtain ⟨π, hπ⟩ := hsym
  rw [discreteShannonEntropy_def, discreteShannonEntropy_def]
  simp_rw [binnedProb_backwardOccupationMeasure_eq hR hR_meas Z₀ T hΦ_fwd P π hπ]
  exact Equiv.sum_comp π fun j : ι ↦
    Real.negMulLog (binnedProb (forwardOccupationMeasure Φ (R Z₀) T) P j)

private def asymBin (i : Fin 4) : Set ℝ :=
  if i = 0 then Set.Iio (-1) else if i = 1 then Set.Ico (-1) 0
  else if i = 2 then Set.Ico 0 2 else Set.Ici 2

private def asymPartition : MeasurablePartition ℝ (Fin 4) where
  bin := asymBin
  measurableSet_bin i := by
    fin_cases i <;> simp [asymBin, measurableSet_Iio, measurableSet_Ico, measurableSet_Ici]
  pairwiseDisjoint i j hij := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_; simp [asymBin] at hx1 hx2; linarith)
  iUnion_eq_univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h1 : x < -1
    · exact ⟨0, by simp [asymBin, h1]⟩
    · by_cases h2 : x < 0
      · exact ⟨1, by simp [asymBin, not_lt.mp h1, h2]⟩
      · by_cases h3 : x < 2
        · exact ⟨2, by simp [asymBin, not_lt.mp h2, h3]⟩
        · exact ⟨3, by simp [asymBin, not_lt.mp h3]⟩

private noncomputable def asymMeasure : Measure ℝ :=
  ENNReal.ofReal (2⁻¹ : ℝ) • volume.restrict (Set.Ico 0 2)

private lemma asymMeasure_real_eq {S : Set ℝ} (hS : MeasurableSet S) :
    asymMeasure.real S = 2⁻¹ * volume.real (S ∩ Set.Ico 0 2) := by
  rw [Measure.real, asymMeasure, smul_apply, Measure.restrict_apply hS, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), Measure.real]

private lemma asymMeasure_real_eq_zero {S : Set ℝ} (hS : MeasurableSet S)
    (hdisj : Disjoint S (Set.Ico 0 2)) : asymMeasure.real S = 0 := by
  rw [asymMeasure_real_eq hS, Set.disjoint_iff_inter_eq_empty.mp hdisj, Measure.real,
    measure_empty, ENNReal.toReal_zero, mul_zero]

private lemma map_neg_asymMeasure_real_eq {S : Set ℝ} (hS : MeasurableSet S) :
    (asymMeasure.map Neg.neg).real S =
      2⁻¹ * volume.real (((fun x : ℝ ↦ -x) ⁻¹' S) ∩ Set.Ico 0 2) := by
  rw [Measure.real, Measure.map_apply measurable_neg hS]
  exact asymMeasure_real_eq (measurable_neg hS)

/-- **Necessity of partition symmetry under time reversal** (SM §5, p. 6): under spatial/velocity
reflection $R(x) = -x$, an asymmetric partition $B_0 = (-\infty, -1)$, $B_1 = [-1, 0)$,
$B_2 = [0, 2)$, $B_3 = [2, \infty)$ assigns Shannon entropy $0$ to the uniform probability law $\mu$
on $[0, 2)$ but entropy $\log 2 > 0$ to the reflected law $R_*\mu$ on $(-2, 0]$. -/
theorem exists_asymmetric_partition_entropy_ne :
    ∃ (μ : Measure ℝ) (P : MeasurablePartition ℝ (Fin 4)),
      IsProbabilityMeasure μ ∧
      discreteShannonEntropy (binnedProb μ P) = 0 ∧
      discreteShannonEntropy (binnedProb (μ.map Neg.neg) P) = Real.log 2 ∧
      0 < Real.log 2 ∧
      discreteShannonEntropy (binnedProb (μ.map Neg.neg) P) ≠
        discreteShannonEntropy (binnedProb μ P) := by
  have hprob : IsProbabilityMeasure asymMeasure := ⟨by
    rw [asymMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]; norm_num⟩
  have hb0 : binnedProb asymMeasure asymPartition 0 = 0 :=
    asymMeasure_real_eq_zero (S := Set.Iio (-1)) measurableSet_Iio
      (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp at h1 h2; linarith)
  have hb1 : binnedProb asymMeasure asymPartition 1 = 0 :=
    asymMeasure_real_eq_zero (S := Set.Ico (-1) 0) measurableSet_Ico
      (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp at h1 h2; linarith)
  have hb2 : binnedProb asymMeasure asymPartition 2 = 1 := by
    dsimp [binnedProb, asymPartition, asymBin]
    rw [asymMeasure_real_eq measurableSet_Ico, Set.inter_self, Measure.real,
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hb3 : binnedProb asymMeasure asymPartition 3 = 0 :=
    asymMeasure_real_eq_zero (S := Set.Ici 2) measurableSet_Ici
      (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp at h1 h2; linarith)
  have hrb0 : binnedProb (asymMeasure.map Neg.neg) asymPartition 0 = 2⁻¹ := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 := by
      ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
    have hinter : Set.Ioi (1 : ℝ) ∩ Set.Ico 0 2 = Set.Ioo 1 2 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ico, mem_Ioo]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
    dsimp [binnedProb, asymPartition, asymBin]
    rw [map_neg_asymMeasure_real_eq measurableSet_Iio, hpre, hinter, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hrb1 : binnedProb (asymMeasure.map Neg.neg) asymPartition 1 = 2⁻¹ := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ico (-1 : ℝ) 0 = Set.Ioc 0 1 := by
      ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ico 0 2 = Set.Ioc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ico]
      exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩⟩
    dsimp [binnedProb, asymPartition, asymBin]
    rw [map_neg_asymMeasure_real_eq measurableSet_Ico, hpre, hinter, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hrb2 : binnedProb (asymMeasure.map Neg.neg) asymPartition 2 = 0 := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ico (0 : ℝ) 2 = Set.Ioc (-2) 0 := by
      ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hinter : Set.Ioc (-2 : ℝ) 0 ∩ Set.Ico 0 2 = ({0} : Set ℝ) := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_singleton_iff]
      exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ by linarith, fun hx ↦ by subst hx; norm_num⟩
    dsimp [binnedProb, asymPartition, asymBin]
    rw [map_neg_asymMeasure_real_eq measurableSet_Ico, hpre, hinter, Measure.real,
      Real.volume_singleton]; simp
  have hrb3 : binnedProb (asymMeasure.map Neg.neg) asymPartition 3 = 0 := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (2 : ℝ) = Set.Iic (-2) := by
      ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    dsimp [binnedProb, asymPartition, asymBin]
    rw [Measure.real, Measure.map_apply measurable_neg measurableSet_Ici, hpre]
    exact asymMeasure_real_eq_zero (S := Set.Iic (-2)) measurableSet_Iic
      (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp at h1 h2; linarith)
  have hent_mu : discreteShannonEntropy (binnedProb asymMeasure asymPartition) = 0 := by
    rw [discreteShannonEntropy_def, Fin.sum_univ_four, hb0, hb1, hb2, hb3]; simp
  have hent_rmu : discreteShannonEntropy (binnedProb (asymMeasure.map Neg.neg) asymPartition) =
      Real.log 2 := by
    rw [discreteShannonEntropy_def, Fin.sum_univ_four, hrb0, hrb1, hrb2, hrb3,
      Real.negMulLog_zero, add_zero, add_zero, Real.negMulLog, Real.log_inv]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨asymMeasure, asymPartition, hprob, hent_mu, hent_rmu, hlog2,
    hent_mu ▸ hent_rmu ▸ hlog2.ne'⟩

end TimeReversalEntropy

section GlobalRelaxationConsequences

variable {ι κ : Type*} [Fintype ι]

private lemma tendsto_sum_finset {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {l : α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun T : ℝ ↦ ∑ i ∈ s, f i T) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Total-variation ($L^1$) convergence from binwise relaxation** (SM Eq. (30)): if
$P_i(T) \to Q_i$ as $T \to \infty$ for every bin $i$ of a finite partition, then
$\sum_i |P_i(T) - Q_i| \to 0$. -/
theorem tendsto_l1_of_pointwise {P : ℝ → ι → ℝ} {Q : ι → ℝ}
    (hP : ∀ i : ι, Tendsto (fun T : ℝ ↦ P T i) atTop (𝓝 (Q i))) :
    Tendsto (fun T : ℝ ↦ ∑ i : ι, |P T i - Q i|) atTop (𝓝 0) := by
  have hterm : ∀ i : ι, Tendsto (fun T : ℝ ↦ |P T i - Q i|) atTop (𝓝 0) := fun i ↦ by
    simpa using ((hP i).sub (tendsto_const_nhds (x := Q i))).abs
  simpa using tendsto_sum_finset Finset.univ fun i _ ↦ hterm i

/-- **Quantitative expectation bound in terms of $L^1$ bin error** (SM Eq. (31)): for any
binned observable $f$ bounded by $|f_i| \le M$,
$|\sum_i P_i f_i - \sum_i Q_i f_i| \le M \sum_i |P_i - Q_i|$. -/
theorem abs_sum_mul_sub_sum_mul_le (p q f : ι → ℝ) {M : ℝ} (hM : ∀ i : ι, |f i| ≤ M) :
    |∑ i : ι, p i * f i - ∑ i : ι, q i * f i| ≤ M * ∑ i : ι, |p i - q i| := by
  have hdiff : ∑ i : ι, p i * f i - ∑ i : ι, q i * f i = ∑ i : ι, (p i - q i) * f i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff, Finset.mul_sum]
  calc |∑ i : ι, (p i - q i) * f i|
      ≤ ∑ i : ι, |(p i - q i) * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |p i - q i| * |f i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : ι, M * |p i - q i| := Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)

/-- **Supremum-norm expectation bound** (SM Eq. (31)): on a nonempty finite partition,
$|\sum_i P_i f_i - \sum_i Q_i f_i| \le (\max_i |f_i|) \sum_i |P_i - Q_i|$. -/
theorem abs_sum_mul_sub_sum_mul_le_sup [Nonempty ι] (p q f : ι → ℝ) :
    |∑ i : ι, p i * f i - ∑ i : ι, q i * f i| ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ |f i|) * ∑ i : ι, |p i - q i| :=
  abs_sum_mul_sub_sum_mul_le p q f fun i ↦
    Finset.le_sup' (fun j : ι ↦ |f j|) (Finset.mem_univ i)

/-- **Relaxation of finite-resolution expectations** (SM Eq. (31)): if $P_i(T) \to Q_i$ for every
bin $i$, then $\sum_i P_i(T) f_i \to \sum_i Q_i f_i$ for every binned observable $f$. -/
theorem tendsto_expectation_of_pointwise {P : ℝ → ι → ℝ} {Q : ι → ℝ}
    (hP : ∀ i : ι, Tendsto (fun T : ℝ ↦ P T i) atTop (𝓝 (Q i))) (f : ι → ℝ) :
    Tendsto (fun T : ℝ ↦ ∑ i : ι, P T i * f i) atTop (𝓝 (∑ i : ι, Q i * f i)) :=
  tendsto_sum_finset Finset.univ fun i _ ↦ (hP i).mul tendsto_const_nhds

/-- **Relaxation of coarse-grained marginals** (SM §4): for any coarse-graining map $\pi : \iota \to
\kappa$, if $P_i(T) \to Q_i$ for every fine bin $i$, then $\sum_{\pi(i) = k} P_i(T) \to
\sum_{\pi(i) = k} Q_i$ for every coarse bin $k \in \kappa$. -/
theorem tendsto_marginal_of_pointwise [DecidableEq κ] {P : ℝ → ι → ℝ} {Q : ι → ℝ}
    (hP : ∀ i : ι, Tendsto (fun T : ℝ ↦ P T i) atTop (𝓝 (Q i))) (π : ι → κ) (k : κ) :
    Tendsto (fun T : ℝ ↦ ∑ i with π i = k, P T i) atTop (𝓝 (∑ i with π i = k, Q i)) :=
  tendsto_sum_finset _ fun i _ ↦ hP i

/-- **Relaxation of finite-resolution Shannon entropy** (SM Eq. (32)): by continuity of
$x \mapsto -x \log x$, binwise convergence $P_i(T) \to Q_i$ implies $S[P(T)] \to S[Q]$. -/
theorem tendsto_entropy_of_pointwise {P : ℝ → ι → ℝ} {Q : ι → ℝ}
    (hP : ∀ i : ι, Tendsto (fun T : ℝ ↦ P T i) atTop (𝓝 (Q i))) :
    Tendsto (fun T : ℝ ↦ discreteShannonEntropy (P T)) atTop (𝓝 (discreteShannonEntropy Q)) := by
  simp only [discreteShannonEntropy_def]
  exact tendsto_sum_finset Finset.univ fun i _ ↦
    Real.continuous_negMulLog.continuousAt.tendsto.comp (hP i)

end GlobalRelaxationConsequences

end Papers.arxiv_2608_30871
