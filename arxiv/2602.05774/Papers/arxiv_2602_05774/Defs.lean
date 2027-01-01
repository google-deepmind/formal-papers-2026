module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiandong Zou, Jianshu Li, Jing Huang, Pan
   Zhou, "Variational Speculative Decoding: Rethinking Draft Training from Token Likelihood to
   Sequence Acceptance", arXiv:2602.05774 (v6), https://arxiv.org/abs/2602.05774v6. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Autoregressive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Definitions for Variational Speculative Decoding (`arXiv:2602.05774v6`)

Core mathematical definitions for *Variational Speculative Decoding: Rethinking Draft Training from
Token Likelihood to Sequence Acceptance* (`arXiv:2602.05774v6`, Sections 3–4 and Appendices A, B,
and D), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* `InformationTheory.AutoregressiveLaw ℓ V` for next-token target/draft distributions
  $p_\theta(z_i \mid \mathbf{x}, \mathbf{z}_{<i})$ and
  $q_\psi(z_i \mid \mathbf{x}, \mathbf{z}_{<i})$ and induced path distributions
  `AutoregressiveLaw.seqPMF` over `Fin ℓ → V`.
* `InformationTheory.klDiv` for Kullback–Leibler divergence $D_{\mathrm{KL}}(q \| p)$.

All declarations live in `namespace Papers.arxiv_2602_05774`.
-/

public section

namespace Papers.arxiv_2602_05774

open scoped BigOperators ENNReal NNReal
open PaperLib.InformationTheory InformationTheory MeasureTheory

/-- Full next-token support for an autoregressive law: given every prefix, every token has
nonzero conditional probability (`sec/app.tex:375`). -/
@[expose] def HasFullStepSupport {ℓ : ℕ} {V : Type*} (q : AutoregressiveLaw ℓ V) : Prop :=
  ∀ (i : Fin ℓ) (w : Fin i.1 → V) (v : V), q.step i w v ≠ 0

/-- Token-level speculative decoding acceptance probability at position `i` (`eq:acc`,
`sec/method.tex:16-20`, `eq:step_kappa_main`):
`α_i(x, z_{<i}) = min(1, p_θ(z_i | x, z_{<i}) / q_ψ(z_i | x, z_{<i}))`. -/
@[expose] noncomputable def tokenAcceptProb {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) (i : Fin ℓ) : ℝ :=
  min 1 ((p.step i (prefixTake i z) (z i)).toReal /
    (q.step i (prefixTake i z) (z i)).toReal)

/-- Unnormalized residual probability mass `max(0, p(v) - q(v))` for rejection resampling
(`sec/pre.tex:9`). -/
@[expose] noncomputable def residualMass {V : Type*} (p q : PMF V) (v : V) : ℝ :=
  max 0 ((p v).toReal - (q v).toReal)

/-- Single-step speculative decoding output probability of token `v` under target distribution `p`
and draft distribution `q` (`sec/pre.tex:6-10`): either `v` is drafted and accepted, or the draft
token is rejected and `v` is resampled from the normalized residual distribution. -/
@[expose] noncomputable def speculativeStepProb {V : Type*} [Fintype V] (p q : PMF V) (v : V) : ℝ :=
  (q v).toReal * min 1 ((p v).toReal / (q v).toReal) +
    (1 - ∑ u : V, (q u).toReal * min 1 ((p u).toReal / (q u).toReal)) *
      (residualMass p q v / ∑ u : V, residualMass p q u)

/-- Survival probability `S_k(x, z) = ∏_{i < k} α_i(x, z_{<i})` of the first `k` draft tokens
(`eq:survival_def`, `sec/method.tex:138-140`). -/
@[expose] noncomputable def survivalProb {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) (k : ℕ) : ℝ :=
  ∏ i : Fin ℓ with i.1 < k, tokenAcceptProb p q z i

/-- Path-level validity probability `κ(x, z) = ∏_{i=1}^ℓ α_i(x, z_{<i})`
(`eq:kappa_vi_polished`, `eq:step_kappa_main`, `eq:step_kappa_thm`). -/
@[expose] noncomputable def pathValidityProb {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) : ℝ :=
  ∏ i : Fin ℓ, tokenAcceptProb p q z i

theorem tokenAcceptProb_nonneg {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) (i : Fin ℓ) :
    0 ≤ tokenAcceptProb p q z i := by
  unfold tokenAcceptProb
  exact le_min zero_le_one (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem tokenAcceptProb_le_one {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) (i : Fin ℓ) :
    tokenAcceptProb p q z i ≤ 1 :=
  min_le_left _ _

theorem tokenAcceptProb_pos {ℓ : ℕ} {V : Type*}
    {p q : AutoregressiveLaw ℓ V} {z : Fin ℓ → V} {i : Fin ℓ}
    (hp : p.step i (prefixTake i z) (z i) ≠ 0)
    (hq : q.step i (prefixTake i z) (z i) ≠ 0) :
    0 < tokenAcceptProb p q z i := by
  unfold tokenAcceptProb
  refine lt_min zero_lt_one (div_pos ?_ ?_)
  · exact ENNReal.toReal_pos hp (PMF.apply_ne_top _ _)
  · exact ENNReal.toReal_pos hq (PMF.apply_ne_top _ _)

theorem tokenAcceptProb_self {ℓ : ℕ} {V : Type*}
    {p : AutoregressiveLaw ℓ V} {z : Fin ℓ → V} {i : Fin ℓ}
    (hp : p.step i (prefixTake i z) (z i) ≠ 0) :
    tokenAcceptProb p p z i = 1 := by
  unfold tokenAcceptProb
  have hpos : 0 < (p.step i (prefixTake i z) (z i)).toReal :=
    ENNReal.toReal_pos hp (PMF.apply_ne_top _ _)
  simp [div_self hpos.ne']

theorem survivalProb_zero {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) :
    survivalProb p q z 0 = 1 := by
  unfold survivalProb
  simp

theorem survivalProb_succ {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) {k : ℕ} (hk : k < ℓ) :
    survivalProb p q z (k + 1) =
      survivalProb p q z k * tokenAcceptProb p q z ⟨k, hk⟩ := by
  unfold survivalProb
  have hfilter :
      (Finset.univ.filter fun i : Fin ℓ ↦ i.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin ℓ ↦ i.1 < k) := by
    ext i
    simp [Fin.ext_iff, le_iff_eq_or_lt, eq_comm]
  have hnotmem : (⟨k, hk⟩ : Fin ℓ) ∉ Finset.univ.filter fun i : Fin ℓ ↦ i.1 < k := by
    simp
  rw [hfilter, Finset.prod_insert hnotmem, mul_comm]

theorem survivalProb_length {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) :
    survivalProb p q z ℓ = pathValidityProb p q z := by
  unfold survivalProb pathValidityProb
  congr 1
  ext i
  simp

theorem survivalProb_nonneg {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) (k : ℕ) :
    0 ≤ survivalProb p q z k :=
  Finset.prod_nonneg fun i _ ↦ tokenAcceptProb_nonneg p q z i

private theorem prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    exact le_trans (mul_le_of_le_one_left hs0 ha1) hs1

theorem survivalProb_le_one {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) (k : ℕ) :
    survivalProb p q z k ≤ 1 :=
  prod_le_one_real _ (fun i _ ↦ tokenAcceptProb_nonneg p q z i)
    (fun i _ ↦ tokenAcceptProb_le_one p q z i)

theorem survivalProb_antitone {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    survivalProb p q z k₂ ≤ survivalProb p q z k₁ := by
  unfold survivalProb
  have hsub : (Finset.univ.filter fun i : Fin ℓ ↦ i.1 < k₁) ⊆
      (Finset.univ.filter fun i : Fin ℓ ↦ i.1 < k₂) :=
    Finset.monotone_filter_right _ fun _ _ hi ↦ lt_of_lt_of_le hi h
  rw [← Finset.prod_sdiff hsub]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ tokenAcceptProb_nonneg p q z i)
    (prod_le_one_real _ (fun i _ ↦ tokenAcceptProb_nonneg p q z i)
      (fun i _ ↦ tokenAcceptProb_le_one p q z i))

theorem pathValidityProb_nonneg {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) :
    0 ≤ pathValidityProb p q z :=
  Finset.prod_nonneg fun i _ ↦ tokenAcceptProb_nonneg p q z i

theorem pathValidityProb_le_one {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) :
    pathValidityProb p q z ≤ 1 :=
  prod_le_one_real _ (fun i _ ↦ tokenAcceptProb_nonneg p q z i)
    (fun i _ ↦ tokenAcceptProb_le_one p q z i)

theorem pathValidityProb_pos_of_steps {ℓ : ℕ} {V : Type*}
    {p q : AutoregressiveLaw ℓ V} {z : Fin ℓ → V}
    (hp : ∀ i : Fin ℓ, p.step i (prefixTake i z) (z i) ≠ 0)
    (hq : ∀ i : Fin ℓ, q.step i (prefixTake i z) (z i) ≠ 0) :
    0 < pathValidityProb p q z :=
  Finset.prod_pos fun i _ ↦ tokenAcceptProb_pos (hp i) (hq i)

theorem pathValidityProb_pos_of_fullStepSupport {ℓ : ℕ} {V : Type*}
    {p q : AutoregressiveLaw ℓ V}
    (hp : HasFullStepSupport p) (hq : HasFullStepSupport q) (z : Fin ℓ → V) :
    0 < pathValidityProb p q z :=
  pathValidityProb_pos_of_steps (fun i ↦ hp i _ _) (fun i ↦ hq i _ _)

theorem seqPMF_ne_zero_of_fullStepSupport {ℓ : ℕ} {V : Type*} [Fintype V]
    {p : AutoregressiveLaw ℓ V} (hp : HasFullStepSupport p) (z : Fin ℓ → V) :
    p.seqPMF z ≠ 0 := by
  rw [AutoregressiveLaw.seqPMF_apply, Finset.prod_ne_zero_iff]
  intro i _
  exact hp i _ _

theorem seqPMF_ne_zero_of_pathValidityProb_pos {ℓ : ℕ} {V : Type*} [Fintype V]
    {p q : AutoregressiveLaw ℓ V} {z : Fin ℓ → V}
    (hκ : 0 < pathValidityProb p q z) :
    p.seqPMF z ≠ 0 ∧ q.seqPMF z ≠ 0 := by
  have hstep : ∀ i : Fin ℓ, 0 < tokenAcceptProb p q z i := by
    intro i
    by_contra hi
    have hzero : tokenAcceptProb p q z i = 0 :=
      le_antisymm (not_lt.mp hi) (tokenAcceptProb_nonneg p q z i)
    have hprod : pathValidityProb p q z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    exact lt_irrefl 0 (hprod ▸ hκ)
  have hpq : ∀ i : Fin ℓ,
      p.step i (prefixTake i z) (z i) ≠ 0 ∧ q.step i (prefixTake i z) (z i) ≠ 0 := by
    intro i
    have hdiv : 0 < (p.step i (prefixTake i z) (z i)).toReal /
        (q.step i (prefixTake i z) (z i)).toReal :=
      lt_of_lt_of_le (hstep i) (min_le_right _ _)
    have hp0 : (p.step i (prefixTake i z) (z i)).toReal ≠ 0 := by
      intro h0
      simp [h0] at hdiv
    have hq0 : (q.step i (prefixTake i z) (z i)).toReal ≠ 0 := by
      intro h0
      simp [h0] at hdiv
    exact ⟨fun h ↦ hp0 (by simp [h]), fun h ↦ hq0 (by simp [h])⟩
  rw [AutoregressiveLaw.seqPMF_apply, AutoregressiveLaw.seqPMF_apply,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  exact ⟨fun i _ ↦ (hpq i).1, fun i _ ↦ (hpq i).2⟩

theorem pathValidityProb_self {ℓ : ℕ} {V : Type*}
    {p : AutoregressiveLaw ℓ V} {z : Fin ℓ → V}
    (hp : ∀ i : Fin ℓ, p.step i (prefixTake i z) (z i) ≠ 0) :
    pathValidityProb p p z = 1 :=
  Finset.prod_eq_one fun i _ ↦ tokenAcceptProb_self (hp i)

private theorem sum_acceptedLength_mass {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) :
    (∑ k : Fin (ℓ + 1), ENNReal.ofReal (if k.1 < ℓ then
      survivalProb p q z k.1 - survivalProb p q z (k.1 + 1)
      else survivalProb p q z ℓ)) = 1 := by
  have hnonneg : ∀ k : Fin (ℓ + 1),
      0 ≤ (if k.1 < ℓ then survivalProb p q z k.1 - survivalProb p q z (k.1 + 1)
        else survivalProb p q z ℓ) := by
    intro k
    split_ifs
    · exact sub_nonneg.mpr (survivalProb_antitone p q z (Nat.le_succ _))
    · exact survivalProb_nonneg p q z ℓ
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnonneg k)]
  have hsum :
      (∑ k : Fin (ℓ + 1), if k.1 < ℓ then
        survivalProb p q z k.1 - survivalProb p q z (k.1 + 1)
        else survivalProb p q z ℓ) = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last ℓ).1 < ℓ := by simp
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, hlast]
    have htel :
        (∑ k : Fin ℓ, (survivalProb p q z k.1 - survivalProb p q z (k.1 + 1))) =
          survivalProb p q z 0 - survivalProb p q z ℓ := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ survivalProb p q z k - survivalProb p q z (k + 1))]
      exact Finset.sum_range_sub' (fun k ↦ survivalProb p q z k) ℓ
    rw [htel, survivalProb_zero]
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- Exact probability mass function of the accepted draft length `A(x, z) ∈ {0, ..., ℓ}`
conditioned on prefix `x` and draft path `z` (`sec/method.tex:146-156`):
`P(A = k | x, z) = S_k - S_{k+1}` for `k < ℓ` and `P(A = ℓ | x, z) = S_ℓ`. -/
noncomputable def acceptedLengthPMF {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) : PMF (Fin (ℓ + 1)) :=
  PMF.ofFintype
    (fun k : Fin (ℓ + 1) ↦ ENNReal.ofReal (if k.1 < ℓ then
      survivalProb p q z k.1 - survivalProb p q z (k.1 + 1)
      else survivalProb p q z ℓ))
    (sum_acceptedLength_mass p q z)

theorem acceptedLengthPMF_apply_toReal {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) (k : Fin (ℓ + 1)) :
    (acceptedLengthPMF p q z k).toReal =
      if k.1 < ℓ then survivalProb p q z k.1 - survivalProb p q z (k.1 + 1)
      else survivalProb p q z ℓ := by
  unfold acceptedLengthPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact sub_nonneg.mpr (survivalProb_antitone p q z (Nat.le_succ _))
  · exact survivalProb_nonneg p q z ℓ

/-- Expected accepted draft length `𝒜(q_ψ; x) = E_{z ~ q_ψ}[∑_{k=1}^ℓ S_k(x, z)]`
(`eq:EA_def`, `sec/method.tex:157-164`). -/
@[expose] noncomputable def expectedAcceptedLength {ℓ : ℕ} {V : Type*} [Fintype V]
    (p q : AutoregressiveLaw ℓ V) : ℝ :=
  ∑ z : Fin ℓ → V, (q.seqPMF z).toReal * ∑ k ∈ Finset.Icc 1 ℓ, survivalProb p q z k

/-- Marginal path-validity probability `Z_θ(x) = ∑_z p_θ(z | x) κ(x, z)`
(`eq:Z_theta_polished`, `eq:step_Z_main`, `eq:Z_theta_step_thm`). -/
@[expose] noncomputable def marginalValidity {α : Type*} [Fintype α]
    (p : PMF α) (κ : α → ℝ) : ℝ :=
  ∑ z : α, (p z).toReal * κ z

theorem marginalValidity_nonneg {α : Type*} [Fintype α]
    (p : PMF α) {κ : α → ℝ} (hκ : ∀ z, 0 ≤ κ z) :
    0 ≤ marginalValidity p κ :=
  Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hκ z)

theorem marginalValidity_pos {α : Type*} [Fintype α]
    (p : PMF α) {κ : α → ℝ} (hκ : ∀ z, 0 ≤ κ z)
    (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z) :
    0 < marginalValidity p κ := by
  obtain ⟨z₀, hz₀⟩ := p.support_nonempty
  have hpz₀ : p z₀ ≠ 0 := (PMF.mem_support_iff p z₀).mp hz₀
  refine Finset.sum_pos' (fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hκ z))
    ⟨z₀, Finset.mem_univ z₀, ?_⟩
  exact mul_pos (ENNReal.toReal_pos hpz₀ (PMF.apply_ne_top p z₀)) (hκ_pos z₀ hpz₀)

/-- Valid-path posterior distribution `p_θ(z | x, ρ = 1) = p_θ(z | x) κ(x, z) / Z_θ(x)` as a
genuine `PMF` (`eq:posterior_valid_vi`, `eq:step_posterior_main`, `eq:posterior_valid_step_thm`). -/
noncomputable def validPathPosterior {α : Type*} [Fintype α]
    (p : PMF α) (κ : α → ℝ)
    (hκ : ∀ z, 0 ≤ κ z) (hZ : 0 < marginalValidity p κ) : PMF α :=
  PMF.ofFintype
    (fun z ↦ ENNReal.ofReal ((p z).toReal * κ z / marginalValidity p κ))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun z _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hκ z)) hZ.le)]
      rw [← Finset.sum_div]
      change ENNReal.ofReal (marginalValidity p κ / marginalValidity p κ) = 1
      rw [div_self hZ.ne', ENNReal.ofReal_one])

theorem validPathPosterior_apply_toReal {α : Type*} [Fintype α]
    (p : PMF α) (κ : α → ℝ)
    (hκ : ∀ z, 0 ≤ κ z) (hZ : 0 < marginalValidity p κ) (z : α) :
    (validPathPosterior p κ hκ hZ z).toReal =
      (p z).toReal * κ z / marginalValidity p κ := by
  unfold validPathPosterior
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hκ z)) hZ.le

theorem validPathPosterior_ne_zero_iff {α : Type*} [Fintype α]
    (p : PMF α) (κ : α → ℝ)
    (hκ : ∀ z, 0 ≤ κ z) (hZ : 0 < marginalValidity p κ) (z : α) :
    validPathPosterior p κ hκ hZ z ≠ 0 ↔ p z ≠ 0 ∧ 0 < κ z := by
  unfold validPathPosterior
  rw [PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hZ]
  constructor
  · intro hpos
    have hp0 : p z ≠ 0 := by
      intro h0
      simp [h0] at hpos
    have hk0 : 0 < κ z := by
      by_contra hk
      have hkz : κ z = 0 := le_antisymm (not_lt.mp hk) (hκ z)
      simp [hkz] at hpos
    exact ⟨hp0, hk0⟩
  · rintro ⟨hp0, hk0⟩
    exact mul_pos (ENNReal.toReal_pos hp0 (PMF.apply_ne_top p z)) hk0

/-- Real-valued VSD variational objective (ELBO) for a candidate path distribution `q`, target
distribution `p`, and path-level validity function `κ` (`eq:elbo_vi`, `eq:step_vsd_main`,
`eq:VSD_objective_step_thm`): `ℒ_VSD(q; p, κ) = E_{z ~ q}[log κ(z)] - D_KL(q ‖ p)`.

Because `Real.log 0 = 0` and `(⊤ : ℝ≥0∞).toReal = 0` in Lean, this real-valued carrier is only
faithful on `vsdEffectiveDomain p q κ`; see `vsdObjectiveEReal` for the extended-real objective
that maps out-of-domain inputs to `⊥`. -/
@[expose] noncomputable def vsdObjective {α : Type*} [Fintype α] [MeasurableSpace α]
    (p q : PMF α) (κ : α → ℝ) : ℝ :=
  (∑ z : α, (q z).toReal * Real.log (κ z)) - (klDiv q.toMeasure p.toMeasure).toReal

/-- Real-valued self-evaluated VSD objective `ℒ_VSD(q_ψ; x)` where `κ` is induced by `q_ψ` itself
(`eq:elbo_vi`, `eq:vsd_eq5`, `thm:variational_identity`).

Inherits the `Real.log 0 = 0` and `(⊤ : ℝ≥0∞).toReal = 0` totalizations from `vsdObjective`; see
`selfVsdObjectiveEReal` for the extended-real carrier assigning `⊥` outside the effective domain. -/
@[expose] noncomputable def selfVsdObjective {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] (p q : AutoregressiveLaw ℓ V) : ℝ :=
  vsdObjective p.seqPMF q.seqPMF (pathValidityProb p q)

/-- Step-level VSD surrogate `ℒ_VSD^{(t)}(q_ψ; x)` at the `t`-th EM update, holding `κ_t`
(induced by the E-step draft `q_t`) fixed while optimizing `q`
(`eq:step_vsd_main`, `eq:VSD_objective_step_thm`, `thm:variational_identity2`). -/
@[expose] noncomputable def stepVsdObjective {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)]
    (p q_t : AutoregressiveLaw ℓ V) (q : PMF (Fin ℓ → V)) : ℝ :=
  vsdObjective p.seqPMF q (pathValidityProb p q_t)

/-- Verification oracle `o(z_{<ℓ}, x) = w(ℓ) * I[κ(x, z) ≥ κ(x, z̄)]` comparing a draft path `z`
against a greedy target baseline `z̄` (`alg:oracle`, `sec/app.tex:153-159`). Comparing
`pathValidityProb` directly agrees with comparing `log κ` on `(0, 1]` while avoiding Lean's
`Real.log 0 = 0` accepting zero-validity paths over positive-validity baselines. -/
@[expose] noncomputable def oracleGate {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (w : ℝ) (z zBar : Fin ℓ → V) : ℝ :=
  if pathValidityProb p q z ≥ pathValidityProb p q zBar then w else 0

/-- Adaptive Rejection Weighting (ARW) leave-one-out control-variate coefficient `β^{(ℓ,s)}`
(`eq:beta_update`, `eq:beta`, `sec/app.tex:120-121, 190-193`). -/
@[expose] noncomputable def arwWeight {S : Type*} [Fintype S] [DecidableEq S]
    (oPrime oTilde : S → ℝ) (s : S) : ℝ :=
  (∑ j ∈ Finset.univ.erase s, oPrime j * oTilde j) /
    (∑ j ∈ Finset.univ.erase s, oPrime j)

/-- Confidence-Aware Regularization (CAR) weight `ζ^{(ℓ,s)}` normalized via softmax with
temperature `τ` over the sampled batch `S` (`eq:zeta_update`, `sec/app.tex:122-125, 205-209`). -/
@[expose] noncomputable def carWeight {S : Type*} [Fintype S]
    (draftProb : S → ℝ) (τ : ℝ) (s : S) : ℝ :=
  Real.exp (draftProb s / τ) / ∑ j : S, Real.exp (draftProb j / τ)

/-- Top-`K` renormalized distribution `p̂(x) = p(x) / ∑_{y ∈ Ω̂} p(y)` over a subset `Ω̂`
(`sec/app.tex:606-609`). -/
@[expose] noncomputable def topKRenorm {V : Type*} (p : PMF V) (topSet : Finset V) (v : V) : ℝ :=
  (p v).toReal / ∑ u ∈ topSet, (p u).toReal

/-- Real-valued token-level top-`K` distillation cross-entropy loss `ℒ_{Top-K}` (`eq:klv`,
`sec/app.tex:611-615`).

Because `Real.log 0 = 0` in Lean, this real-valued carrier assigns `0` to zero-mass draft tokens;
see `topKLossEReal` for the extended-real loss mapping out-of-domain inputs to `⊤`. -/
@[expose] noncomputable def topKLoss {V : Type*} (p q : PMF V) (topSet : Finset V) : ℝ :=
  -∑ v ∈ topSet, topKRenorm p topSet v * Real.log (topKRenorm q topSet v)

/-- If both target and draft sequence PMFs assign nonzero mass to `z`, every step assigns nonzero
mass and therefore `pathValidityProb p q z > 0`. -/
theorem pathValidityProb_pos_of_seqPMF_ne_zero {ℓ : ℕ} {V : Type*} [Fintype V]
    {p q : AutoregressiveLaw ℓ V} {z : Fin ℓ → V}
    (hp : p.seqPMF z ≠ 0) (hq : q.seqPMF z ≠ 0) :
    0 < pathValidityProb p q z := by
  rw [AutoregressiveLaw.seqPMF_apply, Finset.prod_ne_zero_iff] at hp hq
  exact pathValidityProb_pos_of_steps (fun i ↦ hp i (Finset.mem_univ i))
    (fun i ↦ hq i (Finset.mem_univ i))

/-- Effective domain of the VSD objective: `supp(q) ⊆ supp(p)` and `κ > 0` on `supp(q)`. -/
@[expose] def vsdEffectiveDomain {α : Type*} (p q : PMF α) (κ : α → ℝ) : Prop :=
  (∀ z, q z ≠ 0 → p z ≠ 0) ∧ ∀ z, q z ≠ 0 → 0 < κ z

/-- Extended-real VSD objective returning `(vsdObjective p q κ : EReal)` on
`vsdEffectiveDomain p q κ` and `⊥` outside it. -/
noncomputable def vsdObjectiveEReal {α : Type*} [Fintype α] [MeasurableSpace α]
    (p q : PMF α) (κ : α → ℝ) : EReal := by
  classical
  exact if vsdEffectiveDomain p q κ then (vsdObjective p q κ : EReal) else ⊥

theorem vsdObjectiveEReal_eq_coe_of_mem {α : Type*} [Fintype α] [MeasurableSpace α]
    {p q : PMF α} {κ : α → ℝ} (h : vsdEffectiveDomain p q κ) :
    vsdObjectiveEReal p q κ = (vsdObjective p q κ : EReal) := by
  classical simp [vsdObjectiveEReal, h]

theorem vsdObjectiveEReal_eq_bot_of_not_mem {α : Type*} [Fintype α] [MeasurableSpace α]
    {p q : PMF α} {κ : α → ℝ} (h : ¬vsdEffectiveDomain p q κ) :
    vsdObjectiveEReal p q κ = ⊥ := by
  classical simp [vsdObjectiveEReal, h]

theorem vsdObjectiveEReal_lt_of_not_mem_of_mem {α : Type*} [Fintype α] [MeasurableSpace α]
    {p q₁ q₂ : PMF α} {κ : α → ℝ}
    (h₁ : ¬vsdEffectiveDomain p q₁ κ) (h₂ : vsdEffectiveDomain p q₂ κ) :
    vsdObjectiveEReal p q₁ κ < vsdObjectiveEReal p q₂ κ := by
  rw [vsdObjectiveEReal_eq_bot_of_not_mem h₁, vsdObjectiveEReal_eq_coe_of_mem h₂]
  exact EReal.bot_lt_coe _

/-- Extended-real self-evaluated VSD objective returning `⊥` whenever `q` leaves `supp(p)` or
assigns positive mass to a zero-validity path. -/
noncomputable def selfVsdObjectiveEReal {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] (p q : AutoregressiveLaw ℓ V) : EReal :=
  vsdObjectiveEReal p.seqPMF q.seqPMF (pathValidityProb p q)

theorem selfVsdObjectiveEReal_eq_coe_of_mem {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] {p q : AutoregressiveLaw ℓ V}
    (h : vsdEffectiveDomain p.seqPMF q.seqPMF (pathValidityProb p q)) :
    selfVsdObjectiveEReal p q = (selfVsdObjective p q : EReal) :=
  vsdObjectiveEReal_eq_coe_of_mem h

theorem selfVsdObjectiveEReal_eq_bot_of_not_mem {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] {p q : AutoregressiveLaw ℓ V}
    (h : ¬vsdEffectiveDomain p.seqPMF q.seqPMF (pathValidityProb p q)) :
    selfVsdObjectiveEReal p q = ⊥ :=
  vsdObjectiveEReal_eq_bot_of_not_mem h

/-- Effective domain of `topKLoss`: both `p` and `q` carry positive mass on `topSet`, and `q`
assigns nonzero mass to every token in `topSet` supported by `p`. -/
@[expose] def topKLossEffectiveDomain {V : Type*} (p q : PMF V) (topSet : Finset V) : Prop :=
  (0 < ∑ u ∈ topSet, (p u).toReal) ∧
    (0 < ∑ u ∈ topSet, (q u).toReal) ∧
    ∀ v ∈ topSet, p v ≠ 0 → q v ≠ 0

/-- Extended-real top-`K` distillation loss returning `(topKLoss p q topSet : EReal)` on
`topKLossEffectiveDomain p q topSet` and `⊤` outside it. -/
noncomputable def topKLossEReal {V : Type*} (p q : PMF V) (topSet : Finset V) : EReal := by
  classical
  exact if topKLossEffectiveDomain p q topSet then (topKLoss p q topSet : EReal) else ⊤

theorem topKLossEReal_eq_coe_of_mem {V : Type*} {p q : PMF V} {topSet : Finset V}
    (h : topKLossEffectiveDomain p q topSet) :
    topKLossEReal p q topSet = (topKLoss p q topSet : EReal) := by
  classical simp [topKLossEReal, h]

theorem topKLossEReal_eq_top_of_not_mem {V : Type*} {p q : PMF V} {topSet : Finset V}
    (h : ¬topKLossEffectiveDomain p q topSet) :
    topKLossEReal p q topSet = ⊤ := by
  classical simp [topKLossEReal, h]

theorem topKLossEReal_lt_of_mem_of_not_mem {V : Type*} {p q₁ q₂ : PMF V} {topSet : Finset V}
    (h₁ : topKLossEffectiveDomain p q₁ topSet) (h₂ : ¬topKLossEffectiveDomain p q₂ topSet) :
    topKLossEReal p q₁ topSet < topKLossEReal p q₂ topSet := by
  rw [topKLossEReal_eq_coe_of_mem h₁, topKLossEReal_eq_top_of_not_mem h₂]
  exact EReal.coe_lt_top _

end Papers.arxiv_2602_05774

end
