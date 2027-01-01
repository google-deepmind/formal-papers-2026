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

public import Papers.arxiv_2602_05774.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# EM Algorithm Components and Top-`K` Distillation Loss (`arXiv:2602.05774v6`)

Formalization of the Monte Carlo EM algorithm components (Appendix B, `sec/app.tex:75-213`) and the
token-level top-`K` renormalized cross-entropy distillation loss (Appendix D, `sec/app.tex:605-615`,
`eq:klv`) from *Variational Speculative Decoding: Rethinking Draft Training from Token Likelihood
to Sequence Acceptance* (`arXiv:2602.05774v6`), proved under standard Lean axioms.

## Main definitions

* `basicGradient`: M-step weighted score-function gradient estimator (`eq:basic`).
* `controlVariateGradient`: M-step variance-reduced gradient estimator incorporating ARW and CAR
  (`eq:advance`, `eq:grad_final`).

## Main results

* Verification oracle (`alg:oracle`): `oracleGate_self`, `oracleGate_eq_ite_ge`,
  `oracleGate_nonneg`, `oracleGate_le`.
* ARW (`eq:beta_update`, `eq:beta`) and gradient regimes: `arwWeight_nonneg`, `arwWeight_le_one`,
  `arwWeight_eq_zero_of_all_rejected`, `arwWeight_eq_one_of_all_accepted`,
  `controlVariateGradient_eq_basicGradient_of_beta_zero`,
  `controlVariateGradient_eq_zero_of_matched_unit`.
* CAR (`eq:zeta_update`): `carWeight_pos`, `sum_carWeight_eq_one`, `carWeight_le_one`,
  `carWeight_lt_iff`, `carWeight_eq_inv_card_of_const`.
* Top-`K` distillation loss (`eq:klv`): `topKRenorm_nonneg`, `sum_topKRenorm_eq_one`,
  `topKRenorm_le_one`, `topKLoss_eq_self_add_kl`, `topKLoss_ge_self`, `topKLoss_eq_self_iff`.
* Non-vacuity: `exists_nondegenerate_arw_car_topK_witness`.
-/

public section

namespace Papers.arxiv_2602_05774

open scoped BigOperators ENNReal NNReal
open PaperLib.InformationTheory InformationTheory

/-! ### Verification Oracle (`alg:oracle`, `sec/app.tex:142-173`) -/

private theorem oracleGate_eq {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (w : ℝ) (z zBar : Fin ℓ → V) :
    oracleGate p q w z zBar =
      if pathValidityProb p q z ≥ pathValidityProb p q zBar then w else 0 :=
  rfl

/-- A proposal identical to the greedy target baseline `zBar` always passes the verification oracle
and receives the full length weight `w`. -/
theorem oracleGate_self {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (w : ℝ) (zBar : Fin ℓ → V) :
    oracleGate p q w zBar zBar = w := by
  rw [oracleGate_eq]
  simp

/-- When both the candidate path `z` and the greedy baseline `zBar` have positive validity
probability, `oracleGate` agrees with direct comparison of `pathValidityProb`. -/
theorem oracleGate_eq_ite_ge {ℓ : ℕ} {V : Type*}
    {p q : AutoregressiveLaw ℓ V} {w : ℝ} {z zBar : Fin ℓ → V}
    (hz : 0 < pathValidityProb p q z) (hzBar : 0 < pathValidityProb p q zBar) :
    oracleGate p q w z zBar =
      if pathValidityProb p q z ≥ pathValidityProb p q zBar then w else 0 := by
  let _ := hz; let _ := hzBar
  exact oracleGate_eq p q w z zBar

/-- A candidate path with strictly smaller validity probability than the baseline `zBar` is
rejected by `oracleGate`, even when `pathValidityProb p q z = 0`. -/
theorem oracleGate_eq_zero_of_lt {ℓ : ℕ} {V : Type*}
    {p q : AutoregressiveLaw ℓ V} {w : ℝ} {z zBar : Fin ℓ → V}
    (hlt : pathValidityProb p q z < pathValidityProb p q zBar) :
    oracleGate p q w z zBar = 0 := by
  rw [oracleGate_eq]
  simp [not_le.mpr hlt]

/-- Under a nonnegative length weight `w`, the verification oracle returns a nonnegative value. -/
theorem oracleGate_nonneg {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) {w : ℝ} (hw : 0 ≤ w) (z zBar : Fin ℓ → V) :
    0 ≤ oracleGate p q w z zBar := by
  rw [oracleGate_eq]
  split_ifs
  · exact hw
  · exact le_rfl

/-- Under a nonnegative length weight `w`, the verification oracle is bounded above by `w`. -/
theorem oracleGate_le {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) {w : ℝ} (hw : 0 ≤ w) (z zBar : Fin ℓ → V) :
    oracleGate p q w z zBar ≤ w := by
  rw [oracleGate_eq]
  split_ifs
  · exact le_rfl
  · exact hw

/-! ### M-Step Gradient Estimators, ARW, and CAR (`sec/app.tex:111-135, 187-212`) -/

/-- Basic M-step weighted gradient estimator (`eq:basic`, `sec/app.tex:111-117`):
`ĝ = (∑_{l,s} o'^{(l,s)})⁻¹ • ∑_{l,s} o'^{(l,s)} • ∇_ψ log q_ψ(z^{(s)}_{<l} | x)`. -/
@[expose] noncomputable def basicGradient {L S E : Type*} [Fintype L] [Fintype S]
    [AddCommGroup E] [Module ℝ E] (oPrime : L → S → ℝ) (gradCorr : L → S → E) : E :=
  (∑ l : L, ∑ s : S, oPrime l s)⁻¹ • ∑ l : L, ∑ s : S, oPrime l s • gradCorr l s

/-- Variance-reduced M-step control-variate gradient estimator incorporating ARW (`β`) and CAR
(`ζ`) (`eq:advance`, `eq:grad_final`, `sec/app.tex:126-135, 178-184`):
`ĝ = (∑ o')⁻¹ • ∑ o' • (gradCorr - (β * ζ) • gradDraft)`. -/
@[expose] noncomputable def controlVariateGradient {L S E : Type*} [Fintype L] [Fintype S]
    [AddCommGroup E] [Module ℝ E] (oPrime β ζ : L → S → ℝ)
    (gradCorr gradDraft : L → S → E) : E :=
  (∑ l : L, ∑ s : S, oPrime l s)⁻¹ •
    ∑ l : L, ∑ s : S, oPrime l s • (gradCorr l s - (β l s * ζ l s) • gradDraft l s)

/-- Decomposition of `controlVariateGradient` into the basic target-proposal gradient minus the
ARW/CAR-weighted proposal-correction gradient (`eq:grad_final`). -/
theorem controlVariateGradient_eq_sub {L S E : Type*} [Fintype L] [Fintype S]
    [AddCommGroup E] [Module ℝ E] (oPrime β ζ : L → S → ℝ)
    (gradCorr gradDraft : L → S → E) :
    controlVariateGradient oPrime β ζ gradCorr gradDraft =
      basicGradient oPrime gradCorr -
        (∑ l : L, ∑ s : S, oPrime l s)⁻¹ •
          ∑ l : L, ∑ s : S, (oPrime l s * (β l s * ζ l s)) • gradDraft l s := by
  unfold controlVariateGradient basicGradient
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]

private theorem arwWeight_eq {S : Type*} [Fintype S] [DecidableEq S]
    (oPrime oTilde : S → ℝ) (s : S) :
    arwWeight oPrime oTilde s =
      (∑ j ∈ Finset.univ.erase s, oPrime j * oTilde j) /
        (∑ j ∈ Finset.univ.erase s, oPrime j) :=
  rfl

/-- Nonnegativity of the ARW leave-one-out control-variate coefficient `β^{(ℓ,s)}` when all
leave-one-out corrected weights `o'` and proposal validity weights `õ` are nonnegative. -/
theorem arwWeight_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {oPrime oTilde : S → ℝ} {s : S}
    (hoPrime : ∀ j ≠ s, 0 ≤ oPrime j) (hoTilde : ∀ j ≠ s, 0 ≤ oTilde j) :
    0 ≤ arwWeight oPrime oTilde s := by
  rw [arwWeight_eq]
  refine div_nonneg ?_ (Finset.sum_nonneg fun j hj ↦ hoPrime j (Finset.ne_of_mem_erase hj))
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hne : j ≠ s := Finset.ne_of_mem_erase hj
  exact mul_nonneg (hoPrime j hne) (hoTilde j hne)

/-- Upper bound `β^{(ℓ,s)} ≤ 1` for the ARW leave-one-out control-variate coefficient when the
leave-one-out corrected weights are nonnegative and proposal validity weights are at most `1`. -/
theorem arwWeight_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {oPrime oTilde : S → ℝ} {s : S}
    (hoPrime : ∀ j ≠ s, 0 ≤ oPrime j) (hoTilde : ∀ j ≠ s, oTilde j ≤ 1) :
    arwWeight oPrime oTilde s ≤ 1 := by
  rw [arwWeight_eq]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun j hj ↦ hoPrime j (Finset.ne_of_mem_erase hj))
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hne : j ≠ s := Finset.ne_of_mem_erase hj
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hoTilde j hne) (hoPrime j hne)

/-- When every other proposal in the batch is rejected (`õ = 0`), the ARW coefficient vanishes. -/
theorem arwWeight_eq_zero_of_all_rejected {S : Type*} [Fintype S] [DecidableEq S]
    {oPrime oTilde : S → ℝ} {s : S}
    (hrej : ∀ j ≠ s, oTilde j = 0) :
    arwWeight oPrime oTilde s = 0 := by
  rw [arwWeight_eq]
  have hnum : ∑ j ∈ Finset.univ.erase s, oPrime j * oTilde j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hrej j (Finset.ne_of_mem_erase hj), mul_zero]
  rw [hnum, zero_div]

/-- When every other proposal in the batch is accepted (`õ = 1`) and the leave-one-out total
corrected weight is nonzero, the ARW coefficient equals `1`. -/
theorem arwWeight_eq_one_of_all_accepted {S : Type*} [Fintype S] [DecidableEq S]
    {oPrime oTilde : S → ℝ} {s : S}
    (hacc : ∀ j ≠ s, oTilde j = 1)
    (hden : ∑ j ∈ Finset.univ.erase s, oPrime j ≠ 0) :
    arwWeight oPrime oTilde s = 1 := by
  rw [arwWeight_eq]
  have hnum : ∑ j ∈ Finset.univ.erase s, oPrime j * oTilde j =
      ∑ j ∈ Finset.univ.erase s, oPrime j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hacc j (Finset.ne_of_mem_erase hj), mul_one]
  rw [hnum, div_self hden]

/-- Low-reliability regime (`β = 0`, `sec/app.tex:196`): the control-variate gradient reduces
exactly to the basic target-proposal gradient estimator. -/
theorem controlVariateGradient_eq_basicGradient_of_beta_zero
    {L S E : Type*} [Fintype L] [Fintype S] [AddCommGroup E] [Module ℝ E]
    {oPrime β ζ : L → S → ℝ} {gradCorr gradDraft : L → S → E}
    (hβ : ∀ l s, β l s = 0) :
    controlVariateGradient oPrime β ζ gradCorr gradDraft =
      basicGradient oPrime gradCorr := by
  unfold controlVariateGradient basicGradient
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hβ l s, zero_mul, zero_smul, sub_zero]

/-- High-reliability matched-proposal regime (`sec/app.tex:197`): when `gradCorr = gradDraft`
and `β = ζ = 1` across the batch, the target and correction terms cancel identically. -/
theorem controlVariateGradient_eq_zero_of_matched_unit
    {L S E : Type*} [Fintype L] [Fintype S] [AddCommGroup E] [Module ℝ E]
    {oPrime β ζ : L → S → ℝ} {gradCorr gradDraft : L → S → E}
    (hmatch : ∀ l s, gradCorr l s = gradDraft l s ∧ β l s = 1 ∧ ζ l s = 1) :
    controlVariateGradient oPrime β ζ gradCorr gradDraft = 0 := by
  unfold controlVariateGradient
  have hsum :
      ∑ l : L, ∑ s : S, oPrime l s • (gradCorr l s - (β l s * ζ l s) • gradDraft l s) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    rcases hmatch l s with ⟨hgd, hβ, hζ⟩
    rw [hgd, hβ, hζ, mul_one, one_smul, sub_self, smul_zero]
  rw [hsum, smul_zero]

private theorem carWeight_eq {S : Type*} [Fintype S]
    (draftProb : S → ℝ) (τ : ℝ) (s : S) :
    carWeight draftProb τ s =
      Real.exp (draftProb s / τ) / ∑ j : S, Real.exp (draftProb j / τ) :=
  rfl

/-- Positivity of the CAR softmax weight `ζ^{(ℓ,s)}` on a nonempty batch `S`. -/
theorem carWeight_pos {S : Type*} [Fintype S] [Nonempty S]
    (draftProb : S → ℝ) (τ : ℝ) (s : S) :
    0 < carWeight draftProb τ s := by
  rw [carWeight_eq]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Normalization of the CAR softmax weights: `∑_{s ∈ S} ζ^{(ℓ,s)} = 1`. -/
theorem sum_carWeight_eq_one {S : Type*} [Fintype S] [Nonempty S]
    (draftProb : S → ℝ) (τ : ℝ) :
    ∑ s : S, carWeight draftProb τ s = 1 := by
  simp_rw [carWeight_eq]
  have hden : 0 < ∑ j : S, Real.exp (draftProb j / τ) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [← Finset.sum_div, div_self hden.ne']

/-- Upper bound `ζ^{(ℓ,s)} ≤ 1` for every CAR softmax weight on a nonempty batch. -/
theorem carWeight_le_one {S : Type*} [Fintype S] [Nonempty S]
    (draftProb : S → ℝ) (τ : ℝ) (s : S) :
    carWeight draftProb τ s ≤ 1 := by
  rw [carWeight_eq]
  have hden : 0 < ∑ j : S, Real.exp (draftProb j / τ) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact (div_le_one hden).mpr
    (Finset.single_le_sum (f := fun j ↦ Real.exp (draftProb j / τ))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s))

/-- Strict monotonicity of CAR weights under positive temperature `τ > 0` (`sec/app.tex:212`):
more confident rejected proposals receive strictly larger CAR penalty weights. -/
theorem carWeight_lt_iff {S : Type*} [Fintype S] [Nonempty S]
    (draftProb : S → ℝ) {τ : ℝ} (hτ : 0 < τ) (s₁ s₂ : S) :
    carWeight draftProb τ s₁ < carWeight draftProb τ s₂ ↔ draftProb s₁ < draftProb s₂ := by
  rw [carWeight_eq, carWeight_eq]
  have hden : 0 < ∑ j : S, Real.exp (draftProb j / τ) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [div_lt_div_iff_of_pos_right hden, Real.exp_lt_exp, div_lt_div_iff_of_pos_right hτ]

/-- When all proposals in the batch share the same draft probability `c`, CAR assigns uniform
weights `|S|⁻¹`. -/
theorem carWeight_eq_inv_card_of_const {S : Type*} [Fintype S] [Nonempty S]
    {draftProb : S → ℝ} {c : ℝ} (hconst : ∀ s, draftProb s = c) (τ : ℝ) (s : S) :
    carWeight draftProb τ s = (Fintype.card S : ℝ)⁻¹ := by
  rw [carWeight_eq]
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hexp : Real.exp (c / τ) ≠ 0 := (Real.exp_pos _).ne'
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard, hexp]

/-! ### Top-`K` Renormalized Cross-Entropy Distillation Loss (`sec/app.tex:605-615`, `eq:klv`) -/

private theorem topKRenorm_eq {V : Type*} (p : PMF V) (topSet : Finset V) (v : V) :
    topKRenorm p topSet v = (p v).toReal / ∑ u ∈ topSet, (p u).toReal :=
  rfl

private theorem topKLoss_eq {V : Type*} (p q : PMF V) (topSet : Finset V) :
    topKLoss p q topSet = -∑ v ∈ topSet, topKRenorm p topSet v * Real.log (topKRenorm q topSet v) :=
  rfl

/-- Nonnegativity of the top-`K` renormalized token probability `p̂(v)`. -/
theorem topKRenorm_nonneg {V : Type*} (p : PMF V) (topSet : Finset V) (v : V) :
    0 ≤ topKRenorm p topSet v :=
  div_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Positivity of `p̂(v)` whenever the top-`K` mass is positive and `p v ≠ 0`. -/
theorem topKRenorm_pos {V : Type*} {p : PMF V} {topSet : Finset V} {v : V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal) (hv : p v ≠ 0) :
    0 < topKRenorm p topSet v :=
  div_pos (ENNReal.toReal_pos hv (PMF.apply_ne_top p v)) hp

/-- The top-`K` renormalized probabilities sum to `1` over `topSet` whenever the total probability
mass on `topSet` is positive. -/
theorem sum_topKRenorm_eq_one {V : Type*} {p : PMF V} {topSet : Finset V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal) :
    ∑ v ∈ topSet, topKRenorm p topSet v = 1 := by
  simp_rw [topKRenorm_eq]
  rw [← Finset.sum_div, div_self hp.ne']

/-- Every token `v ∈ topSet` has top-`K` renormalized probability at most `1`. -/
theorem topKRenorm_le_one {V : Type*} (p : PMF V) {topSet : Finset V} {v : V}
    (hv : v ∈ topSet) :
    topKRenorm p topSet v ≤ 1 := by
  rw [topKRenorm_eq]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hv)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Nonnegativity of the top-`K` cross-entropy distillation loss `ℒ_{Top-K}`. -/
theorem topKLoss_nonneg {V : Type*} (p q : PMF V) (topSet : Finset V) :
    0 ≤ topKLoss p q topSet := by
  rw [topKLoss_eq, neg_nonneg]
  refine Finset.sum_nonpos fun v hv ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (topKRenorm_nonneg p topSet v)
    (Real.log_nonpos (topKRenorm_nonneg q topSet v) (topKRenorm_le_one q hv))

/-- Cross-entropy / KL decomposition of `topKLoss`: `ℒ_{Top-K}(p, q) = H(p̂) + D_KL(p̂ ‖ q̂)` on
`topSet` whenever `p` and `q` have positive mass on `topSet` and `q` dominates `p` on `topSet`. -/
theorem topKLoss_eq_self_add_kl {V : Type*} {p q : PMF V} {topSet : Finset V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal)
    (hq : 0 < ∑ u ∈ topSet, (q u).toReal)
    (hsupp : ∀ v ∈ topSet, p v ≠ 0 → q v ≠ 0) :
    topKLoss p q topSet =
      topKLoss p p topSet +
        ∑ v ∈ topSet, topKRenorm p topSet v *
          Real.log (topKRenorm p topSet v / topKRenorm q topSet v) := by
  rw [topKLoss_eq, topKLoss_eq, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  by_cases hpv : p v = 0
  · have hr0 : topKRenorm p topSet v = 0 := by
      rw [topKRenorm_eq, hpv, ENNReal.toReal_zero, zero_div]
    simp [hr0]
  · have hp_pos : 0 < topKRenorm p topSet v := topKRenorm_pos hp hpv
    have hq_pos : 0 < topKRenorm q topSet v := topKRenorm_pos hq (hsupp v hv hpv)
    rw [Real.log_div hp_pos.ne' hq_pos.ne']
    ring

private theorem term_sub_le_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have hlog : Real.log (b / a) ≤ b / a - 1 := by
    have hexp := Real.add_one_le_exp (Real.log (b / a))
    rw [Real.exp_log (div_pos hb ha)] at hexp
    linarith
  have hmul : a * Real.log (b / a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left hlog ha.le
  have hlog_neg : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring
  have hsimp : a * (b / a - 1) = b - a := by field_simp [ha.ne']
  rw [hlog_neg, hsimp] at hmul
  linarith

private theorem eq_of_mul_log_div_eq_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a * Real.log (a / b) = a - b) : b = a := by
  have hlog : Real.log (b / a) = b / a - 1 := by
    have hneg : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring
    have hdiv : Real.log (a / b) = 1 - b / a := by
      have := congr_arg (fun t ↦ t / a) heq
      field_simp [ha.ne'] at this ⊢; linarith
    linarith
  have hzero : Real.log (b / a) = 0 := by
    by_contra hne
    have hlt := Real.add_one_lt_exp hne
    rw [Real.exp_log (div_pos hb ha)] at hlt
    linarith
  have hratio : b / a = 1 := by
    have := congr_arg Real.exp hzero
    rwa [Real.exp_log (div_pos hb ha), Real.exp_zero] at this
  exact (div_eq_one_iff_eq ha.ne').mp hratio

/-- Gibbs' inequality for the top-`K` cross-entropy loss: the top-`K` loss `ℒ_{Top-K}(p, q)` is
minimized when the renormalized draft matches the renormalized target. -/
theorem topKLoss_ge_self {V : Type*} {p q : PMF V} {topSet : Finset V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal)
    (hq : 0 < ∑ u ∈ topSet, (q u).toReal)
    (hsupp : ∀ v ∈ topSet, p v ≠ 0 → q v ≠ 0) :
    topKLoss p p topSet ≤ topKLoss p q topSet := by
  rw [topKLoss_eq_self_add_kl hp hq hsupp, le_add_iff_nonneg_right]
  have hsum_sub :
      ∑ v ∈ topSet, (topKRenorm p topSet v - topKRenorm q topSet v) = 0 := by
    rw [Finset.sum_sub_distrib, sum_topKRenorm_eq_one hp, sum_topKRenorm_eq_one hq, sub_self]
  rw [← hsum_sub]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  by_cases hpv : p v = 0
  · have hr0 : topKRenorm p topSet v = 0 := by
      rw [topKRenorm_eq, hpv, ENNReal.toReal_zero, zero_div]
    have hq0 : 0 ≤ topKRenorm q topSet v := topKRenorm_nonneg q topSet v
    rw [hr0, zero_sub, zero_mul]
    linarith
  · exact term_sub_le_mul_log_div (topKRenorm_pos hp hpv) (topKRenorm_pos hq (hsupp v hv hpv))

/-- Strict optimality characterization of `topKLoss`: when `p` is strictly positive on `topSet`,
`ℒ_{Top-K}(p, q)` achieves its minimum `ℒ_{Top-K}(p, p)` if and only if the renormalized
distributions `q̂` and `p̂` agree everywhere on `topSet`. -/
theorem topKLoss_eq_self_iff {V : Type*} {p q : PMF V} {topSet : Finset V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal)
    (hq : 0 < ∑ u ∈ topSet, (q u).toReal)
    (hsupp : ∀ v ∈ topSet, p v ≠ 0 → q v ≠ 0)
    (hp_pos : ∀ v ∈ topSet, p v ≠ 0) :
    topKLoss p q topSet = topKLoss p p topSet ↔
      ∀ v ∈ topSet, topKRenorm q topSet v = topKRenorm p topSet v := by
  constructor
  · intro heq
    rw [topKLoss_eq_self_add_kl hp hq hsupp, add_eq_left] at heq
    have hsum_zero :
        ∑ v ∈ topSet,
          (topKRenorm p topSet v *
            Real.log (topKRenorm p topSet v / topKRenorm q topSet v) -
            (topKRenorm p topSet v - topKRenorm q topSet v)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, heq,
        sum_topKRenorm_eq_one hp, sum_topKRenorm_eq_one hq]
      ring
    have hnonneg : ∀ v ∈ topSet,
        0 ≤ topKRenorm p topSet v *
          Real.log (topKRenorm p topSet v / topKRenorm q topSet v) -
          (topKRenorm p topSet v - topKRenorm q topSet v) := fun v hv ↦
      sub_nonneg.mpr (term_sub_le_mul_log_div (topKRenorm_pos hp (hp_pos v hv))
        (topKRenorm_pos hq (hsupp v hv (hp_pos v hv))))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    intro v hv
    exact eq_of_mul_log_div_eq_sub (topKRenorm_pos hp (hp_pos v hv))
      (topKRenorm_pos hq (hsupp v hv (hp_pos v hv))) (sub_eq_zero.mp (hterm v hv))
  · intro hrenorm
    rw [topKLoss_eq, topKLoss_eq]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hrenorm v hv]

/-! ### Non-Vacuity Witness -/

private noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def skewedBoolPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 3 / 4 else 1 / 4)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

/-- Concrete unconditional non-vacuity witness on finite domains demonstrating:
1. a strictly interior ARW weight (`0 < arwWeight < 1`) with binary `{0, 1}` proposal validity,
2. strictly ordered CAR weights under positive temperature `τ > 0`, and
3. strict top-`K` cross-entropy suboptimality `topKLoss p p topSet < topKLoss p q topSet` for
   distinct full-support `PMF Bool` distributions. -/
theorem exists_nondegenerate_arw_car_topK_witness :
    ∃ (oPrime oTilde : Fin 3 → ℝ) (s : Fin 3)
      (draftProb : Bool → ℝ) (τ : ℝ)
      (p q : PMF Bool) (topSet : Finset Bool),
      (∀ j ≠ s, 0 ≤ oPrime j) ∧
      (∀ j ≠ s, 0 ≤ oTilde j) ∧
      (∀ j ≠ s, oTilde j ≤ 1) ∧
      0 < arwWeight oPrime oTilde s ∧
      arwWeight oPrime oTilde s < 1 ∧
      0 < τ ∧
      draftProb false < draftProb true ∧
      carWeight draftProb τ false < carWeight draftProb τ true ∧
      0 < ∑ u ∈ topSet, (p u).toReal ∧
      0 < ∑ u ∈ topSet, (q u).toReal ∧
      (∀ v ∈ topSet, p v ≠ 0) ∧
      (∀ v ∈ topSet, q v ≠ 0) ∧
      topKLoss p p topSet < topKLoss p q topSet := by
  refine ⟨fun _ ↦ 1, fun j ↦ if j = 1 then 1 else 0, 0,
    fun b ↦ if b then 1 else 0, 1, uniformBoolPMF, skewedBoolPMF, Finset.univ, ?_⟩
  have harw : arwWeight (fun _ : Fin 3 ↦ (1 : ℝ))
      (fun j : Fin 3 ↦ if j = 1 then (1 : ℝ) else 0) 0 = 1 / 2 := by
    rw [arwWeight_eq]
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [herase]
    norm_num
  have hp_val : ∀ b : Bool, (uniformBoolPMF b).toReal = 1 / 2 := fun b ↦ by simp [uniformBoolPMF]
  have hq_true : (skewedBoolPMF true).toReal = 3 / 4 := by simp [skewedBoolPMF]; norm_num
  have hq_false : (skewedBoolPMF false).toReal = 1 / 4 := by simp [skewedBoolPMF]
  have hp_sum : ∑ u ∈ (Finset.univ : Finset Bool), (uniformBoolPMF u).toReal = 1 := by simp [hp_val]
  have hq_sum : ∑ u ∈ (Finset.univ : Finset Bool), (skewedBoolPMF u).toReal = 1 := by
    simp [hq_true, hq_false]; norm_num
  have hp_ne : ∀ v ∈ (Finset.univ : Finset Bool), uniformBoolPMF v ≠ 0 := fun v _ ↦ by
    simp [uniformBoolPMF]
  have hq_ne : ∀ v ∈ (Finset.univ : Finset Bool), skewedBoolPMF v ≠ 0 := fun v _ ↦ by
    cases v <;> simp [skewedBoolPMF]
  have hloss_lt : topKLoss uniformBoolPMF uniformBoolPMF Finset.univ <
      topKLoss uniformBoolPMF skewedBoolPMF Finset.univ := by
    have hle := topKLoss_ge_self (p := uniformBoolPMF) (q := skewedBoolPMF)
      (topSet := Finset.univ) (by linarith) (by linarith) (fun v hv _ ↦ hq_ne v hv)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hiff := (topKLoss_eq_self_iff (p := uniformBoolPMF) (q := skewedBoolPMF)
      (topSet := Finset.univ) (by linarith) (by linarith)
      (fun v hv _ ↦ hq_ne v hv) hp_ne).mp heq.symm
    have htrue := hiff true (Finset.mem_univ true)
    rw [topKRenorm_eq, topKRenorm_eq, hp_sum, hq_sum, hp_val true, hq_true] at htrue
    norm_num at htrue
  refine ⟨fun _ _ ↦ by norm_num, fun j _ ↦ by dsimp only; split_ifs <;> norm_num,
    fun j _ ↦ by dsimp only; split_ifs <;> norm_num, by linarith, by linarith, by norm_num,
    by norm_num,
    (carWeight_lt_iff (fun b : Bool ↦ if b then (1 : ℝ) else 0) (by norm_num) false true).mpr
      (by norm_num),
    by linarith, by linarith, hp_ne, hq_ne, hloss_lt⟩

/-! ### Unconditional Extended-Real Top-`K` Loss Optimality -/

/-- When `p` carries positive mass on `topSet`, `topKLossEReal p p topSet` equals the coerced
real-valued entropy `(topKLoss p p topSet : EReal)`. -/
theorem topKLossEReal_self {V : Type*} {p : PMF V} {topSet : Finset V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal) :
    topKLossEReal p p topSet = (topKLoss p p topSet : EReal) :=
  topKLossEReal_eq_coe_of_mem ⟨hp, hp, fun _ _ h ↦ h⟩

/-- Unconditional Gibbs inequality for `topKLossEReal`: no support or positive-mass assumption on
`q` is needed. -/
theorem topKLossEReal_ge_self {V : Type*} {p q : PMF V} {topSet : Finset V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal) :
    (topKLoss p p topSet : EReal) ≤ topKLossEReal p q topSet := by
  let _ := hp
  by_cases hdom : topKLossEffectiveDomain p q topSet
  · rw [topKLossEReal_eq_coe_of_mem hdom]
    exact EReal.coe_le_coe_iff.mpr (topKLoss_ge_self hdom.1 hdom.2.1 hdom.2.2)
  · rw [topKLossEReal_eq_top_of_not_mem hdom]
    exact le_top

/-- Unconditional optimality characterization for `topKLossEReal`: equals `(topKLoss p p topSet)`
iff `q` lies in `topKLossEffectiveDomain p q topSet` and matches `p`'s renormalization on
`topSet`. -/
theorem topKLossEReal_eq_self_iff {V : Type*} {p q : PMF V} {topSet : Finset V}
    (hp : 0 < ∑ u ∈ topSet, (p u).toReal) (hp_pos : ∀ v ∈ topSet, p v ≠ 0) :
    topKLossEReal p q topSet = (topKLoss p p topSet : EReal) ↔
      topKLossEffectiveDomain p q topSet ∧
        ∀ v ∈ topSet, topKRenorm q topSet v = topKRenorm p topSet v := by
  let _ := hp
  constructor
  · intro heq
    by_cases hdom : topKLossEffectiveDomain p q topSet
    · rw [topKLossEReal_eq_coe_of_mem hdom, EReal.coe_eq_coe_iff] at heq
      exact ⟨hdom, (topKLoss_eq_self_iff hdom.1 hdom.2.1 hdom.2.2 hp_pos).mp heq⟩
    · rw [topKLossEReal_eq_top_of_not_mem hdom] at heq
      exact absurd heq (EReal.top_ne_coe _)
  · rintro ⟨hdom, hrenorm⟩
    rw [topKLossEReal_eq_coe_of_mem hdom]
    exact congrArg (fun r : ℝ ↦ (r : EReal))
      ((topKLoss_eq_self_iff hdom.1 hdom.2.1 hdom.2.2 hp_pos).mpr hrenorm)

end Papers.arxiv_2602_05774

end
