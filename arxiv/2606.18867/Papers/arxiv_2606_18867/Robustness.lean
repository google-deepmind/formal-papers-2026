/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Oracle
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Inherent robustness under cost uncertainty (Section 7.1)

With the baseline `(Σ, θ*, σ²)` of `D : StratData ι` held fixed and the inverse-cost matrix `K`
varying, `MSE_K(θ, b) = (θ − θ*)ᵀ Σ (θ − θ*) + (b + θᵀ K θ)² + σ²`. For every `K` the strategic
optimum is `OPT = σ²` (Lemma A.1). For a set `𝒦` of plausible inverse-cost matrices the
worst-case excess risk of a fixed rule `(θ, b)` is `sup_{K ∈ 𝒦} {MSE_K(θ, b) − OPT}`.

* **Proposition 2** (Eq. (11)): for `𝒦` nonempty and compact the worst case equals
  `(θ − θ*)ᵀΣ(θ − θ*) + max {(b + q_lo(θ))², (b + q_hi(θ))²}`; for intercept correction it equals
  `sup_{K ∈ 𝒦} (θ*ᵀ(K − K̂)θ*)²`; the best fixed intercept places `−b` at the midpoint of
  `[q_lo, q_hi]`.
* **Example 3** (regularization alone) and **Example 4** (feature selection and regularization
  together), with exact rational values.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

/-! ### Extreme values of `θᵀ K θ` over a set of matrices -/

section Extremes

variable {ι : Type*} [Fintype ι]

/-- `q_lo(θ) = inf_{K ∈ 𝒦} θᵀ K θ`. -/
def qLo (Ks : Set (Matrix ι ι ℝ)) (θ : ι → ℝ) : ℝ := sInf ((fun K => qf K θ) '' Ks)

theorem qLo_def (Ks : Set (Matrix ι ι ℝ)) (θ : ι → ℝ) :
    qLo Ks θ = sInf ((fun K => qf K θ) '' Ks) := (rfl)

/-- `q_hi(θ) = sup_{K ∈ 𝒦} θᵀ K θ`. -/
def qHi (Ks : Set (Matrix ι ι ℝ)) (θ : ι → ℝ) : ℝ := sSup ((fun K => qf K θ) '' Ks)

theorem qHi_def (Ks : Set (Matrix ι ι ℝ)) (θ : ι → ℝ) :
    qHi Ks θ = sSup ((fun K => qf K θ) '' Ks) := (rfl)

/-- `K ↦ θᵀ K θ` is continuous in the matrix entries. -/
theorem continuous_qf_matrix (θ : ι → ℝ) : Continuous fun K : Matrix ι ι ℝ => qf K θ := by
  simp only [qf_def, dotProduct, mulVec]
  fun_prop

/-- Convexity of `q ↦ (b + q)²`: on `[lo, hi]` it is maximised at an endpoint. -/
theorem sq_le_max_of_mem_Icc {lo hi q : ℝ} (b : ℝ) (h1 : lo ≤ q) (h2 : q ≤ hi) :
    (b + q) ^ 2 ≤ max ((b + lo) ^ 2) ((b + hi) ^ 2) := by
  rcases le_total 0 (b + q) with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- Compactness: the extrema of `K ↦ θᵀKθ` over a nonempty compact `𝒦` are attained. -/
theorem exists_qLo_qHi {Ks : Set (Matrix ι ι ℝ)} (hne : Ks.Nonempty) (hc : IsCompact Ks)
    (θ : ι → ℝ) :
    (∃ K ∈ Ks, qf K θ = qLo Ks θ) ∧ (∃ K ∈ Ks, qf K θ = qHi Ks θ) ∧
      ∀ K ∈ Ks, qLo Ks θ ≤ qf K θ ∧ qf K θ ≤ qHi Ks θ := by
  obtain ⟨Kl, hKl, hmin⟩ := hc.exists_isMinOn hne (continuous_qf_matrix θ).continuousOn
  obtain ⟨Ku, hKu, hmax⟩ := hc.exists_isMaxOn hne (continuous_qf_matrix θ).continuousOn
  have hlo : qLo Ks θ = qf Kl θ := by
    rw [qLo_def]
    exact IsLeast.csInf_eq ⟨⟨Kl, hKl, rfl⟩, by rintro _ ⟨K, hK, rfl⟩; exact hmin hK⟩
  have hhi : qHi Ks θ = qf Ku θ := by
    rw [qHi_def]
    exact IsGreatest.csSup_eq ⟨⟨Ku, hKu, rfl⟩, by rintro _ ⟨K, hK, rfl⟩; exact hmax hK⟩
  refine ⟨⟨Kl, hKl, hlo.symm⟩, ⟨Ku, hKu, hhi.symm⟩, fun K hK => ?_⟩
  rw [hlo, hhi]
  exact ⟨hmin hK, hmax hK⟩

end Extremes

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-! ### The strategic risk as a function of the inverse cost -/

/-- `MSE_K(θ, b) = (θ − θ*)ᵀ Σ (θ − θ*) + (b + θᵀ K θ)² + σ²`, with the baseline
`(Σ, θ*, σ²)` of `D` held fixed and the inverse-cost matrix `K` varying. -/
def mseK (K : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) : ℝ :=
  qf D.Sig (θ - D.thetaStar) + (b + qf K θ) ^ 2 + D.sigmaSq

theorem mseK_def (K : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) :
    D.mseK K θ b = qf D.Sig (θ - D.thetaStar) + (b + qf K θ) ^ 2 + D.sigmaSq := (rfl)

/-- `MSE_K` at the nominal `K = D.K` is the strategic risk `D.mse`. -/
theorem mseK_self : D.mseK D.K = D.mse := by
  funext θ b
  rw [mseK_def, mse_def]

/-- For every inverse cost `K`, `OPT_K = min_{θ, b} MSE_K(θ, b) = σ²`, attained at
`(θ*, −θ*ᵀKθ*)` (Lemma A.1, cf. `lemA1_OPT_eq`). -/
theorem mseK_OPT_eq (K : Matrix ι ι ℝ) :
    sInf (Set.range fun p : (ι → ℝ) × ℝ => D.mseK K p.1 p.2) = D.sigmaSq := by
  apply IsLeast.csInf_eq
  refine ⟨⟨(D.thetaStar, -qf K D.thetaStar), ?_⟩, ?_⟩
  · dsimp only
    rw [mseK_def, sub_self, qf_zero_right]
    ring
  · rintro _ ⟨⟨θ, b⟩, rfl⟩
    dsimp only
    have := qf_nonneg D.Sig_posDef.posSemidef (θ - D.thetaStar)
    rw [mseK_def]
    nlinarith [sq_nonneg (b + qf K θ)]

/-- The worst-case excess strategic MSE `sup_{K ∈ 𝒦} {MSE_K(θ, b) − OPT}` of a fixed rule
`(θ, b)`, where `OPT = σ²` for every `K` (`mseK_OPT_eq`, Lemma A.1). -/
def worstExcess (Ks : Set (Matrix ι ι ℝ)) (θ : ι → ℝ) (b : ℝ) : ℝ :=
  sSup ((fun K => D.mseK K θ b - D.sigmaSq) '' Ks)

theorem worstExcess_def (Ks : Set (Matrix ι ι ℝ)) (θ : ι → ℝ) (b : ℝ) :
    D.worstExcess Ks θ b = sSup ((fun K => D.mseK K θ b - D.sigmaSq) '' Ks) := (rfl)

/-! ### Proposition 2 -/

/-- **Proposition 2** (worst-case error, Eq. (11)). Let `𝒦` be a nonempty compact set of
symmetric positive definite inverse-cost matrices and fix `(θ, b)`. Then
`sup_{K ∈ 𝒦} {MSE_K(θ, b) − OPT} = (θ − θ*)ᵀΣ(θ − θ*) + max {(b + q_lo(θ))², (b + q_hi(θ))²}`.
(Positive definiteness is not used in the proof.) -/
theorem prop2_worst_case {Ks : Set (Matrix ι ι ℝ)} (hne : Ks.Nonempty) (hc : IsCompact Ks)
    (_hpd : ∀ K ∈ Ks, K.PosDef) (θ : ι → ℝ) (b : ℝ) :
    D.worstExcess Ks θ b =
      qf D.Sig (θ - D.thetaStar) + max ((b + qLo Ks θ) ^ 2) ((b + qHi Ks θ) ^ 2) := by
  obtain ⟨⟨Kl, hKl, hlo⟩, ⟨Ku, hKu, hhi⟩, hall⟩ := exists_qLo_qHi hne hc θ
  have hval : ∀ K, D.mseK K θ b - D.sigmaSq = qf D.Sig (θ - D.thetaStar) + (b + qf K θ) ^ 2 := by
    intro K
    rw [mseK_def]
    ring
  rw [worstExcess_def]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · rcases le_total ((b + qLo Ks θ) ^ 2) ((b + qHi Ks θ) ^ 2) with h | h
    · exact ⟨Ku, hKu, by beta_reduce; rw [hval, hhi, max_eq_right h]⟩
    · exact ⟨Kl, hKl, by beta_reduce; rw [hval, hlo, max_eq_left h]⟩
  · rintro _ ⟨K, hK, rfl⟩
    dsimp only
    rw [hval]
    have := sq_le_max_of_mem_Icc b (hall K hK).1 (hall K hK).2
    linarith

/-- **Proposition 2** (intercept correction): under the hypotheses of Proposition 2 (`𝒦` a
nonempty compact set of symmetric positive definite inverse-cost matrices), for `θ = θ*` and
`b = −θ*ᵀK̂θ*`, `sup_{K ∈ 𝒦} {MSE_K(θ, b) − OPT} = sup_{K ∈ 𝒦} (θ*ᵀ(K − K̂)θ*)²`.
(The proof is a pointwise identity of the two families and does not use these hypotheses.) -/
theorem prop2_intercept_correction {Ks : Set (Matrix ι ι ℝ)} (_hne : Ks.Nonempty)
    (_hc : IsCompact Ks) (_hpd : ∀ K ∈ Ks, K.PosDef) (Khat : Matrix ι ι ℝ) :
    D.worstExcess Ks D.thetaStar (-qf Khat D.thetaStar) =
      sSup ((fun K => (qf (K - Khat) D.thetaStar) ^ 2) '' Ks) := by
  rw [worstExcess_def]
  congr 1
  apply Set.image_congr
  intro K _
  rw [mseK_def, sub_self, qf_zero_right, qf_matrix_sub]
  ring

/-- **Remark after Example 3** (best fixed intercept): under the hypotheses of Proposition 2,
for a fixed `θ` the intercept `b = −(q_lo(θ) + q_hi(θ))/2` (placing `−b` at the midpoint of
`[q_lo(θ), q_hi(θ)]`) minimises the worst-case excess risk, with residual squared shift
`(q_hi(θ) − q_lo(θ))²/4`. -/
theorem prop2_best_intercept {Ks : Set (Matrix ι ι ℝ)} (hne : Ks.Nonempty) (hc : IsCompact Ks)
    (hpd : ∀ K ∈ Ks, K.PosDef) (θ : ι → ℝ) :
    (∀ b : ℝ, D.worstExcess Ks θ (-(qLo Ks θ + qHi Ks θ) / 2) ≤ D.worstExcess Ks θ b) ∧
      D.worstExcess Ks θ (-(qLo Ks θ + qHi Ks θ) / 2) =
        qf D.Sig (θ - D.thetaStar) + (qHi Ks θ - qLo Ks θ) ^ 2 / 4 := by
  have hmid : max ((-(qLo Ks θ + qHi Ks θ) / 2 + qLo Ks θ) ^ 2)
      ((-(qLo Ks θ + qHi Ks θ) / 2 + qHi Ks θ) ^ 2) = (qHi Ks θ - qLo Ks θ) ^ 2 / 4 := by
    rw [show (-(qLo Ks θ + qHi Ks θ) / 2 + qLo Ks θ) ^ 2 = (qHi Ks θ - qLo Ks θ) ^ 2 / 4 by ring,
      show (-(qLo Ks θ + qHi Ks θ) / 2 + qHi Ks θ) ^ 2 = (qHi Ks θ - qLo Ks θ) ^ 2 / 4 by ring,
      max_self]
  refine ⟨fun b => ?_, ?_⟩
  · rw [D.prop2_worst_case hne hc hpd, D.prop2_worst_case hne hc hpd, hmid]
    have h1 := le_max_left ((b + qLo Ks θ) ^ 2) ((b + qHi Ks θ) ^ 2)
    have h2 := le_max_right ((b + qLo Ks θ) ^ 2) ((b + qHi Ks θ) ^ 2)
    nlinarith [sq_nonneg (2 * b + qLo Ks θ + qHi Ks θ)]
  · rw [D.prop2_worst_case hne hc hpd, hmid]

/-! ### Helpers for the examples -/

/-- The worst case over a parametrised family `{K(k) : k ∈ s}`. -/
theorem worstExcess_image (f : ℝ → Matrix ι ι ℝ) (s : Set ℝ) (θ : ι → ℝ) (b : ℝ) :
    D.worstExcess (f '' s) θ b = sSup ((fun k => D.mseK (f k) θ b - D.sigmaSq) '' s) := by
  rw [worstExcess_def, Set.image_image]

/-- Ordinary ridge is characterised by its normal equations `(Σ + λI) v = Σ θ*`. -/
theorem thetaOR_eq_of_normal {lam : ℝ} (hlam : 0 ≤ lam) {v : ι → ℝ}
    (h : (D.Sig + lam • 1) *ᵥ v = D.Sig *ᵥ D.thetaStar) : D.thetaOR lam = v := by
  have hpd : (D.Sig + lam • (1 : Matrix ι ι ℝ)).PosDef :=
    D.Sig_posDef.add_posSemidef (PosSemidef.one.smul hlam)
  have hu : IsUnit (D.Sig + lam • (1 : Matrix ι ι ℝ)).det := hpd.isUnit.map Matrix.detMonoidHom
  rw [thetaOR_def, ← h, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- Support-restricted ridge is characterised by its normal equations
`(Σ_SS + λI) η = Σ_Sy`. -/
theorem thetaORS_eq_of_normal (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) {η : S → ℝ}
    (h : (bSS D.Sig S + lam • 1) *ᵥ η = D.SigSy S) : D.thetaORS S lam = extend S η := by
  rw [thetaORS_def,
    ← D.eq_thetaORSS_of_normal S hlam (h.trans (D.bSS_Sig_mulVec_thetaLSS S).symm)]

end StratData

/-! ### Small explicit matrices -/

theorem qf_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ) :
    qf A v = A 0 0 * v 0 ^ 2 := by
  simp only [qf_def, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, mulVec,
      Finset.sum_singleton]
  ring

theorem qf_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    qf A v = v 0 * (A 0 0 * v 0 + A 0 1 * v 1) + v 1 * (A 1 0 * v 0 + A 1 1 * v 1) := by
  simp [qf_def, dotProduct, mulVec, Fin.sum_univ_two]

/-- A symmetric `2 × 2` matrix with positive leading entry and positive determinant is
positive definite. -/
theorem posDef_fin_two {a c d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - c ^ 2) :
    (!![a, c; c, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have key := qf_fin_two !![a, c; c, d] x
    simp only [qf_def] at key
    simp only [star_trivial, key]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    have e : a * (x 0 * (a * x 0 + c * x 1) + x 1 * (c * x 0 + d * x 1)) =
        (a * x 0 + c * x 1) ^ 2 + (a * d - c ^ 2) * x 1 ^ 2 := by ring
    have hpos : 0 < (a * x 0 + c * x 1) ^ 2 + (a * d - c ^ 2) * x 1 ^ 2 := by
      rcases hx' with h0 | h1
      · by_cases h1 : x 1 = 0
        · have : a * x 0 + c * x 1 ≠ 0 := by
            rw [h1, mul_zero, add_zero]
            exact mul_ne_zero ha.ne' h0
          positivity
        · have := pow_pos (lt_of_le_of_ne (sq_nonneg (x 1)) (pow_ne_zero 2 h1).symm) 1
          nlinarith [sq_nonneg (a * x 0 + c * x 1)]
      · have := lt_of_le_of_ne (sq_nonneg (x 1)) (pow_ne_zero 2 h1).symm
        nlinarith [sq_nonneg (a * x 0 + c * x 1)]
    rw [← e] at hpos
    exact pos_of_mul_pos_right hpos ha.le

/-! ### Example 3 (regularization alone) -/

/-- The data of Example 3: `d = 1`, `Σ = 1`, `θ* = 1`, nominal `K̂ = 3/2`, any `σ²`. -/
def ex3Data (s : ℝ) : StratData (Fin 1) where
  Sig := 1
  K := diagonal ![3 / 2]
  thetaStar := fun _ => 1
  sigmaSq := s
  Sig_posDef := PosDef.one
  K_posDef := posDef_diagonal_iff.mpr fun i => by fin_cases i; norm_num

/-- The inverse-cost family of Example 3, `𝒦 = [1/2, 5/2]`. -/
def ex3Set : Set (Matrix (Fin 1) (Fin 1) ℝ) := (fun k => diagonal ![k]) '' Set.Icc (1 / 2) (5 / 2)

theorem ex3Set_def :
    ex3Set = (fun k => diagonal ![k]) '' Set.Icc (1 / 2 : ℝ) (5 / 2) := (rfl)

/-- `𝒦 = [1/2, 5/2]` satisfies the hypotheses of Proposition 2. -/
theorem ex3Set_hyps :
    ex3Set.Nonempty ∧ IsCompact ex3Set ∧ ∀ K ∈ ex3Set, K.PosDef := by
  refine ⟨⟨_, 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩, isCompact_Icc.image (by fun_prop), ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact posDef_diagonal_iff.mpr fun i => by fin_cases i; simpa using by linarith [hk.1]

/-- **Example 3**, plug-in intercept correction `(θ, b) = (1, −3/2)`: worst-case excess
strategic MSE `sup_{K ∈ [1/2, 5/2]} (K − 3/2)² = 1`. -/
theorem example3_plugin (s : ℝ) :
    (ex3Data s).worstExcess ex3Set (ex3Data s).thetaStar
      (-qf (ex3Data s).K (ex3Data s).thetaStar) = 1 := by
  rw [ex3Set, StratData.worstExcess_image]
  apply IsGreatest.csSup_eq
  have hv : ∀ k : ℝ, (ex3Data s).mseK (diagonal ![k]) (ex3Data s).thetaStar
      (-qf (ex3Data s).K (ex3Data s).thetaStar) - (ex3Data s).sigmaSq = (k - 3 / 2) ^ 2 := by
    intro k
    simp only [StratData.mseK_def, sub_self, qf_zero_right, qf_fin_one, ex3Data]
    simp only [Fin.isValue, diagonal_apply_eq, cons_val_fin_one, one_pow, mul_one, zero_add,
        add_sub_cancel_right]
    ring
  refine ⟨⟨5 / 2, ⟨by norm_num, le_rfl⟩, by beta_reduce; rw [hv]; norm_num⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  beta_reduce
  rw [hv]
  nlinarith [hk.1, hk.2]

/-- **Example 3**, ordinary ridge with `λ = 1`: `θ^OR(1) = 1/2`. -/
theorem example3_thetaOR (s : ℝ) : (ex3Data s).thetaOR 1 = fun _ => 1 / 2 := by
  apply StratData.thetaOR_eq_of_normal _ zero_le_one
  funext i
  fin_cases i
  simp only [mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, ex3Data,
      one_smul, Fin.zero_eta, Matrix.add_apply, one_div, Finset.sum_singleton, one_apply_eq,
      mul_one]
  norm_num

/-- **Example 3**, ordinary ridge with `λ = 1` and `b = 0`: worst-case excess strategic MSE
`(1/2 − 1)² + sup_{K ∈ [1/2, 5/2]} (K (1/2)²)² = 41/64 < 1`. -/
theorem example3_ridge (s : ℝ) :
    (ex3Data s).worstExcess ex3Set ((ex3Data s).thetaOR 1) 0 = 41 / 64 ∧ (41 / 64 : ℝ) < 1 := by
  refine ⟨?_, by norm_num⟩
  rw [example3_thetaOR, ex3Set, StratData.worstExcess_image]
  apply IsGreatest.csSup_eq
  have hv : ∀ k : ℝ, (ex3Data s).mseK (diagonal ![k]) (fun _ => 1 / 2) 0 - (ex3Data s).sigmaSq =
      1 / 4 + (k / 4) ^ 2 := by
    intro k
    simp only [StratData.mseK_def, qf_fin_one, ex3Data]
    simp only [one_apply_eq, one_div, Fin.isValue, Pi.sub_apply, one_mul, diagonal_apply_eq,
        cons_val_fin_one, inv_pow, zero_add, add_sub_cancel_right]
    ring
  refine ⟨⟨5 / 2, ⟨by norm_num, le_rfl⟩, by beta_reduce; rw [hv]; norm_num⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  beta_reduce
  rw [hv]
  nlinarith [hk.1, hk.2]

/-! ### Example 4 (feature selection and regularization together) -/

/-- `Σ = [[1, 49/50], [49/50, 1]]`. -/
def ex4Sig : Matrix (Fin 2) (Fin 2) ℝ := !![1, 49 / 50; 49 / 50, 1]

theorem ex4Sig_def : ex4Sig = !![1, 49 / 50; 49 / 50, 1] := (rfl)

/-- `K(k) = diag(k, 1/2)`. -/
def ex4K (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![k, 0; 0, 1 / 2]

theorem ex4K_def (k : ℝ) : ex4K k = !![k, 0; 0, 1 / 2] := (rfl)

theorem ex4K_posDef {k : ℝ} (hk : 0 < k) : (ex4K k).PosDef :=
  posDef_fin_two hk (by nlinarith)

/-- The data of Example 4: `θ* = (1, 0)`, `Σ` as above, nominal `K̂ = K(3/2)`, any `σ²`. -/
def ex4Data (s : ℝ) : StratData (Fin 2) where
  Sig := ex4Sig
  K := ex4K (3 / 2)
  thetaStar := ![1, 0]
  sigmaSq := s
  Sig_posDef := posDef_fin_two one_pos (by norm_num)
  K_posDef := ex4K_posDef (by norm_num)

/-- The inverse-cost family of Example 4, `{K(k) : k ∈ [1/2, 5/2]}`. -/
def ex4Set : Set (Matrix (Fin 2) (Fin 2) ℝ) := ex4K '' Set.Icc (1 / 2) (5 / 2)

theorem ex4Set_def : ex4Set = ex4K '' Set.Icc (1 / 2 : ℝ) (5 / 2) := (rfl)

/-- `{K(k) : k ∈ [1/2, 5/2]}` satisfies the hypotheses of Proposition 2. -/
theorem ex4Set_hyps :
    ex4Set.Nonempty ∧ IsCompact ex4Set ∧ ∀ K ∈ ex4Set, K.PosDef := by
  refine ⟨⟨_, 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩, isCompact_Icc.image ?_, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp only [ex4K, Fin.mk_one, Fin.isValue, Fin.zero_eta] <;>
      fun_prop
  · rintro _ ⟨k, hk, rfl⟩
    exact ex4K_posDef (by linarith [hk.1])

/-- The excess risk `MSE_{K(k)}(θ, b) − σ²` in Example 4, in coordinates. -/
theorem ex4_excess (s k : ℝ) (θ : Fin 2 → ℝ) (b : ℝ) :
    (ex4Data s).mseK (ex4K k) θ b - (ex4Data s).sigmaSq =
      (θ 0 - 1) ^ 2 + 2 * (49 / 50) * (θ 0 - 1) * θ 1 + θ 1 ^ 2 +
        (b + k * θ 0 ^ 2 + θ 1 ^ 2 / 2) ^ 2 := by
  simp only [StratData.mseK_def, qf_fin_two, ex4Data, ex4Sig, ex4K]
  simp only [Fin.isValue, Pi.sub_apply, cons_val_zero, of_apply, cons_val', cons_val_fin_one,
      one_mul, cons_val_one, sub_zero, one_div, zero_mul, add_zero, zero_add, add_sub_cancel_right]
  ring

/-- **Example 4**, plug-in intercept correction with slope `θ*`: worst case `1`. -/
theorem example4_plugin (s : ℝ) :
    (ex4Data s).worstExcess ex4Set (ex4Data s).thetaStar
      (-qf (ex4Data s).K (ex4Data s).thetaStar) = 1 := by
  rw [ex4Set, StratData.worstExcess_image]
  apply IsGreatest.csSup_eq
  have hb : qf (ex4Data s).K (ex4Data s).thetaStar = 3 / 2 := by
    simp [qf_fin_two, ex4Data, ex4K]
  have hv : ∀ k : ℝ, (ex4Data s).mseK (ex4K k) (ex4Data s).thetaStar
      (-qf (ex4Data s).K (ex4Data s).thetaStar) - (ex4Data s).sigmaSq = (k - 3 / 2) ^ 2 := by
    intro k
    rw [ex4_excess, hb]
    simp only [ex4Data, Fin.isValue, cons_val_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, cons_val_one, cons_val_fin_one, add_zero, one_pow,
        mul_one, zero_div, zero_add]
    ring
  refine ⟨⟨5 / 2, ⟨by norm_num, le_rfl⟩, by beta_reduce; rw [hv]; norm_num⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  beta_reduce
  rw [hv]
  nlinarith [hk.1, hk.2]

/-- **Example 4**, full-support ridge with `λ = 1`:
`θ^OR([2], 1) = (Σ + I)⁻¹ Σ θ* = (2599/7599, 2450/7599)`. -/
theorem example4_thetaOR (s : ℝ) :
    (ex4Data s).thetaORS Finset.univ 1 = ![2599 / 7599, 2450 / 7599] ∧
      (ex4Data s).thetaOR 1 = ![2599 / 7599, 2450 / 7599] := by
  have h : (ex4Data s).thetaOR 1 = ![2599 / 7599, 2450 / 7599] := by
    apply StratData.thetaOR_eq_of_normal _ zero_le_one
    funext i
    fin_cases i
    · simp only [mulVec, dotProduct, ex4Data, ex4Sig, one_smul, Fin.zero_eta, Fin.isValue,
        Matrix.add_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.sum_univ_two, one_apply_eq, cons_val_one, ne_eq, zero_ne_one,
        not_false_eq_true, one_apply_ne, add_zero, mul_one, mul_zero]
      norm_num
    · simp only [mulVec, dotProduct, ex4Data, ex4Sig, one_smul, Fin.mk_one, Fin.isValue,
        Matrix.add_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.sum_univ_two, cons_val_zero, ne_eq, one_ne_zero, not_false_eq_true,
        one_apply_ne, add_zero, one_apply_eq, mul_one, mul_zero]
      norm_num
  exact ⟨by rw [StratData.corA1_thetaORS_univ _ zero_le_one, h], h⟩

/-- The exact worst-case excess risk of `θ^OR([2], 1)` in Example 4 (attained at `k = 5/2`). -/
def ex4RidgeWorst : ℝ := 355254714887225 / 1481983130013156

/-- **Example 4**, full-support ridge with `λ = 1`: the worst case over `k ∈ [1/2, 5/2]` is
attained at `k = 5/2` and equals `355254714887225/1481983130013156 ≈ 0.240`. -/
theorem example4_ridge (s : ℝ) :
    (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaORS Finset.univ 1) 0 = ex4RidgeWorst ∧
      (ex4Data s).mseK (ex4K (5 / 2)) ((ex4Data s).thetaORS Finset.univ 1) 0 -
        (ex4Data s).sigmaSq = ex4RidgeWorst ∧
      |ex4RidgeWorst - 0.240| < 0.0005 := by
  rw [(example4_thetaOR s).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [ex4Set, StratData.worstExcess_image]
    apply IsGreatest.csSup_eq
    refine ⟨⟨5 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
    · beta_reduce
      rw [ex4_excess]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, cons_val_one,
          cons_val_fin_one, zero_add, ex4RidgeWorst]
      norm_num
    · rintro _ ⟨k, hk, rfl⟩
      beta_reduce
      rw [ex4_excess]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, cons_val_one,
          cons_val_fin_one, zero_add, ex4RidgeWorst]
      nlinarith [hk.1, hk.2]
  · rw [ex4_excess]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, cons_val_one,
        cons_val_fin_one, zero_add, ex4RidgeWorst]
    norm_num
  · rw [ex4RidgeWorst, abs_lt]
    constructor <;> norm_num

/-- **Example 4**, support-restricted ridge on `S = {2}` with `λ = 1/4`:
`θ^OR({2}, 1/4) = (0, 98/125)`. -/
theorem example4_thetaORS_two (s : ℝ) :
    (ex4Data s).thetaORS {1} (1 / 4) = ![0, 98 / 125] := by
  rw [StratData.thetaORS_eq_of_normal (η := fun _ => 98 / 125) _ _ (by norm_num)]
  · funext i
    fin_cases i
    · exact extend_apply_not_mem _ _ (by decide)
    · exact extend_apply_mem _ _ (by simp)
  · funext i
    obtain ⟨i, hi⟩ := i
    rw [Finset.mem_singleton] at hi
    subst hi
    norm_num [mulVec, dotProduct, bSS_apply, StratData.SigSy_def, vS_apply, ex4Data, ex4Sig,
      Matrix.one_apply, Subsingleton.elim (⟨1, hi⟩ : ↥({1} : Finset (Fin 2))) default]

/-- **Example 4**, support-restricted least squares on `S = {2}`:
`θ^LS({2}) = (0, 49/50)`. -/
theorem example4_thetaLS_two (s : ℝ) : (ex4Data s).thetaLS {1} = ![0, 49 / 50] := by
  rw [← StratData.corA1_thetaORS_zero,
    StratData.thetaORS_eq_of_normal (η := fun _ => 49 / 50) _ _ le_rfl]
  · funext i
    fin_cases i
    · exact extend_apply_not_mem _ _ (by decide)
    · exact extend_apply_mem _ _ (by simp)
  · funext i
    obtain ⟨i, hi⟩ := i
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [mulVec, dotProduct, bSS_apply, StratData.SigSy_def, vS_apply, ex4Data, ex4Sig]

/-- **Example 4**, support-restricted ridge `θ^OR({2}, 1/4)`: the strategic shift does not
depend on `k`, and the worst-case excess risk is
`1 − 2(49/50)(98/125) + (98/125)² + ((1/2)(98/125)²)² ≈ 0.172`. -/
theorem example4_selected_ridge (s : ℝ) :
    (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaORS {1} (1 / 4)) 0 =
        1 - 2 * (49 / 50) * (98 / 125) + (98 / 125) ^ 2 + ((1 / 2) * (98 / 125) ^ 2) ^ 2 ∧
      |(1 - 2 * (49 / 50) * (98 / 125) + (98 / 125) ^ 2 + ((1 / 2) * (98 / 125) ^ 2) ^ 2 : ℝ) -
        0.172| < 0.0005 := by
  rw [example4_thetaORS_two]
  refine ⟨?_, by rw [abs_lt]; constructor <;> norm_num⟩
  rw [ex4Set, StratData.worstExcess_image]
  apply IsGreatest.csSup_eq
  refine ⟨⟨5 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
  · beta_reduce
    rw [ex4_excess]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, zero_sub, even_two,
        Even.neg_pow, one_pow, mul_neg, mul_one, cons_val_one, cons_val_fin_one, neg_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_div]
    norm_num
  · rintro _ ⟨k, hk, rfl⟩
    beta_reduce
    rw [ex4_excess]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, zero_sub, even_two,
        Even.neg_pow, one_pow, mul_neg, mul_one, cons_val_one, cons_val_fin_one, neg_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_div]
    norm_num

/-- **Example 4**, support-restricted least squares `θ^LS({2}) = (0, 49/50)`: worst-case excess
risk `1 − (49/50)² + ((1/2)(49/50)²)² ≈ 0.270`. -/
theorem example4_selected_ls (s : ℝ) :
    (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaLS {1}) 0 =
        1 - (49 / 50) ^ 2 + ((1 / 2) * (49 / 50) ^ 2) ^ 2 ∧
      |(1 - (49 / 50) ^ 2 + ((1 / 2) * (49 / 50) ^ 2) ^ 2 : ℝ) - 0.270| < 0.0005 := by
  rw [example4_thetaLS_two]
  refine ⟨?_, by rw [abs_lt]; constructor <;> norm_num⟩
  rw [ex4Set, StratData.worstExcess_image]
  apply IsGreatest.csSup_eq
  refine ⟨⟨5 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
  · beta_reduce
    rw [ex4_excess]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, zero_sub, even_two,
        Even.neg_pow, one_pow, mul_neg, mul_one, cons_val_one, cons_val_fin_one, neg_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_div]
    norm_num
  · rintro _ ⟨k, hk, rfl⟩
    beta_reduce
    rw [ex4_excess]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, zero_sub, even_two,
        Even.neg_pow, one_pow, mul_neg, mul_one, cons_val_one, cons_val_fin_one, neg_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, one_div]
    norm_num

/-- **Example 4**, comparison: selected ridge `θ^OR({2}, 1/4)` (`≈ 0.172`) beats full-support
ridge `θ^OR([2], 1)` (`≈ 0.240`), which beats plug-in intercept correction (`1`); selected
least squares `θ^LS({2})` (`≈ 0.270`) is worse than selected ridge. -/
theorem example4_comparison (s : ℝ) :
    (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaORS {1} (1 / 4)) 0 <
        (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaORS Finset.univ 1) 0 ∧
      (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaORS Finset.univ 1) 0 <
        (ex4Data s).worstExcess ex4Set (ex4Data s).thetaStar
          (-qf (ex4Data s).K (ex4Data s).thetaStar) ∧
      (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaORS {1} (1 / 4)) 0 <
        (ex4Data s).worstExcess ex4Set ((ex4Data s).thetaLS {1}) 0 := by
  rw [(example4_selected_ridge s).1, (example4_ridge s).1, example4_plugin,
    (example4_selected_ls s).1, ex4RidgeWorst]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2606_18867
