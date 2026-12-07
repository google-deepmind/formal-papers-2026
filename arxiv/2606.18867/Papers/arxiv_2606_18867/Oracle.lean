/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Estimators
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The zero-intercept oracles (Lemma A.1, Lemma B.2, Proposition B.3)

* the strategic burden objective `η ↦ (η − θ^LS_S)ᵀ Σ_SS (η − θ^LS_S) + (ηᵀ K_SS η)²` and
  `Γ(S)` (18), its unique minimiser `η*_S` (the support-restricted zero-intercept oracle), and
  the generalised-ridge characterisation of Lemma B.2;
* `OPT~(S) = σ² + L_pred(S) + Γ(S)` and its attainment at `(η*_S, 0_R)`;
* Lemma A.1 (`OPT = σ²`, attained at `(θ*, −θ*ᵀ H⁻¹ θ*)`) and Proposition B.3 (the oracle over
  `ℝᵈ` and its fixed-point characterisation (20));
* `min_{λ ≥ 0} Φ(S, λ)`, written `ridgeMin S`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

/-! ### Generic facts about the objective `η ↦ (η − t)ᵀ A (η − t) + (ηᵀ K η)²` -/

section GenericObj

variable {n : Type*} [Fintype n]

/-- An elementary first-order fact: if `s c + s² α + s³ β + s⁴ γ ≥ 0` for all `s > 0`, then
`c ≥ 0`. -/
theorem coef_nonneg_of_poly_nonneg {c α β γ : ℝ}
    (h : ∀ s : ℝ, 0 < s → 0 ≤ s * c + s ^ 2 * α + s ^ 3 * β + s ^ 4 * γ) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  set M := |α| + |β| + |γ| + 1 with hMdef
  have hM : 0 < M := by positivity
  set s := min 1 (-c / (2 * M)) with hsdef
  have hs0 : 0 < s := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s * M ≤ -c / 2 := by
    have h' := min_le_right 1 (-c / (2 * M))
    rw [← hsdef, le_div_iff₀ (by positivity)] at h'
    linarith
  have h1 := h s hs0
  have hs2' : s ^ 2 ≤ s := by nlinarith
  have hs3' : s ^ 3 ≤ s ^ 2 := by nlinarith
  have hs4' : s ^ 4 ≤ s ^ 2 := by nlinarith
  have ha : s ^ 2 * α ≤ s ^ 2 * |α| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hb : s ^ 3 * β ≤ s ^ 2 * |β| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hs3' (abs_nonneg _))
  have hg : s ^ 4 * γ ≤ s ^ 2 * |γ| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hs4' (abs_nonneg _))
  have hm := mul_le_mul_of_nonneg_left hs2 hs0.le
  nlinarith

/-- If a quartic polynomial without constant term is nonnegative on `ℝ`, its linear
coefficient vanishes. -/
theorem coef_eq_zero_of_poly_nonneg {c α β γ : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s * c + s ^ 2 * α + s ^ 3 * β + s ^ 4 * γ) : c = 0 := by
  have h1 : 0 ≤ c := coef_nonneg_of_poly_nonneg (fun s _ => h s)
  have h2 : 0 ≤ -c := coef_nonneg_of_poly_nonneg (β := -β) (α := α) (γ := γ) (fun s _ => by
    have := h (-s)
    nlinarith)
  linarith

/-- Continuity of a quadratic form. -/
theorem continuous_qf (A : Matrix n n ℝ) : Continuous (qf A) := by
  have : qf A = fun x => x ⬝ᵥ (A *ᵥ x) := funext (qf_def A)
  rw [this]
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-- Coercivity of a positive definite quadratic form for the sup norm. -/
theorem qf_coercive {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ x : n → ℝ, c * ‖x‖ ^ 2 ≤ qf A x := by
  have hsph : ∀ x : n → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : n → ℝ) 1 := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx]
  rcases (Metric.sphere (0 : n → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      have := hsph x hx
      rw [he] at this
      exact this
    subst hx
    simp [qf_zero_right]
  · obtain ⟨x0, hx0, hmin⟩ :=
      (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn hne (continuous_qf A).continuousOn
    have hx0ne : x0 ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx0
      exact zero_ne_one hx0
    refine ⟨qf A x0, qf_pos hA hx0ne, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [qf_zero_right]
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h1 := isMinOn_iff.mp hmin _ (hsph x hx)
    rw [qf_smul] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    calc qf A x0 * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * qf A x * ‖x‖ ^ 2 := h2
      _ = qf A x := by field_simp

/-- Existence of a minimiser of `η ↦ (η − t)ᵀ A (η − t) + (ηᵀ K η)²` for `A ≻ 0`. -/
theorem exists_min_obj {A : Matrix n n ℝ} (hA : A.PosDef) (K : Matrix n n ℝ) (t : n → ℝ) :
    ∃ η : n → ℝ, ∀ ζ, qf A (η - t) + (qf K η) ^ 2 ≤ qf A (ζ - t) + (qf K ζ) ^ 2 := by
  obtain ⟨c, hc, hcoer⟩ := qf_coercive hA
  set f : (n → ℝ) → ℝ := fun ζ => qf A (ζ - t) + (qf K ζ) ^ 2 with hf
  have hcont : Continuous f :=
    ((continuous_qf A).comp (continuous_id.sub continuous_const)).add
      ((continuous_qf K).pow 2)
  have hf0 : ∀ ζ, qf A (ζ - t) ≤ f ζ := fun ζ => by
    simp only [hf]
    nlinarith [sq_nonneg (qf K ζ)]
  have hfnn : ∀ ζ, 0 ≤ f ζ := fun ζ => (qf_nonneg hA.posSemidef _).trans (hf0 ζ)
  set r := f t / c + 1 with hr
  have hr1 : 1 ≤ r := by have := div_nonneg (hfnn t) hc.le; linarith
  obtain ⟨η, -, hmin⟩ := (isCompact_closedBall t r).exists_isMinOn
    ⟨t, Metric.mem_closedBall_self (by linarith)⟩ hcont.continuousOn
  refine ⟨η, fun ζ => ?_⟩
  change f η ≤ f ζ
  by_cases hζ : ζ ∈ Metric.closedBall t r
  · exact isMinOn_iff.mp hmin ζ hζ
  · have h1 : f η ≤ f t := isMinOn_iff.mp hmin t (Metric.mem_closedBall_self (by linarith))
    have hrz : r < ‖ζ - t‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hζ
      exact hζ
    have h2 := hcoer (ζ - t)
    have h3 := hf0 ζ
    have h4 : r ≤ r ^ 2 := by nlinarith
    have h5 : r ^ 2 < ‖ζ - t‖ ^ 2 := by
      have := norm_nonneg (ζ - t)
      nlinarith
    have h6 : c * r = f t + c := by rw [hr]; field_simp
    nlinarith

/-- Exact expansion of the objective around `η`. -/
theorem obj_add {A K : Matrix n n ℝ} (hA : A.IsSymm) (hK : K.IsSymm) (t η v : n → ℝ) :
    qf A (η + v - t) + (qf K (η + v)) ^ 2 = qf A (η - t) + (qf K η) ^ 2 +
      2 * (v ⬝ᵥ (A *ᵥ (η - t) + (2 * qf K η) • (K *ᵥ η))) + qf A v +
        2 * qf K η * qf K v + (2 * (η ⬝ᵥ (K *ᵥ v)) + qf K v) ^ 2 := by
  have e : η + v - t = (η - t) + v := by abel
  rw [e, qf_add hA, qf_add hK, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_comm hA (η - t) v, dotProduct_mulVec_comm hK η v]
  ring

/-- A stationary point is a global minimiser, with quadratic growth `(ζ − η)ᵀ A (ζ − η)`. -/
theorem obj_stat_le {A K : Matrix n n ℝ} (hA : A.PosDef) (hK : K.PosDef) (t η : n → ℝ)
    (hs : A *ᵥ (η - t) + (2 * qf K η) • (K *ᵥ η) = 0) (ζ : n → ℝ) :
    qf A (η - t) + (qf K η) ^ 2 + qf A (ζ - η) ≤ qf A (ζ - t) + (qf K ζ) ^ 2 := by
  have h := obj_add (posDef_isSymm hA) (posDef_isSymm hK) t η (ζ - η)
  rw [add_sub_cancel, hs, dotProduct_zero] at h
  rw [h]
  have h1 := qf_nonneg hK.posSemidef η
  have h2 := qf_nonneg hK.posSemidef (ζ - η)
  nlinarith [sq_nonneg (2 * (η ⬝ᵥ (K *ᵥ (ζ - η))) + qf K (ζ - η)), mul_nonneg h1 h2]

/-- First-order condition at a global minimiser. -/
theorem obj_foc {A K : Matrix n n ℝ} (hA : A.IsSymm) (hK : K.IsSymm) (t η : n → ℝ)
    (h : ∀ ζ, qf A (η - t) + (qf K η) ^ 2 ≤ qf A (ζ - t) + (qf K ζ) ^ 2) :
    A *ᵥ (η - t) + (2 * qf K η) • (K *ᵥ η) = 0 := by
  set w := A *ᵥ (η - t) + (2 * qf K η) • (K *ᵥ η) with hw
  have key : ∀ v, v ⬝ᵥ w = 0 := by
    intro v
    have : 2 * (v ⬝ᵥ w) = 0 := by
      apply coef_eq_zero_of_poly_nonneg
        (α := qf A v + 2 * qf K η * qf K v + 4 * (η ⬝ᵥ (K *ᵥ v)) ^ 2)
        (β := 4 * (η ⬝ᵥ (K *ᵥ v)) * qf K v) (γ := (qf K v) ^ 2)
      intro s
      have hs := h (η + s • v)
      rw [obj_add hA hK, ← hw, qf_smul, qf_smul, mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul] at hs
      nlinarith [hs]
    linarith
  exact dotProduct_self_eq_zero.mp (key w)

/-- The two forms of the stationarity equation. -/
theorem stat_iff (A K : Matrix n n ℝ) (t η : n → ℝ) (c : ℝ) :
    A *ᵥ (η - t) + c • (K *ᵥ η) = 0 ↔ (A + c • K) *ᵥ η = A *ᵥ t := by
  rw [add_mulVec, smul_mulVec, mulVec_sub, sub_add_eq_add_sub, sub_eq_zero]

end GenericObj

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- The objective in the definition (18) of the strategic burden `Γ(S)`. -/
def gammaObj (S : Finset ι) (η : S → ℝ) : ℝ :=
  qf (bSS D.Sig S) (η - D.thetaLSS S) + (qf (bSS D.K S) η) ^ 2

theorem gammaObj_def (S : Finset ι) (η : S → ℝ) :
    D.gammaObj S η = qf (bSS D.Sig S) (η - D.thetaLSS S) + (qf (bSS D.K S) η) ^ 2 := (rfl)

/-- The support-restricted strategic burden `Γ(S)` (18). -/
def Gamma (S : Finset ι) : ℝ := sInf (Set.range (D.gammaObj S))

theorem Gamma_def (S : Finset ι) : D.Gamma S = sInf (Set.range (D.gammaObj S)) := (rfl)

/-- Existence of a minimiser of the strategic-burden objective. -/
theorem exists_forall_gammaObj_le (S : Finset ι) :
    ∃ η : S → ℝ, ∀ ζ, D.gammaObj S η ≤ D.gammaObj S ζ := by
  simp only [gammaObj_def]
  exact exists_min_obj (bSS_posDef D.Sig_posDef S) _ _

/-- The support-restricted zero-intercept oracle `η*_S`, the minimiser in (18). -/
def oracleS (S : Finset ι) : S → ℝ := Classical.choose (D.exists_forall_gammaObj_le S)

theorem gammaObj_oracleS_le (S : Finset ι) (ζ : S → ℝ) :
    D.gammaObj S (D.oracleS S) ≤ D.gammaObj S ζ :=
  Classical.choose_spec (D.exists_forall_gammaObj_le S) ζ

theorem Gamma_eq (S : Finset ι) : D.Gamma S = D.gammaObj S (D.oracleS S) := by
  rw [Gamma_def]
  exact IsLeast.csInf_eq ⟨⟨_, rfl⟩, by rintro _ ⟨ζ, rfl⟩; exact D.gammaObj_oracleS_le S ζ⟩

/-- The first-order condition satisfied by any minimiser of the strategic-burden objective. -/
theorem gammaObj_foc (S : Finset ι) {η : S → ℝ} (h : ∀ ζ, D.gammaObj S η ≤ D.gammaObj S ζ) :
    bSS D.Sig S *ᵥ (η - D.thetaLSS S) + (2 * qf (bSS D.K S) η) • (bSS D.K S *ᵥ η) = 0 := by
  simp only [gammaObj_def] at h
  exact obj_foc (bSS_isSymm D.Sig_isSymm S) (bSS_isSymm D.K_isSymm S) _ _ h

/-- A stationary point of the strategic-burden objective has quadratic growth. -/
theorem gammaObj_stat_le (S : Finset ι) {η : S → ℝ}
    (hs : bSS D.Sig S *ᵥ (η - D.thetaLSS S) + (2 * qf (bSS D.K S) η) • (bSS D.K S *ᵥ η) = 0)
    (ζ : S → ℝ) : D.gammaObj S η + qf (bSS D.Sig S) (ζ - η) ≤ D.gammaObj S ζ := by
  simp only [gammaObj_def]
  exact obj_stat_le (bSS_posDef D.Sig_posDef S) (bSS_posDef D.K_posDef S) _ _ hs ζ

/-- **Lemma B.2**, uniqueness: the minimiser `η*_S` is unique. -/
theorem lemB2_oracleS_unique (S : Finset ι) {η : S → ℝ}
    (h : ∀ ζ, D.gammaObj S η ≤ D.gammaObj S ζ) : η = D.oracleS S := by
  have hs := D.gammaObj_foc S (D.gammaObj_oracleS_le S)
  have h1 := D.gammaObj_stat_le S hs η
  have h2 := h (D.oracleS S)
  have h3 : qf (bSS D.Sig S) (η - D.oracleS S) = 0 :=
    le_antisymm (by linarith) (qf_nonneg (bSS_posDef D.Sig_posDef S).posSemidef _)
  rwa [qf_eq_zero_iff (bSS_posDef D.Sig_posDef S), sub_eq_zero] at h3

/-- The endogenous regularisation level `α_S = 2 η*_Sᵀ K_SS η*_S` of Lemma B.2. -/
def alphaS (S : Finset ι) : ℝ := 2 * qf (bSS D.K S) (D.oracleS S)

theorem alphaS_def (S : Finset ι) : D.alphaS S = 2 * qf (bSS D.K S) (D.oracleS S) := (rfl)

theorem alphaS_nonneg (S : Finset ι) : 0 ≤ D.alphaS S := by
  rw [alphaS]
  have := qf_nonneg (bSS_posDef D.K_posDef S).posSemidef (D.oracleS S)
  linarith

/-- **Lemma B.2** (the support-restricted oracle is a generalised ridge):
`(Σ_SS + α_S K_SS) η*_S = Σ_SS θ^LS_S(S)`. -/
theorem lemB2_oracle_gr (S : Finset ι) :
    (bSS D.Sig S + D.alphaS S • bSS D.K S) *ᵥ D.oracleS S = bSS D.Sig S *ᵥ D.thetaLSS S := by
  rw [alphaS_def, ← stat_iff]
  exact D.gammaObj_foc S (D.gammaObj_oracleS_le S)

/-- **Lemma B.2**, equivalent form: `η*_S = (Σ_SS + α_S K_SS)⁻¹ Σ_SS θ^LS_S(S)`. -/
theorem lemB2_oracle_gr_inv (S : Finset ι) :
    D.oracleS S = (bSS D.Sig S + D.alphaS S • bSS D.K S)⁻¹ *ᵥ (bSS D.Sig S *ᵥ D.thetaLSS S) := by
  have hpd : (bSS D.Sig S + D.alphaS S • bSS D.K S).PosDef :=
    (bSS_posDef D.Sig_posDef S).add_posSemidef
      ((bSS_posDef D.K_posDef S).posSemidef.smul (D.alphaS_nonneg S))
  have hu : IsUnit (bSS D.Sig S + D.alphaS S • bSS D.K S).det :=
    hpd.isUnit.map Matrix.detMonoidHom
  rw [← D.lemB2_oracle_gr S, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- Conversely, any solution of the stationarity equation is the oracle (convexity). -/
theorem eq_oracleS_of_stationary (S : Finset ι) {η : S → ℝ}
    (h : (bSS D.Sig S + (2 * qf (bSS D.K S) η) • bSS D.K S) *ᵥ η =
      bSS D.Sig S *ᵥ D.thetaLSS S) : η = D.oracleS S := by
  rw [← stat_iff] at h
  refine D.lemB2_oracleS_unique S fun ζ => ?_
  have := D.gammaObj_stat_le S h ζ
  have := qf_nonneg (bSS_posDef D.Sig_posDef S).posSemidef (ζ - η)
  linarith

/-- The zero-intercept strategic risk on `Θ(S)`:
`MSE_strat((η, 0_R)) = σ² + L_pred(S) + (η − θ^LS_S)ᵀ Σ_SS (η − θ^LS_S) + (ηᵀ K_SS η)²`. -/
theorem mse0_extend (S : Finset ι) (η : S → ℝ) :
    D.mse0 (extend S η) = D.sigmaSq + D.Lpred S + D.gammaObj S η := by
  rw [mse0_def, D.lemB1_support_pythagorean, D.qf_K_extend, gammaObj]
  ring

/-- `MSE_strat((η*_S, 0_R), 0)` is the least value of `MSE_strat(·, 0)` on `Θ(S)`. -/
theorem isLeast_mse0_Theta (S : Finset ι) :
    IsLeast (D.mse0 '' Theta S) (D.mse0 (extend S (D.oracleS S))) := by
  refine ⟨⟨_, extend_mem_Theta _ _, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  rw [← extend_vS_of_mem_Theta hθ, mse0_extend, mse0_extend]
  have := D.gammaObj_oracleS_le S (vS S θ)
  linarith

/-- `OPT~(S) = σ² + L_pred(S) + Γ(S)` (proof of Proposition B.2). -/
theorem OPTtS_eq (S : Finset ι) : D.OPTtS S = D.sigmaSq + D.Lpred S + D.Gamma S := by
  rw [OPTtS_def, (D.isLeast_mse0_Theta S).csInf_eq, mse0_extend, Gamma_eq]

/-- `OPT~(S)` is attained at `(η*_S, 0_R)`. -/
theorem mse0_extend_oracleS (S : Finset ι) :
    D.mse0 (extend S (D.oracleS S)) = D.OPTtS S := by
  rw [mse0_extend, OPTtS_eq, Gamma_eq]

theorem OPTtS_le (S : Finset ι) {θ : ι → ℝ} (hθ : θ ∈ Theta S) : D.OPTtS S ≤ D.mse0 θ := by
  rw [OPTtS_def, (D.isLeast_mse0_Theta S).csInf_eq]
  exact (D.isLeast_mse0_Theta S).2 ⟨θ, hθ, rfl⟩

theorem OPTt_eq_OPTtS_univ : D.OPTt = D.OPTtS Finset.univ := by
  rw [OPTt_def, OPTtS_def, Theta_univ, Set.image_univ]

theorem OPTt_le (θ : ι → ℝ) : D.OPTt ≤ D.mse0 θ := by
  rw [OPTt_eq_OPTtS_univ]
  exact D.OPTtS_le _ (by rw [Theta_univ]; trivial)

/-- `OPT~(S)` is monotonically decreasing as the support grows (proof sketch of Theorem 1). -/
theorem OPTtS_anti {S T : Finset ι} (h : S ⊆ T) : D.OPTtS T ≤ D.OPTtS S := by
  rw [← D.mse0_extend_oracleS S]
  exact D.OPTtS_le T (mem_Theta.mpr fun i hi => extend_apply_not_mem S _ fun hS => hi (h hS))

theorem OPTt_le_OPTtS (S : Finset ι) : D.OPTt ≤ D.OPTtS S := by
  rw [← mse0_extend_oracleS]
  exact D.OPTt_le _

theorem Lpred_univ : D.Lpred Finset.univ = 0 := by
  rw [Lpred_def, vR_univ, qf_zero_right]

theorem extend_thetaLSS_univ : extend Finset.univ (D.thetaLSS Finset.univ) = D.thetaStar := by
  rw [thetaLSS_eq, vR_univ, mulVec_zero, mulVec_zero, add_zero,
    extend_vS_of_mem_Theta (by rw [Theta_univ]; trivial)]

/-! ### Lemma A.1 -/

/-- **Lemma A.1** (strategic optimum characterisation): `(θ*, −θ*ᵀ H⁻¹ θ*)` attains `OPT`. -/
theorem lemA1_isMinOn :
    IsMinOn (fun p : (ι → ℝ) × ℝ => D.mse p.1 p.2) Set.univ
      (D.thetaStar, -qf D.K D.thetaStar) := by
  rintro ⟨θ, b⟩ -
  change D.mse D.thetaStar (-qf D.K D.thetaStar) ≤ D.mse θ b
  have : D.mse D.thetaStar (-qf D.K D.thetaStar) = D.sigmaSq := by
    rw [mse_def, sub_self, qf_zero_right]
    ring
  rw [this]
  exact D.sigmaSq_le_mse θ b

/-- **Lemma A.1**: `OPT = σ²`. -/
theorem lemA1_OPT_eq : D.OPT = D.sigmaSq := by
  have h0 : D.mse D.thetaStar (-qf D.K D.thetaStar) = D.sigmaSq := by
    rw [mse_def, sub_self, qf_zero_right]
    ring
  rw [OPT_def]
  refine IsLeast.csInf_eq ⟨⟨(D.thetaStar, -qf D.K D.thetaStar), h0⟩, ?_⟩
  rintro _ ⟨⟨θ, b⟩, rfl⟩
  exact D.sigmaSq_le_mse θ b

/-! ### Proposition B.3 -/

/-- The zero-intercept oracle `θ^{OPT~}` over `ℝᵈ`. -/
def thetaOPTt : ι → ℝ := extend Finset.univ (D.oracleS Finset.univ)

theorem thetaOPTt_def : D.thetaOPTt = extend Finset.univ (D.oracleS Finset.univ) := (rfl)

/-- The endogenous ridge level `λ^{OPT~} = 2 θ^{OPT~ᵀ} H⁻¹ θ^{OPT~}`. -/
def lamOPTt : ℝ := 2 * qf D.K D.thetaOPTt

theorem lamOPTt_def : D.lamOPTt = 2 * qf D.K D.thetaOPTt := (rfl)

omit [DecidableEq ι] in
theorem mem_Theta_univ (θ : ι → ℝ) : θ ∈ Theta (Finset.univ : Finset ι) := by
  rw [Theta_univ]
  trivial

/-- Over `ℝᵈ`, `MSE_strat(θ, 0) = σ² + Γ`-objective at `θ_S` with `S = [d]`. -/
theorem mse0_eq_gammaObj_univ (θ : ι → ℝ) :
    D.mse0 θ = D.sigmaSq + D.gammaObj Finset.univ (vS Finset.univ θ) := by
  conv_lhs => rw [← extend_vS_of_mem_Theta (mem_Theta_univ θ)]
  rw [mse0_extend, Lpred_univ, add_zero]

/-- The `ι`-indexed stationarity vector, restricted to `S = [d]`. -/
theorem vS_univ_stat (θ : ι → ℝ) :
    vS Finset.univ (D.Sig *ᵥ (θ - D.thetaStar) + (2 * qf D.K θ) • (D.K *ᵥ θ)) =
      bSS D.Sig Finset.univ *ᵥ (vS Finset.univ θ - D.thetaLSS Finset.univ) +
        (2 * qf (bSS D.K Finset.univ) (vS Finset.univ θ)) •
          (bSS D.K Finset.univ *ᵥ vS Finset.univ θ) := by
  have hLS : D.thetaLSS Finset.univ = vS Finset.univ D.thetaStar := by
    rw [← vS_extend Finset.univ (D.thetaLSS Finset.univ), extend_thetaLSS_univ]
  have hq : qf D.K θ = qf (bSS D.K Finset.univ) (vS Finset.univ θ) := by
    rw [← qf_K_extend, extend_vS_of_mem_Theta (mem_Theta_univ θ)]
  rw [vS_add, vS_smul, mulVec_vS, mulVec_vS, vR_univ, vR_univ, mulVec_zero, mulVec_zero,
    add_zero, add_zero, vS_sub, hLS, hq]

omit [DecidableEq ι] in
theorem vS_univ_eq_zero_iff (v : ι → ℝ) : vS Finset.univ v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro h
    rw [← extend_vS_of_mem_Theta (mem_Theta_univ v), h, extend_zero]
  · rintro rfl
    funext i
    rw [vS_apply]
    rfl

/-- **Proposition B.3**: `θ^{OPT~}` minimises `MSE_strat(·, 0)` over `ℝᵈ` … -/
theorem propB3_isMinOn : IsMinOn D.mse0 Set.univ D.thetaOPTt := by
  intro θ _
  change D.mse0 D.thetaOPTt ≤ D.mse0 θ
  rw [mse0_eq_gammaObj_univ, mse0_eq_gammaObj_univ, thetaOPTt_def, vS_extend]
  have := D.gammaObj_oracleS_le Finset.univ (vS Finset.univ θ)
  linarith

/-- … and is the unique minimiser … -/
theorem propB3_unique {θ : ι → ℝ} (h : IsMinOn D.mse0 Set.univ θ) : θ = D.thetaOPTt := by
  have hmin : ∀ ζ, D.gammaObj Finset.univ (vS Finset.univ θ) ≤ D.gammaObj Finset.univ ζ := by
    intro ζ
    have := isMinOn_iff.mp h (extend Finset.univ ζ) trivial
    rw [mse0_eq_gammaObj_univ, mse0_eq_gammaObj_univ, vS_extend] at this
    linarith
  rw [thetaOPTt_def, ← D.lemB2_oracleS_unique _ hmin,
    extend_vS_of_mem_Theta (mem_Theta_univ θ)]

/-- … characterised by `Σ(θ − θ*) + 2 (θᵀ H⁻¹ θ) H⁻¹ θ = 0`. -/
theorem propB3_iff (θ : ι → ℝ) :
    IsMinOn D.mse0 Set.univ θ ↔
      D.Sig *ᵥ (θ - D.thetaStar) + (2 * qf D.K θ) • (D.K *ᵥ θ) = 0 := by
  rw [← vS_univ_eq_zero_iff, vS_univ_stat]
  constructor
  · intro h
    rw [D.propB3_unique h, thetaOPTt_def, vS_extend]
    exact D.gammaObj_foc _ (D.gammaObj_oracleS_le _)
  · intro h
    rw [stat_iff] at h
    have h1 := D.eq_oracleS_of_stationary _ h
    have h2 : θ = D.thetaOPTt := by
      rw [thetaOPTt_def, ← h1, extend_vS_of_mem_Theta (mem_Theta_univ θ)]
    rw [h2]
    exact D.propB3_isMinOn

/-- **Proposition B.3**, generalised-ridge form: `(Σ + λ^{OPT~} H⁻¹) θ^{OPT~} = Σ θ*`. -/
theorem propB3_gr : (D.Sig + D.lamOPTt • D.K) *ᵥ D.thetaOPTt = D.Sig *ᵥ D.thetaStar := by
  have h := (D.propB3_iff D.thetaOPTt).mp D.propB3_isMinOn
  rw [stat_iff] at h
  rw [lamOPTt_def]
  exact h

/-- **Proposition B.3**: `θ^{OPT~} = (Σ + λ^{OPT~} H⁻¹)⁻¹ Σ θ*`. -/
theorem propB3_gr_inv :
    D.thetaOPTt = (D.Sig + D.lamOPTt • D.K)⁻¹ *ᵥ (D.Sig *ᵥ D.thetaStar) := by
  have hlam : 0 ≤ D.lamOPTt := by
    rw [lamOPTt_def]
    have := qf_nonneg D.K_posDef.posSemidef D.thetaOPTt
    linarith
  have hpd : (D.Sig + D.lamOPTt • D.K).PosDef :=
    D.Sig_posDef.add_posSemidef (D.K_posDef.posSemidef.smul hlam)
  have hu : IsUnit (D.Sig + D.lamOPTt • D.K).det := hpd.isUnit.map Matrix.detMonoidHom
  rw [← D.propB3_gr, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- The fixed-point characterisation (20): with `q = θ^{OPT~ᵀ} H⁻¹ θ^{OPT~}`,
`θ(q) = (Σ + 2 q H⁻¹)⁻¹ Σ θ*` and `q = θ(q)ᵀ H⁻¹ θ(q)`. -/
theorem gr_fixed_point :
    ∃ q : ℝ, 0 ≤ q ∧ D.thetaOPTt = (D.Sig + (2 * q) • D.K)⁻¹ *ᵥ (D.Sig *ᵥ D.thetaStar) ∧
      q = qf D.K ((D.Sig + (2 * q) • D.K)⁻¹ *ᵥ (D.Sig *ᵥ D.thetaStar)) := by
  refine ⟨qf D.K D.thetaOPTt, qf_nonneg D.K_posDef.posSemidef _, ?_, ?_⟩
  · rw [← lamOPTt_def]
    exact D.propB3_gr_inv
  · rw [← lamOPTt_def, ← D.propB3_gr_inv]

/-! ### The optimally tuned ridge value on a support -/

/-- `min_{λ ≥ 0} MSE_strat(θ^OR(S, λ))`, as an infimum over `λ ∈ [0, ∞)`; the infimum is
attained (`exists_ridgeMin_attained` in `RidgePath.lean`). -/
def ridgeMin (S : Finset ι) : ℝ := sInf (D.Phi S '' Set.Ici 0)

theorem ridgeMin_def (S : Finset ι) : D.ridgeMin S = sInf (D.Phi S '' Set.Ici 0) := (rfl)

theorem OPTtS_le_Phi (S : Finset ι) (lam : ℝ) : D.OPTtS S ≤ D.Phi S lam := by
  rw [Phi_def]
  exact D.OPTtS_le S (D.thetaORS_mem_Theta S lam)

theorem ridgeMin_le_Phi (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) : D.ridgeMin S ≤ D.Phi S lam :=
  csInf_le ⟨D.OPTtS S, by rintro _ ⟨l, -, rfl⟩; exact D.OPTtS_le_Phi S l⟩ ⟨lam, hlam, rfl⟩

theorem OPTtS_le_ridgeMin (S : Finset ι) : D.OPTtS S ≤ D.ridgeMin S :=
  le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ (by rintro _ ⟨l, -, rfl⟩; exact D.OPTtS_le_Phi S l)

end StratData

end Papers.arxiv_2606_18867
