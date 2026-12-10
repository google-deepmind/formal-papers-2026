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

/-!
# The ridge path on a fixed support: continuity and attainment of `min_{λ ≥ 0}`

The paper writes `min_{λ ≥ 0} MSE_strat(θ^OR(S, λ))`; here we prove that the infimum over
`λ ∈ [0, ∞)` is attained, so that `ridgeMin S` is a genuine minimum.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- The resolvent `μ ↦ (Σ_SS + μ I)⁻¹` is continuous at every `λ ≥ 0`. -/
theorem continuousAt_resolvent (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (fun μ : ℝ => (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹) lam := by
  have hu : IsUnit (bSS D.Sig S + lam • (1 : Matrix S S ℝ)).det :=
    (D.bSS_Sig_add_posDef S hlam).isUnit.map Matrix.detMonoidHom
  have h1 : ContinuousAt Ring.inverse (bSS D.Sig S + lam • (1 : Matrix S S ℝ)).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero
  have h2 : Continuous (fun μ : ℝ => bSS D.Sig S + μ • (1 : Matrix S S ℝ)) := by fun_prop
  exact ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ h1) h2.continuousAt

/-- The ridge path `λ ↦ θ^OR_S(S, λ)` is continuous at every `λ ≥ 0`. -/
theorem continuousAt_thetaORSS (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousAt (D.thetaORSS S) lam := by
  have : D.thetaORSS S =
      fun μ => (bSS D.Sig S + μ • (1 : Matrix S S ℝ))⁻¹ *ᵥ D.SigSy S := by
    funext μ; rw [thetaORSS_def]
  rw [this]
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp
    (D.continuousAt_resolvent S hlam)

/-- The ridge path `λ ↦ θ^OR_S(S, λ)` is continuous on `[0, ∞)`. -/
theorem continuousOn_thetaORSS (S : Finset ι) : ContinuousOn (D.thetaORSS S) (Set.Ici 0) :=
  fun _ hlam => (D.continuousAt_thetaORSS S hlam).continuousWithinAt

/-- The strategic-burden objective is continuous. -/
theorem continuous_gammaObj (S : Finset ι) : Continuous (D.gammaObj S) := by
  have : D.gammaObj S =
      fun η => qf (bSS D.Sig S) (η - D.thetaLSS S) + (qf (bSS D.K S) η) ^ 2 := by
    funext η; rw [gammaObj_def]
  rw [this]
  simp only [qf_def]
  fun_prop

/-- `λ ↦ Φ(S, λ)` is continuous on `[0, ∞)`. -/
theorem continuousOn_Phi (S : Finset ι) : ContinuousOn (D.Phi S) (Set.Ici 0) := by
  have : D.Phi S = fun lam => D.sigmaSq + D.Lpred S + D.gammaObj S (D.thetaORSS S lam) := by
    funext lam; rw [Phi_def, thetaORS_def, mse0_extend]
  rw [this]
  exact continuousOn_const.add ((D.continuous_gammaObj S).comp_continuousOn
    (D.continuousOn_thetaORSS S))

omit [DecidableEq ι] in
/-- Crude bound `|xᵀ B x| ≤ (∑ᵢⱼ |Bᵢⱼ|) xᵀ x`. -/
theorem abs_qf_le {n : Type*} [Fintype n] (B : Matrix n n ℝ) (x : n → ℝ) :
    |qf B x| ≤ (∑ i, ∑ j, |B i j|) * (x ⬝ᵥ x) := by
  have hx : ∀ i, x i * x i ≤ x ⬝ᵥ x := fun i => by
    simpa [dotProduct] using
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
        (Finset.mem_univ i)
  have hxx : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := fun i j => by
    have := hx i; have := hx j
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
  have : qf B x = ∑ i, ∑ j, B i j * (x i * x j) := by
    rw [qf_def]; simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxx i j) (abs_nonneg _)

/-- `Σ_Syᵀ θ_λ = θ_λᵀ Σ_SS θ_λ + λ θ_λᵀ θ_λ` along the ridge path. -/
theorem SigSy_dotProduct_thetaORSS (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    D.SigSy S ⬝ᵥ D.thetaORSS S lam =
      qf (bSS D.Sig S) (D.thetaORSS S lam) +
        lam * (D.thetaORSS S lam ⬝ᵥ D.thetaORSS S lam) := by
  have h := D.bSS_Sig_add_mulVec_thetaORSS S hlam
  rw [bSS_Sig_mulVec_thetaLSS] at h
  rw [← h, dotProduct_comm, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, qf_def]

/-- `λ Σ_Syᵀ θ_λ ≤ Σ_Syᵀ Σ_Sy` along the ridge path. -/
theorem lam_mul_SigSy_dotProduct_le (S : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam * (D.SigSy S ⬝ᵥ D.thetaORSS S lam) ≤ D.SigSy S ⬝ᵥ D.SigSy S := by
  set c := D.SigSy S
  set θ := D.thetaORSS S lam
  have h1 := D.SigSy_dotProduct_thetaORSS S hlam
  have h2 := qf_nonneg (bSS_posDef D.Sig_posDef S).posSemidef θ
  have h3 : 0 ≤ (c - lam • θ) ⬝ᵥ (c - lam • θ) := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (c - lam • θ)
  have h4 : 0 ≤ θ ⬝ᵥ θ := by simpa only [star_trivial] using dotProduct_self_star_nonneg θ
  have : (c - lam • θ) ⬝ᵥ (c - lam • θ) =
      c ⬝ᵥ c - 2 * lam * (c ⬝ᵥ θ) + lam ^ 2 * (θ ⬝ᵥ θ) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm θ c]
    ring
  rw [this] at h3
  -- `λ² θ·θ ≤ λ c·θ`
  have h5 : lam ^ 2 * (θ ⬝ᵥ θ) ≤ lam * (c ⬝ᵥ θ) := by
    rw [h1]; nlinarith [mul_nonneg hlam h2]
  linarith

/-- Expansion of the strategic-burden objective along the ridge path. -/
theorem gammaObj_thetaORSS (S : Finset ι) (lam : ℝ) :
    D.gammaObj S (D.thetaORSS S lam) = qf (bSS D.Sig S) (D.thetaLSS S) -
      2 * (D.SigSy S ⬝ᵥ D.thetaORSS S lam) + qf (bSS D.Sig S) (D.thetaORSS S lam) +
        (qf (bSS D.K S) (D.thetaORSS S lam)) ^ 2 := by
  rw [gammaObj_def, qf_sub (bSS_isSymm D.Sig_isSymm S), bSS_Sig_mulVec_thetaLSS,
    dotProduct_comm]
  ring

/-- `Φ(S, λ) = σ² + L_pred(S) + Γ-objective(θ^OR_S(S, λ))`. -/
theorem Phi_eq_gammaObj (S : Finset ι) (lam : ℝ) :
    D.Phi S lam = D.sigmaSq + D.Lpred S + D.gammaObj S (D.thetaORSS S lam) := by
  rw [Phi_def, thetaORS_def, mse0_extend]

/-- When `Σ_Sy ≠ 0`, some finite `λ₁ > 1` beats the `λ → ∞` limit of the strategic-burden
objective along the ridge path: `Γ-objective(θ^OR_S(S, λ₁)) < θ^LSᵀ Σ_SS θ^LS`. -/
private theorem exists_gammaObj_lt_limit (S : Finset ι) (hc : D.SigSy S ≠ 0) :
    ∃ l1 : ℝ, 1 < l1 ∧
      D.gammaObj S (D.thetaORSS S l1) < qf (bSS D.Sig S) (D.thetaLSS S) := by
  have hcc : 0 < D.SigSy S ⬝ᵥ D.SigSy S := lt_of_le_of_ne
    (by simpa only [star_trivial] using dotProduct_self_star_nonneg (D.SigSy S))
    (fun h => hc (dotProduct_self_eq_zero.1 h.symm))
  obtain ⟨M, hM_def⟩ : ∃ M, M = ∑ i, ∑ j, |bSS D.K S i j| := ⟨_, rfl⟩
  have hM : 0 ≤ M := hM_def ▸ Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _
  -- a finite `λ₁` beats the value at `λ = ∞`
  obtain ⟨l1, hl1, hl1'⟩ : ∃ l1 : ℝ, 1 < l1 ∧ M ^ 2 * (D.SigSy S ⬝ᵥ D.SigSy S) < l1 :=
    ⟨max 1 (M ^ 2 * (D.SigSy S ⬝ᵥ D.SigSy S)) + 1,
      by have := le_max_left 1 (M ^ 2 * (D.SigSy S ⬝ᵥ D.SigSy S)); linarith,
      by have := le_max_right 1 (M ^ 2 * (D.SigSy S ⬝ᵥ D.SigSy S)); linarith⟩
  refine ⟨l1, hl1, ?_⟩
  have hθ : D.thetaORSS S l1 ≠ 0 := by
    intro h0
    have h := D.bSS_Sig_add_mulVec_thetaORSS S (lam := l1) (by linarith)
    rw [bSS_Sig_mulVec_thetaLSS, h0, mulVec_zero] at h
    exact hc h.symm
  have hθθ : 0 < D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1 :=
    lt_of_le_of_ne
      (by simpa only [star_trivial] using dotProduct_self_star_nonneg (D.thetaORSS S l1))
      (fun h => hθ (dotProduct_self_eq_zero.1 h.symm))
  have h1 := D.SigSy_dotProduct_thetaORSS S (lam := l1) (by linarith)
  have h2 := D.lam_mul_SigSy_dotProduct_le S (lam := l1) (by linarith)
  have hA := qf_nonneg (bSS_posDef D.Sig_posDef S).posSemidef (D.thetaORSS S l1)
  have hK := abs_qf_le (bSS D.K S) (D.thetaORSS S l1)
  rw [← hM_def] at hK
  rw [D.gammaObj_thetaORSS]
  -- `l1² θ·θ ≤ c·c`
  have h3 :
      l1 ^ 2 * (D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1) ≤ D.SigSy S ⬝ᵥ D.SigSy S := by
    have : l1 * (D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1) ≤
        D.SigSy S ⬝ᵥ D.thetaORSS S l1 := by
      rw [h1]; linarith
    nlinarith
  have h4 : (qf (bSS D.K S) (D.thetaORSS S l1)) ^ 2 ≤
      M ^ 2 * (D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hK 2
  -- `M² (θ·θ)² < 2 l1 θ·θ`
  have h5 : M ^ 2 * (D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1) ^ 2 <
      2 * l1 * (D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1) := by
    have h6 : M ^ 2 * (D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1) ≤
        M ^ 2 * (D.SigSy S ⬝ᵥ D.SigSy S) := by
      have h7 : 1 ≤ l1 ^ 2 := by nlinarith
      have : D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1 ≤ D.SigSy S ⬝ᵥ D.SigSy S := by
        nlinarith [mul_le_mul_of_nonneg_right h7 hθθ.le]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg M)
    have : M ^ 2 * (D.thetaORSS S l1 ⬝ᵥ D.thetaORSS S l1) < 2 * l1 := by linarith
    nlinarith
  nlinarith

/-- If a finite `λ₁ > 0` beats the `λ → ∞` limit of the strategic-burden objective, then
`Φ(S, ·)` exceeds `Φ(S, λ₁)` on a tail `(L, ∞)` with `λ₁ ≤ L`. -/
private theorem exists_Phi_tail_gt (S : Finset ι) {l1 : ℝ} (hl1 : 0 < l1)
    (hg1 : D.gammaObj S (D.thetaORSS S l1) < qf (bSS D.Sig S) (D.thetaLSS S)) :
    ∃ L, l1 ≤ L ∧ ∀ μ, L < μ → D.Phi S l1 < D.Phi S μ := by
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = qf (bSS D.Sig S) (D.thetaLSS S) -
      D.gammaObj S (D.thetaORSS S l1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  obtain ⟨L, hl1L, hLδ⟩ : ∃ L, l1 ≤ L ∧ 2 * (D.SigSy S ⬝ᵥ D.SigSy S) / δ < L :=
    ⟨max l1 (2 * (D.SigSy S ⬝ᵥ D.SigSy S) / δ + 1), le_max_left _ _,
      by have := le_max_right l1 (2 * (D.SigSy S ⬝ᵥ D.SigSy S) / δ + 1); linarith⟩
  refine ⟨L, hl1L, fun μ hμ => ?_⟩
  have hμ0 : 0 < μ := by linarith
  have hμ' : 2 * (D.SigSy S ⬝ᵥ D.SigSy S) < μ * δ := by
    rw [← div_lt_iff₀ hδ]; linarith
  rw [D.Phi_eq_gammaObj, D.Phi_eq_gammaObj, add_lt_add_iff_left, D.gammaObj_thetaORSS S μ]
  have h2 := D.lam_mul_SigSy_dotProduct_le S hμ0.le
  have hA := qf_nonneg (bSS_posDef D.Sig_posDef S).posSemidef (D.thetaORSS S μ)
  have h7 : 2 * (D.SigSy S ⬝ᵥ D.thetaORSS S μ) < δ := by nlinarith
  nlinarith [sq_nonneg (qf (bSS D.K S) (D.thetaORSS S μ))]

/-- The infimum `min_{λ ≥ 0} Φ(S, λ)` is attained. -/
theorem exists_ridgeMin_attained (S : Finset ι) :
    ∃ lam : ℝ, 0 ≤ lam ∧ D.Phi S lam = D.ridgeMin S := by
  -- it suffices to find a minimiser on `[0, ∞)`
  suffices h : ∃ lam : ℝ, 0 ≤ lam ∧ ∀ μ, 0 ≤ μ → D.Phi S lam ≤ D.Phi S μ by
    obtain ⟨lam, hlam, h⟩ := h
    refine ⟨lam, hlam, le_antisymm ?_ (D.ridgeMin_le_Phi S hlam)⟩
    rw [ridgeMin_def]
    exact le_csInf ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
      (by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ)
  by_cases hc : D.SigSy S = 0
  · -- the ridge path is constant
    have h0 : ∀ μ, D.thetaORSS S μ = 0 := fun μ => by
      rw [thetaORSS_def, hc, mulVec_zero]
    refine ⟨0, le_rfl, fun μ _ => ?_⟩
    rw [D.Phi_eq_gammaObj, D.Phi_eq_gammaObj, h0, h0]
  obtain ⟨l1, hl1, hg1⟩ := D.exists_gammaObj_lt_limit S hc
  obtain ⟨L, hl1L, hfar⟩ := D.exists_Phi_tail_gt S (by linarith) hg1
  obtain ⟨l0, hl0, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_isMinOn
    ⟨0, le_rfl, by linarith⟩ ((D.continuousOn_Phi S).mono Set.Icc_subset_Ici_self)
  refine ⟨l0, hl0.1, fun μ hμ => ?_⟩
  by_cases hμL : μ ≤ L
  · exact hmin ⟨hμ, hμL⟩
  · exact (hmin ⟨by linarith, hl1L⟩).trans (hfar μ (not_le.1 hμL)).le

end StratData

end Papers.arxiv_2606_18867
