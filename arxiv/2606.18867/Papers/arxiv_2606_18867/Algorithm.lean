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
public import Mathlib.Data.EReal.Operations
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Relation

/-!
# Weighted relaxation and local refinement (Section 5, Appendix D.1–D.3, D.6)

The weighted ridge estimator (10) uses the perspective penalty `φ(t, u) = t²/u` (`u > 0`),
`φ(0, 0) = 0`, `φ(t, 0) = +∞` (`t ≠ 0`). We encode `φ(·, 0) = +∞` off `0` as the feasibility
constraint `w i = 0 → θ i = 0` (`wFeasible`) together with the real penalty `wPenalty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- The coordinates with nonzero weight, `{i : w_i ≠ 0}`. -/
def wSupp (w : ι → ℝ) : Finset ι := Finset.univ.filter fun i => w i ≠ 0

omit [Fintype ι] [DecidableEq ι] in
theorem mem_wSupp [Fintype ι] {w : ι → ℝ} {i : ι} : i ∈ wSupp w ↔ w i ≠ 0 := by
  simp [wSupp]

/-- Feasibility for the perspective penalty: `w i = 0` forces `θ i = 0`. -/
def wFeasible (w θ : ι → ℝ) : Prop := ∀ i, w i = 0 → θ i = 0

omit [Fintype ι] [DecidableEq ι] in
theorem wFeasible_def (w θ : ι → ℝ) : wFeasible w θ ↔ ∀ i, w i = 0 → θ i = 0 := (Iff.rfl)

/-- The finite part of the perspective penalty `∑ᵢ φ(θᵢ, wᵢ)`. -/
def wPenalty (w θ : ι → ℝ) : ℝ := ∑ i, if w i = 0 then 0 else θ i ^ 2 / w i

omit [DecidableEq ι] in
theorem wPenalty_def (w θ : ι → ℝ) :
    wPenalty w θ = ∑ i, if w i = 0 then 0 else θ i ^ 2 / w i := (rfl)

/-- The weighted ridge objective (10): `E[(Y − θᵀX)²] + λ ∑ᵢ φ(θᵢ, wᵢ)` (on feasible `θ`). -/
def wObj (lam : ℝ) (w θ : ι → ℝ) : ℝ :=
  qf D.Sig (θ - D.thetaStar) + D.sigmaSq + lam * wPenalty w θ

theorem wObj_def (lam : ℝ) (w θ : ι → ℝ) :
    D.wObj lam w θ = qf D.Sig (θ - D.thetaStar) + D.sigmaSq + lam * wPenalty w θ := (rfl)

/-- The weighted ridge estimator `θ_λ(w)` (10), in closed form on `S(w) = {w_i ≠ 0}`:
`θ_λ(w) = ((Σ_SS + λ W_SS⁻¹)⁻¹ Σ_Sy, 0)`. -/
def weightedRidge (lam : ℝ) (w : ι → ℝ) : ι → ℝ :=
  extend (wSupp w)
    ((bSS D.Sig (wSupp w) + lam • diagonal (fun i : wSupp w => (w i)⁻¹))⁻¹ *ᵥ
      D.SigSy (wSupp w))

theorem weightedRidge_def (lam : ℝ) (w : ι → ℝ) :
    D.weightedRidge lam w = extend (wSupp w)
      ((bSS D.Sig (wSupp w) + lam • diagonal (fun i : wSupp w => (w i)⁻¹))⁻¹ *ᵥ
        D.SigSy (wSupp w)) := (rfl)

/-- The weight polytope `𝒲_s = {w ∈ [0,1]ᵈ : 𝟏ᵀw ≤ s}`. -/
def Wpoly (s : ℝ) : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i ≤ s}

omit [DecidableEq ι] in
theorem mem_Wpoly {s : ℝ} {w : ι → ℝ} :
    w ∈ Wpoly s ↔ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i ≤ s := (Iff.rfl)

omit [DecidableEq ι] in
/-- Weights in `𝒲_s` are nonnegative. -/
theorem nonneg_of_mem_Wpoly {s : ℝ} {w : ι → ℝ} (hw : w ∈ Wpoly s) (i : ι) : 0 ≤ w i := by
  obtain ⟨hbox, -⟩ := mem_Wpoly.mp hw
  obtain ⟨h0, -⟩ := hbox i
  exact h0

/-- `Φ*_{λ,s} = min_{|S| ≤ s} Φ(S, λ)`. -/
def PhiStar (lam : ℝ) (s : ℕ) : ℝ := sInf ((fun S => D.Phi S lam) '' {S | S.card ≤ s})

theorem PhiStar_def (lam : ℝ) (s : ℕ) :
    D.PhiStar lam s = sInf ((fun S => D.Phi S lam) '' {S | S.card ≤ s}) := (rfl)

/-- `L^wt_{λ,s} = min_{w ∈ 𝒲_s} MSE_strat(θ_λ(w), 0)`. -/
def Lwt (lam : ℝ) (s : ℕ) : ℝ := sInf ((fun w => D.mse0 (D.weightedRidge lam w)) '' Wpoly s)

theorem Lwt_def (lam : ℝ) (s : ℕ) :
    D.Lwt lam s = sInf ((fun w => D.mse0 (D.weightedRidge lam w)) '' Wpoly s) := (rfl)

/-! ### Basic facts on the weighted ridge estimator -/

omit [Fintype ι] [DecidableEq ι] in
/-- Completing the square with a general symmetric penalty: if `(A + C) η₀ = A t`, then
`(η − t)ᵀ A (η − t) + ηᵀ C η = (η − η₀)ᵀ (A + C) (η − η₀) + tᵀ A t − η₀ᵀ (A + C) η₀`. -/
theorem qf_sub_add_qf {n : Type*} [Fintype n] {A C : Matrix n n ℝ} (hA : A.IsSymm)
    (hC : C.IsSymm) {t η₀ : n → ℝ} (h : (A + C) *ᵥ η₀ = A *ᵥ t) (η : n → ℝ) :
    qf A (η - t) + qf C η = qf (A + C) (η - η₀) + qf A t - qf (A + C) η₀ := by
  have hB : (A + C).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_add, hA.eq, hC.eq]
  rw [qf_sub hA, qf_sub hB, h]
  simp only [qf_def, add_mulVec, dotProduct_add]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- `(cA)`-quadratic form: `xᵀ(cA)x = c · xᵀAx`. -/
theorem qf_smul_left {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) (x : n → ℝ) :
    qf (c • A) x = c * qf A x := by
  simp [qf_def, smul_mulVec, dotProduct_smul]

/-- The weighted ridge system matrix `Σ_SS + λ W_SS⁻¹` on `S = S(w)`. -/
def wMat (lam : ℝ) (w : ι → ℝ) : Matrix (wSupp w) (wSupp w) ℝ :=
  bSS D.Sig (wSupp w) + lam • diagonal (fun i : wSupp w => (w i)⁻¹)

theorem wMat_def (lam : ℝ) (w : ι → ℝ) :
    D.wMat lam w = bSS D.Sig (wSupp w) + lam • diagonal (fun i : wSupp w => (w i)⁻¹) := (rfl)

/-- `θ_λ(w)` in terms of the system matrix `wMat`. -/
theorem weightedRidge_eq_extend (lam : ℝ) (w : ι → ℝ) :
    D.weightedRidge lam w = extend (wSupp w) ((D.wMat lam w)⁻¹ *ᵥ D.SigSy (wSupp w)) :=
  D.weightedRidge_def lam w

omit [DecidableEq ι] in
/-- For `w ≥ 0`, the weights on `S(w)` are strictly positive. -/
theorem pos_of_mem_wSupp {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : i ∈ wSupp w) :
    0 < w i :=
  lt_of_le_of_ne (hw i) (Ne.symm (mem_wSupp.mp hi))

omit [DecidableEq ι] in
/-- Feasibility for the perspective penalty means `supp θ ⊆ S(w)`. -/
theorem wFeasible_iff_mem_Theta {w θ : ι → ℝ} : wFeasible w θ ↔ θ ∈ Theta (wSupp w) := by
  simp only [wFeasible_def, mem_Theta, mem_wSupp, not_not]

/-- `θ_λ(w)` is supported on `S(w)`. -/
theorem weightedRidge_mem_Theta (lam : ℝ) (w : ι → ℝ) :
    D.weightedRidge lam w ∈ Theta (wSupp w) := by
  rw [weightedRidge_def]
  exact extend_mem_Theta _ _

/-- `θ_λ(w)` is feasible for the perspective penalty. -/
theorem weightedRidge_wFeasible (lam : ℝ) (w : ι → ℝ) : wFeasible w (D.weightedRidge lam w) :=
  wFeasible_iff_mem_Theta.mpr (D.weightedRidge_mem_Theta lam w)

/-- For `w ≥ 0` and `λ ≥ 0`, `λ W_SS⁻¹ ⪰ 0`. -/
theorem wDiag_posSemidef {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam • diagonal (fun i : wSupp w => (w i)⁻¹)).PosSemidef :=
  (PosSemidef.diagonal (d := fun i : wSupp w => (w i)⁻¹) fun i => inv_nonneg.2 (hw i)).smul hlam

/-- For `w ≥ 0` and `λ ≥ 0`, `Σ_SS + λ W_SS⁻¹ ≻ 0`. -/
theorem wMat_posDef {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (D.wMat lam w).PosDef := by
  rw [wMat_def]
  exact (bSS_posDef D.Sig_posDef _).add_posSemidef (wDiag_posSemidef hw hlam)

/-- The weighted ridge system matrix is invertible. -/
theorem wMat_det_isUnit {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsUnit (D.wMat lam w).det :=
  (D.wMat_posDef hlam hw).isUnit.map Matrix.detMonoidHom

/-- The weighted ridge normal equations `(Σ_SS + λ W_SS⁻¹) θ_λ(w)_S = Σ_Sy`. -/
theorem wMat_mulVec_weightedRidge {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    D.wMat lam w *ᵥ vS (wSupp w) (D.weightedRidge lam w) = D.SigSy (wSupp w) := by
  rw [weightedRidge_eq_extend, vS_extend, mulVec_mulVec,
    mul_nonsing_inv _ (D.wMat_det_isUnit hlam hw), one_mulVec]

/-- Uniqueness of the solution of the weighted ridge normal equations. -/
theorem eq_weightedRidge_of_normal {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {θ : ι → ℝ} (hθ : θ ∈ Theta (wSupp w))
    (h : D.wMat lam w *ᵥ vS (wSupp w) θ = D.SigSy (wSupp w)) :
    θ = D.weightedRidge lam w := by
  rw [weightedRidge_eq_extend, ← h, mulVec_mulVec,
    nonsing_inv_mul _ (D.wMat_det_isUnit hlam hw), one_mulVec, extend_vS_of_mem_Theta hθ]

/-- The finite perspective penalty is the quadratic form of `W_SS⁻¹` on `S(w)`. -/
theorem wPenalty_eq_qf (w θ : ι → ℝ) :
    wPenalty w θ = qf (diagonal (fun i : wSupp w => (w i)⁻¹)) (vS (wSupp w) θ) := by
  rw [wPenalty_def, sum_split (wSupp w), qf_def]
  have hR : ∑ i : RIdx (wSupp w), (if w i = 0 then 0 else θ i ^ 2 / w i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : w i = 0 := by simpa [mem_wSupp] using i.2
    simp [this]
  rw [hR, add_zero]
  simp only [dotProduct, mulVec_diagonal, vS_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : w i ≠ 0 := mem_wSupp.mp i.2
  simp only [this, ↓reduceIte, div_eq_mul_inv]
  ring

omit [DecidableEq ι] in
/-- The perspective penalty is nonnegative for `w ≥ 0`. -/
theorem wPenalty_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (θ : ι → ℝ) : 0 ≤ wPenalty w θ := by
  rw [wPenalty_def]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (hw i)

/-- Completing the square for the weighted objective on `Θ(S(w))`. -/
theorem wObj_extend {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (η : wSupp w → ℝ) :
    D.wObj lam w (extend (wSupp w) η) =
      qf (D.wMat lam w) (η - vS (wSupp w) (D.weightedRidge lam w)) +
        D.wObj lam w (D.weightedRidge lam w) := by
  have hA := bSS_isSymm D.Sig_isSymm (wSupp w)
  have hC : (lam • diagonal (fun i : wSupp w => (w i)⁻¹)).IsSymm :=
    posSemidef_isSymm (wDiag_posSemidef hw hlam)
  have hN : (bSS D.Sig (wSupp w) + lam • diagonal (fun i : wSupp w => (w i)⁻¹)) *ᵥ
      vS (wSupp w) (D.weightedRidge lam w) = bSS D.Sig (wSupp w) *ᵥ D.thetaLSS (wSupp w) := by
    rw [bSS_Sig_mulVec_thetaLSS]
    exact D.wMat_mulVec_weightedRidge hlam hw
  have key := qf_sub_add_qf hA hC hN
  have hθ : D.weightedRidge lam w =
      extend (wSupp w) (vS (wSupp w) (D.weightedRidge lam w)) :=
    (extend_vS_of_mem_Theta (D.weightedRidge_mem_Theta lam w)).symm
  have hval : D.wObj lam w (D.weightedRidge lam w) = D.Lpred (wSupp w) +
      qf (bSS D.Sig (wSupp w)) (vS (wSupp w) (D.weightedRidge lam w) - D.thetaLSS (wSupp w)) +
      D.sigmaSq + lam * qf (diagonal (fun i : wSupp w => (w i)⁻¹))
        (vS (wSupp w) (D.weightedRidge lam w)) := by
    conv_lhs => rw [hθ]
    rw [wObj_def, wPenalty_eq_qf, vS_extend, D.lemB1_support_pythagorean]
  have k1 := key η
  have k2 := key (vS (wSupp w) (D.weightedRidge lam w))
  rw [sub_self, qf_zero_right, qf_smul_left] at k2
  rw [qf_smul_left] at k1
  rw [hval, wObj_def, wPenalty_eq_qf, vS_extend, D.lemB1_support_pythagorean, wMat_def]
  linarith

/-- **Eq. (10)** (weighted ridge estimator): for `λ ≥ 0` (in particular `λ > 0`) and `w ≥ 0`,
`θ_λ(w)` is feasible (`w_i = 0 ⇒ θ_i = 0`), minimises the weighted ridge objective
`E[(Y − θᵀX)²] + λ ∑ᵢ φ(θᵢ, wᵢ)` over feasible `θ`, and is the unique minimiser. -/
theorem weightedRidge_isMinOn {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    wFeasible w (D.weightedRidge lam w) ∧
      IsMinOn (D.wObj lam w) {θ | wFeasible w θ} (D.weightedRidge lam w) ∧
      ∀ θ, wFeasible w θ → D.wObj lam w θ ≤ D.wObj lam w (D.weightedRidge lam w) →
        θ = D.weightedRidge lam w := by
  have hpd := D.wMat_posDef hlam hw
  refine ⟨D.weightedRidge_wFeasible lam w, isMinOn_iff.mpr fun θ hθ => ?_, fun θ hθ hle => ?_⟩
  · have hθ' := wFeasible_iff_mem_Theta.mp hθ
    rw [← extend_vS_of_mem_Theta hθ', D.wObj_extend hlam hw]
    linarith [qf_nonneg hpd.posSemidef
      (vS (wSupp w) θ - vS (wSupp w) (D.weightedRidge lam w))]
  · have hθ' := wFeasible_iff_mem_Theta.mp hθ
    rw [← extend_vS_of_mem_Theta hθ', D.wObj_extend hlam hw] at hle
    have h0 := qf_nonneg hpd.posSemidef
      (vS (wSupp w) θ - vS (wSupp w) (D.weightedRidge lam w))
    have hq : qf (D.wMat lam w) (vS (wSupp w) θ - vS (wSupp w) (D.weightedRidge lam w)) = 0 :=
      by linarith
    rw [qf_eq_zero_iff hpd, sub_eq_zero] at hq
    rw [← extend_vS_of_mem_Theta hθ', hq,
      extend_vS_of_mem_Theta (D.weightedRidge_mem_Theta lam w)]

/-! #### The extended-real encoding of the perspective penalty -/

/-- The perspective function `φ(t, u)` with values in `[−∞, +∞]`: `φ(0, 0) = 0`,
`φ(t, 0) = +∞` for `t ≠ 0`, and `φ(t, u) = t²/u` for `u ≠ 0`. -/
def phiE (t u : ℝ) : EReal := if u = 0 then (if t = 0 then 0 else ⊤) else ((t ^ 2 / u : ℝ) : EReal)

omit [Fintype ι] [DecidableEq ι] in
theorem phiE_def (t u : ℝ) :
    phiE t u = if u = 0 then (if t = 0 then 0 else ⊤) else ((t ^ 2 / u : ℝ) : EReal) := (rfl)

omit [Fintype ι] [DecidableEq ι] in
/-- The perspective function never takes the value `−∞`. -/
theorem phiE_ne_bot (t u : ℝ) : phiE t u ≠ ⊥ := by
  rw [phiE_def]
  split_ifs <;> simp

/-- The weighted ridge objective (10) with values in `EReal`:
`E[(Y − θᵀX)²] + λ ∑ᵢ φ(θᵢ, wᵢ)`, where `E[(Y − θᵀX)²] = (θ − θ*)ᵀ Σ (θ − θ*) + σ²`. -/
def wObjE (lam : ℝ) (w θ : ι → ℝ) : EReal :=
  ((qf D.Sig (θ - D.thetaStar) + D.sigmaSq : ℝ) : EReal) + (lam : EReal) * ∑ i, phiE (θ i) (w i)

theorem wObjE_def (lam : ℝ) (w θ : ι → ℝ) :
    D.wObjE lam w θ = ((qf D.Sig (θ - D.thetaStar) + D.sigmaSq : ℝ) : EReal) +
      (lam : EReal) * ∑ i, phiE (θ i) (w i) := (rfl)

omit [Fintype ι] [DecidableEq ι] in
/-- A finite sum in `EReal` with no `−∞` term and one `+∞` term is `+∞`. -/
theorem EReal_sum_eq_top {κ : Type*} (s : Finset κ) (f : κ → EReal) (hb : ∀ i ∈ s, f i ≠ ⊥)
    {j : κ} (hj : j ∈ s) (ht : f j = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj, ht]
  refine EReal.top_add_of_ne_bot ?_
  refine Finset.sum_induction f (· ≠ ⊥) (fun a b ha hb => EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)
    (by simp) fun i hi => hb i (Finset.mem_of_mem_erase hi)

/-- The real encoding of (10) is exact: for `λ > 0` the `EReal`-valued objective equals the real
objective `wObj` on feasible `θ` and `+∞` otherwise. -/
theorem wObjE_eq {lam : ℝ} (hlam : 0 < lam) (w θ : ι → ℝ) :
    (wFeasible w θ → D.wObjE lam w θ = (D.wObj lam w θ : EReal)) ∧
      (¬ wFeasible w θ → D.wObjE lam w θ = ⊤) := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have hsum : ∑ i, phiE (θ i) (w i) = ((wPenalty w θ : ℝ) : EReal) := by
      rw [wPenalty_def, ← Real.coe_toERealAddHom, map_sum, Real.coe_toERealAddHom]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [phiE_def]
      by_cases hi : w i = 0
      · simp [hi, hf i hi]
      · simp [hi]
    rw [wObjE_def, hsum, wObj_def, ← EReal.coe_mul, ← EReal.coe_add]
  · rw [wFeasible_def] at hf
    push Not at hf
    obtain ⟨j, hj0, hjt⟩ := hf
    have htop : ∑ i, phiE (θ i) (w i) = ⊤ :=
      EReal_sum_eq_top _ _ (fun i _ => phiE_ne_bot _ _) (Finset.mem_univ j)
        (by simp [phiE_def, hj0, hjt])
    rw [wObjE_def, htop, EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top]

/-- **Eq. (10)** in its original extended-real form: for `λ > 0` and `w ≥ 0`, `θ_λ(w)` is the
unique minimiser over `ℝᵈ` of `E[(Y − θᵀX)²] + λ ∑ᵢ φ(θᵢ, wᵢ)`. -/
theorem eq10_weightedRidge_isMinOn_EReal {lam : ℝ} (hlam : 0 < lam) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    IsMinOn (D.wObjE lam w) Set.univ (D.weightedRidge lam w) ∧
      ∀ θ, D.wObjE lam w θ ≤ D.wObjE lam w (D.weightedRidge lam w) →
        θ = D.weightedRidge lam w := by
  obtain ⟨hf, hmin, huniq⟩ := D.weightedRidge_isMinOn hlam.le hw
  have h0 : D.wObjE lam w (D.weightedRidge lam w) =
      (D.wObj lam w (D.weightedRidge lam w) : EReal) := (D.wObjE_eq hlam _ _).1 hf
  refine ⟨isMinOn_iff.mpr fun θ _ => ?_, fun θ hle => ?_⟩
  · rw [h0]
    by_cases hθ : wFeasible w θ
    · rw [(D.wObjE_eq hlam _ _).1 hθ]
      exact EReal.coe_le_coe_iff.mpr (hmin hθ)
    · rw [(D.wObjE_eq hlam _ _).2 hθ]
      exact le_top
  · rw [h0] at hle
    by_cases hθ : wFeasible w θ
    · rw [(D.wObjE_eq hlam _ _).1 hθ] at hle
      exact huniq θ hθ (EReal.coe_le_coe_iff.mp hle)
    · rw [(D.wObjE_eq hlam _ _).2 hθ] at hle
      exact absurd hle (by simp)

/-! ### Lemma D.2: closed form for interior weights -/

/-- For `θ ∈ Θ(S)` and `i ∈ S`, `(Σθ)_i = (Σ_SS θ_S)_i`. -/
theorem mulVec_apply_of_mem_Theta {S : Finset ι} {θ : ι → ℝ} (hθ : θ ∈ Theta S) {i : ι}
    (hi : i ∈ S) : (D.Sig *ᵥ θ) i = (bSS D.Sig S *ᵥ vS S θ) ⟨i, hi⟩ := by
  have h := congrFun (mulVec_vS D.Sig S θ) ⟨i, hi⟩
  have hR : vR S θ = 0 := funext fun j => by
    rw [vR_apply, Pi.zero_apply]
    exact mem_Theta.mp hθ j j.2
  rw [hR, mulVec_zero, add_zero, vS_apply] at h
  exact h

/-- Coordinates of `(Σ_SS + λ W_SS⁻¹) η`. -/
theorem wMat_mulVec_apply (lam : ℝ) (w : ι → ℝ) (η : wSupp w → ℝ) (i : wSupp w) :
    (D.wMat lam w *ᵥ η) i = (bSS D.Sig (wSupp w) *ᵥ η) i + lam * ((w i)⁻¹ * η i) := by
  simp [wMat_def, add_mulVec, smul_mulVec, mulVec_diagonal]

/-- **Lemma D.2** (closed form for the weighted ridge estimator): if `w_i > 0` for all `i` and
`W = diag(w)`, then `θ_λ(w) = (Σ + λ W⁻¹)⁻¹ Σ θ*` (for `λ ≥ 0`, in particular `λ > 0`). -/
theorem lemD2_weighted_closed_form {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    D.weightedRidge lam w =
      (D.Sig + lam • diagonal (fun i => (w i)⁻¹))⁻¹ *ᵥ (D.Sig *ᵥ D.thetaStar) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hmem : ∀ i, i ∈ wSupp w := fun i => mem_wSupp.mpr (hw i).ne'
  have hpd : (D.Sig + lam • diagonal (fun i => (w i)⁻¹)).PosDef :=
    D.Sig_posDef.add_posSemidef ((PosSemidef.diagonal fun i => inv_nonneg.2 (hw0 i)).smul hlam)
  have hu := hpd.isUnit.map Matrix.detMonoidHom
  set θ' := (D.Sig + lam • diagonal (fun i => (w i)⁻¹))⁻¹ *ᵥ (D.Sig *ᵥ D.thetaStar)
  have hN : (D.Sig + lam • diagonal (fun i => (w i)⁻¹)) *ᵥ θ' = D.Sig *ᵥ D.thetaStar := by
    simp only [θ']
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hθ : θ' ∈ Theta (wSupp w) := mem_Theta.mpr fun i hi => absurd (hmem i) hi
  symm
  refine D.eq_weightedRidge_of_normal hlam hw0 hθ (funext fun i => ?_)
  have h := congrFun hN i
  simp only [add_mulVec, smul_mulVec, mulVec_diagonal, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [wMat_mulVec_apply, ← D.mulVec_apply_of_mem_Theta hθ i.2, SigSy_def, vS_apply, vS_apply, ← h]

/-! ### Proposition 1: binary weights -/

omit [DecidableEq ι] in
/-- For binary `w`, `S(w) = {i : w_i ≠ 0}` coincides with the paper's `{i : w_i = 1}`. -/
theorem wSupp_eq_of_binary {w : ι → ℝ} (hw : ∀ i, w i = 0 ∨ w i = 1) :
    wSupp w = Finset.univ.filter fun i => w i = 1 := by
  ext i
  rw [mem_wSupp, Finset.mem_filter]
  rcases hw i with h | h <;> simp [h]

/-- For binary `w` the weighted ridge matrix is the support-restricted ridge matrix, so
`θ_λ(w) = θ^OR(S(w), λ)` as an identity of the defining formulas (no condition on `λ`). -/
private theorem binary_equivalence {w : ι → ℝ} (hw : ∀ i, w i = 0 ∨ w i = 1) (lam : ℝ) :
    D.weightedRidge lam w = D.thetaORS (wSupp w) lam ∧
      D.mse0 (D.weightedRidge lam w) = D.Phi (wSupp w) lam := by
  have hd : (fun i : wSupp w => (w i)⁻¹) = fun _ => 1 := by
    funext i
    rcases hw i with h | h
    · exact absurd h (mem_wSupp.mp i.2)
    · simp [h]
  have h1 : D.weightedRidge lam w = D.thetaORS (wSupp w) lam := by
    rw [weightedRidge_def, thetaORS_def, thetaORSS_def, hd, diagonal_one]
  exact ⟨h1, by rw [h1, Phi_def]⟩

/-- **Proposition 1** (binary weights recover exact support-restricted ridge): for `λ > 0` and
`w ∈ {0,1}ᵈ`, `θ_λ(w) = θ^OR(S(w), λ)` and `MSE_strat(θ_λ(w), 0) = Φ(S(w), λ)`. -/
theorem prop1_binary_equivalence {w : ι → ℝ} (hw : ∀ i, w i = 0 ∨ w i = 1) {lam : ℝ}
    (_hlam : 0 < lam) :
    D.weightedRidge lam w = D.thetaORS (wSupp w) lam ∧
      D.mse0 (D.weightedRidge lam w) = D.Phi (wSupp w) lam :=
  D.binary_equivalence hw lam

omit [DecidableEq ι] in
/-- For binary `w`, `|S(w)| = 𝟏ᵀ w`. -/
theorem card_wSupp_of_binary {w : ι → ℝ} (hw : ∀ i, w i = 0 ∨ w i = 1) :
    ((wSupp w).card : ℝ) = ∑ i, w i := by
  have : ∀ i, w i = if w i ≠ 0 then 1 else 0 := fun i => by
    rcases hw i with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_boole]
  rfl

omit [DecidableEq ι] in
/-- For binary `w`, `|S(w)| ≤ s ↔ 𝟏ᵀ w ≤ s`. -/
theorem card_wSupp_le_iff_of_binary {w : ι → ℝ} (hw : ∀ i, w i = 0 ∨ w i = 1) (s : ℕ) :
    (wSupp w).card ≤ s ↔ ∑ i, w i ≤ s := by
  rw [← card_wSupp_of_binary hw, Nat.cast_le]

/-- The indicator vector `𝟏_S ∈ {0,1}ᵈ` of a support. -/
def wInd (S : Finset ι) : ι → ℝ := fun i => if i ∈ S then 1 else 0

omit [Fintype ι] in
theorem wInd_def (S : Finset ι) : wInd S = fun i => if i ∈ S then 1 else 0 := (rfl)

omit [Fintype ι] in
/-- Indicator vectors are binary. -/
theorem wInd_binary (S : Finset ι) (i : ι) : wInd S i = 0 ∨ wInd S i = 1 := by
  by_cases h : i ∈ S <;> simp [wInd_def, h]

/-- `S(𝟏_S) = S`. -/
theorem wSupp_wInd (S : Finset ι) : wSupp (wInd S) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [mem_wSupp, wInd_def, h]

/-- `𝟏ᵀ 𝟏_S = |S|`. -/
theorem sum_wInd (S : Finset ι) : ∑ i, wInd S i = S.card := by
  rw [← card_wSupp_of_binary (wInd_binary S), wSupp_wInd]

/-- `𝟏_S ∈ 𝒲_s` when `|S| ≤ s`. -/
theorem wInd_mem_Wpoly {S : Finset ι} {s : ℕ} (hS : S.card ≤ s) : wInd S ∈ Wpoly (s : ℝ) := by
  refine mem_Wpoly.mpr ⟨fun i => ?_, ?_⟩
  · by_cases h : i ∈ S <;> simp [wInd_def, h]
  · rw [sum_wInd]
    exact_mod_cast hS

/-- `MSE_strat(θ_λ(𝟏_S), 0) = Φ(S, λ)` (Proposition 1 for indicators). -/
theorem mse0_weightedRidge_wInd (lam : ℝ) (S : Finset ι) :
    D.mse0 (D.weightedRidge lam (wInd S)) = D.Phi S lam := by
  rw [(D.binary_equivalence (wInd_binary S) lam).2, wSupp_wInd]

/-- **Proposition 1** (reformulation): for `λ > 0`, `Φ*_{λ,s} = min_{w ∈ {0,1}ᵈ, 𝟏ᵀw ≤ s}
MSE_strat(θ_λ(w), 0)` (the two value sets coincide). -/
theorem prop1_PhiStar_eq_binary {lam : ℝ} (_hlam : 0 < lam) (s : ℕ) :
    D.PhiStar lam s = sInf ((fun w => D.mse0 (D.weightedRidge lam w)) ''
      {w | (∀ i, w i = 0 ∨ w i = 1) ∧ ∑ i, w i ≤ s}) := by
  rw [PhiStar_def]
  congr 1
  ext v
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨wInd S, ⟨wInd_binary S, ?_⟩, D.mse0_weightedRidge_wInd lam S⟩
    rw [sum_wInd]
    exact_mod_cast hS
  · rintro ⟨w, ⟨hb, hsum⟩, rfl⟩
    exact ⟨wSupp w, (card_wSupp_le_iff_of_binary hb s).2 hsum,
      (D.binary_equivalence hb lam).2.symm⟩

/-- `Φ*_{λ,s}` is attained: the minimum over the finitely many supports with `|S| ≤ s`. -/
theorem exists_Phi_eq_PhiStar (lam : ℝ) (s : ℕ) :
    ∃ S : Finset ι, S.card ≤ s ∧ D.Phi S lam = D.PhiStar lam s ∧
      ∀ T : Finset ι, T.card ≤ s → D.Phi S lam ≤ D.Phi T lam := by
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image {S : Finset ι | S.card ≤ s} (fun S => D.Phi S lam)
    (Set.toFinite _) ⟨∅, by simp⟩
  refine ⟨S, hS, ?_, hmin⟩
  rw [PhiStar_def]
  refine le_antisymm ?_ (csInf_le ⟨D.Phi S lam, ?_⟩ ⟨S, hS, rfl⟩)
  · exact le_csInf ⟨_, S, hS, rfl⟩ (by rintro _ ⟨T, hT, rfl⟩; exact hmin T hT)
  · rintro _ ⟨T, hT, rfl⟩
    exact hmin T hT

/-- `Φ*_{λ,s} ≤ Φ(S, λ)` for every `S` with `|S| ≤ s`. -/
theorem PhiStar_le_Phi (lam : ℝ) {s : ℕ} {S : Finset ι} (hS : S.card ≤ s) :
    D.PhiStar lam s ≤ D.Phi S lam := by
  obtain ⟨T, _, hT, hmin⟩ := D.exists_Phi_eq_PhiStar lam s
  rw [← hT]
  exact hmin S hS

/-- `σ² ≤ MSE_strat(θ, 0)`. -/
theorem sigmaSq_le_mse0 (θ : ι → ℝ) : D.sigmaSq ≤ D.mse0 θ := by
  rw [mse0_def]
  nlinarith [qf_nonneg D.Sig_posDef.posSemidef (θ - D.thetaStar), sq_nonneg (qf D.K θ)]

/-- The values defining `L^wt_{λ,s}` are bounded below by `σ²`. -/
theorem bddBelow_Lwt_set (lam : ℝ) (s : ℕ) :
    BddBelow ((fun w => D.mse0 (D.weightedRidge lam w)) '' Wpoly (s : ℝ)) :=
  ⟨D.sigmaSq, by rintro _ ⟨w, _, rfl⟩; exact D.sigmaSq_le_mse0 _⟩

/-- `L^wt_{λ,s} ≤ MSE_strat(θ_λ(w), 0)` for every `w ∈ 𝒲_s`. -/
theorem Lwt_le (lam : ℝ) {s : ℕ} {w : ι → ℝ} (hw : w ∈ Wpoly (s : ℝ)) :
    D.Lwt lam s ≤ D.mse0 (D.weightedRidge lam w) :=
  csInf_le (D.bddBelow_Lwt_set lam s) ⟨w, hw, rfl⟩

/-! ### Proposition D.1 and Corollary D.1 -/

/-- **Proposition D.1** (weighted relaxation lower bound): for every `λ > 0` and support budget
`s`, `L^wt_{λ,s} ≤ Φ*_{λ,s}`. -/
theorem propD1_relaxation_lb {lam : ℝ} (_hlam : 0 < lam) (s : ℕ) :
    D.Lwt lam s ≤ D.PhiStar lam s := by
  obtain ⟨S, hS, hPhi, _⟩ := D.exists_Phi_eq_PhiStar lam s
  rw [← hPhi, ← D.mse0_weightedRidge_wInd lam S]
  exact D.Lwt_le lam (wInd_mem_Wpoly hS)

/-- **Corollary D.1** (a posteriori certificate, general form): for `λ > 0`, any lower bound
`L ≤ Φ*_{λ,s}` and any support `Ŝ` with `|Ŝ| ≤ s`,
`0 ≤ Φ(Ŝ, λ) − Φ*_{λ,s} ≤ Φ(Ŝ, λ) − L`. -/
theorem corD1_certificate_of_le {lam : ℝ} (_hlam : 0 < lam) {s : ℕ} {L : ℝ}
    (hL : L ≤ D.PhiStar lam s)
    {S : Finset ι} (hS : S.card ≤ s) :
    0 ≤ D.Phi S lam - D.PhiStar lam s ∧
      D.Phi S lam - D.PhiStar lam s ≤ D.Phi S lam - L :=
  ⟨sub_nonneg.2 (D.PhiStar_le_Phi lam hS), by linarith⟩

/-- **Corollary D.1** (a posteriori certificate at fixed `λ > 0`): for any support `Ŝ` with
`|Ŝ| ≤ s`, `0 ≤ Φ(Ŝ, λ) − Φ*_{λ,s} ≤ Φ(Ŝ, λ) − L^wt_{λ,s}`. -/
theorem corD1_certificate {lam : ℝ} (hlam : 0 < lam) {s : ℕ} {S : Finset ι} (hS : S.card ≤ s) :
    0 ≤ D.Phi S lam - D.PhiStar lam s ∧
      D.Phi S lam - D.PhiStar lam s ≤ D.Phi S lam - D.Lwt lam s :=
  D.corD1_certificate_of_le hlam (D.propD1_relaxation_lb hlam s) hS

/-! ### Local support refinement (Proposition D.2) -/

/-- The add/drop/swap neighbourhood `𝒩_s(S)`: `S ∪ {j}` (`j ∉ S`, `|S| < s`), `S \ {i}`
(`i ∈ S`), and `(S \ {i}) ∪ {j}` (`i ∈ S`, `j ∉ S`). -/
def nbhd (s : ℕ) (S : Finset ι) : Set (Finset ι) :=
  {T | (∃ j ∉ S, S.card < s ∧ T = insert j S) ∨ (∃ i ∈ S, T = S.erase i) ∨
    (∃ i ∈ S, ∃ j ∉ S, T = insert j (S.erase i))}

omit [Fintype ι] in
theorem mem_nbhd {s : ℕ} {S T : Finset ι} :
    T ∈ nbhd s S ↔ (∃ j ∉ S, S.card < s ∧ T = insert j S) ∨ (∃ i ∈ S, T = S.erase i) ∨
      (∃ i ∈ S, ∃ j ∉ S, T = insert j (S.erase i)) := (Iff.rfl)

omit [Fintype ι] in
/-- The neighbourhood respects the budget: `|S| ≤ s` and `T ∈ 𝒩_s(S)` give `|T| ≤ s`. -/
theorem card_le_of_mem_nbhd {s : ℕ} {S T : Finset ι} (hT : T ∈ nbhd s S) (hS : S.card ≤ s) :
    T.card ≤ s := by
  rcases hT with ⟨j, hj, hlt, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, hi, j, _, rfl⟩
  · rw [Finset.card_insert_of_notMem hj]
    omega
  · exact (Finset.card_erase_le).trans hS
  · have h1 := Finset.card_insert_le j (S.erase i)
    have h2 := Finset.card_erase_add_one hi
    omega

/-- One accepted move of the refinement loop of Algorithm 1: `T` is a strictly improving
neighbour of `S` which is a best element of `𝒩_s(S) ∪ {S}` for `Φ(·, λ)`. -/
def RefineStep (lam : ℝ) (s : ℕ) (S T : Finset ι) : Prop :=
  T ∈ nbhd s S ∧ D.Phi T lam < D.Phi S lam ∧ ∀ U ∈ nbhd s S ∪ {S}, D.Phi T lam ≤ D.Phi U lam

theorem RefineStep_def (lam : ℝ) (s : ℕ) (S T : Finset ι) :
    D.RefineStep lam s S T ↔ T ∈ nbhd s S ∧ D.Phi T lam < D.Phi S lam ∧
      ∀ U ∈ nbhd s S ∪ {S}, D.Phi T lam ≤ D.Phi U lam := (Iff.rfl)

/-- **Proposition D.2** (i), termination: the refinement relation is well founded, i.e. there
is no infinite sequence of accepted moves. -/
theorem propD2_wellFounded {lam : ℝ} (_hlam : 0 ≤ lam) (s : ℕ) :
    WellFounded (flip (D.RefineStep lam s)) := by
  let f : Finset ι → ℕ := fun S => (Finset.univ.filter fun U => D.Phi U lam < D.Phi S lam).card
  have key : ∀ T S, D.RefineStep lam s S T → f T < f S := by
    intro T S h
    obtain ⟨_, hlt, _⟩ := h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨T, by simp [hlt], by simp⟩
    · intro U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hU => hU.trans hlt
  exact Subrelation.wf (fun {T S} h => key T S h) (InvImage.wf f wellFounded_lt)

/-- **Proposition D.2** (i), termination: every sequence of accepted moves is finite. -/
theorem propD2_no_infinite_chain {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) :
    ¬ ∃ f : ℕ → Finset ι, ∀ n, D.RefineStep lam s (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have := D.propD2_wellFounded hlam s
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := flip (D.RefineStep lam s)) f
  exact hn (hf n)

/-- **Proposition D.2** (ii), monotonicity and budget: along any finite run of accepted moves
`S₀ → ⋯ → Ŝ`, `Φ(Ŝ, λ) ≤ Φ(S₀, λ)`, and `|Ŝ| ≤ s` whenever `|S₀| ≤ s`. -/
theorem propD2_monotone {lam : ℝ} (_hlam : 0 ≤ lam) (s : ℕ) {S₀ S : Finset ι}
    (h : Relation.ReflTransGen (D.RefineStep lam s) S₀ S) :
    D.Phi S lam ≤ D.Phi S₀ lam ∧ (S₀.card ≤ s → S.card ≤ s) := by
  induction h with
  | refl => exact ⟨le_rfl, id⟩
  | tail _ hst ih =>
    obtain ⟨hmem, hlt, -⟩ := hst
    obtain ⟨ihΦ, ihcard⟩ := ih
    exact ⟨hlt.le.trans ihΦ, fun h0 => card_le_of_mem_nbhd hmem (ihcard h0)⟩

/-- **Proposition D.2** (iii), local optimality: if no accepted move is possible from `Ŝ`, then
`Φ(Ŝ, λ) ≤ Φ(T, λ)` for every `T ∈ 𝒩_s(Ŝ)`. -/
theorem propD2_local_opt {lam : ℝ} (_hlam : 0 ≤ lam) (s : ℕ) {S : Finset ι}
    (hterm : ¬ ∃ T, D.RefineStep lam s S T) : ∀ T ∈ nbhd s S, D.Phi S lam ≤ D.Phi T lam := by
  intro T hT
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU, hmin⟩ := Set.exists_min_image (nbhd s S) (fun U => D.Phi U lam)
    (Set.toFinite _) ⟨T, hT⟩
  have hUS : D.Phi U lam < D.Phi S lam := (hmin T hT).trans_lt hlt
  refine hterm ⟨U, hU, hUS, fun V hV => ?_⟩
  rcases hV with hV | hV
  · exact hmin V hV
  · rw [Set.mem_singleton_iff.mp hV]
    exact hUS.le

/-- From every support, the refinement loop reaches a terminal support (no accepted move). -/
theorem propD2_exists_terminal {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) (S₀ : Finset ι) :
    ∃ S, Relation.ReflTransGen (D.RefineStep lam s) S₀ S ∧ ¬ ∃ T, D.RefineStep lam s S T := by
  induction S₀ using (D.propD2_wellFounded hlam s).induction with
  | _ S ih =>
    by_cases h : ∃ T, D.RefineStep lam s S T
    · obtain ⟨T, hT⟩ := h
      obtain ⟨U, hTU, hU⟩ := ih T hT
      exact ⟨U, Relation.ReflTransGen.head hT hTU, hU⟩
    · exact ⟨S, Relation.ReflTransGen.refl, h⟩

/-- **Proposition D.2** (termination and monotonicity of local refinement): starting from any
`S⁽⁰⁾` with `|S⁽⁰⁾| ≤ s`, the add/drop/swap refinement terminates after finitely many accepted
moves (`propD2_wellFounded`) at an output `Ŝ` with `|Ŝ| ≤ s`, `Φ(Ŝ, λ) ≤ Φ(S⁽⁰⁾, λ)`, and
`Φ(Ŝ, λ) ≤ Φ(T, λ)` for every `T ∈ 𝒩_s(Ŝ)`, for any fixed `λ ≥ 0`. -/
theorem propD2_local_refinement {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) {S₀ : Finset ι}
    (hS₀ : S₀.card ≤ s) :
    ∃ S, Relation.ReflTransGen (D.RefineStep lam s) S₀ S ∧ (¬ ∃ T, D.RefineStep lam s S T) ∧
      S.card ≤ s ∧ D.Phi S lam ≤ D.Phi S₀ lam ∧ ∀ T ∈ nbhd s S, D.Phi S lam ≤ D.Phi T lam := by
  obtain ⟨S, hrun, hterm⟩ := D.propD2_exists_terminal hlam s S₀
  have hm := D.propD2_monotone hlam s hrun
  exact ⟨S, hrun, hterm, hm.2 hS₀, hm.1, D.propD2_local_opt hlam s hterm⟩

/-! ### Proposition D.6: exact bilinear formulation -/

/-- The weighted ridge normal equations coordinatewise: for `i ∈ S(w)`,
`(Σ (θ* − θ_λ(w)))_i = λ θ_λ(w)_i / w_i`. -/
theorem Sig_mulVec_sub_weightedRidge_apply {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : i ∈ wSupp w) :
    (D.Sig *ᵥ (D.thetaStar - D.weightedRidge lam w)) i =
      lam * ((w i)⁻¹ * D.weightedRidge lam w i) := by
  have h := congrFun (D.wMat_mulVec_weightedRidge hlam hw) ⟨i, hi⟩
  rw [wMat_mulVec_apply, ← D.mulVec_apply_of_mem_Theta (D.weightedRidge_mem_Theta lam w) hi,
    SigSy_def, vS_apply, vS_apply] at h
  rw [mulVec_sub, Pi.sub_apply, ← h]
  ring

/-- **Proposition D.6** (feasible set of the bilinear program (26) at a fixed weight): for
`λ > 0` and `w ≥ 0` (in particular `w ∈ 𝒲_s`), `(θ, r)` satisfies `r = Σ(θ* − θ)` and
`λ θᵢ = wᵢ rᵢ` for all `i` iff `θ = θ_λ(w)` and `r = Σ(θ* − θ)`. -/
theorem propD6_feasible_iff {lam : ℝ} (hlam : 0 < lam) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (θ r : ι → ℝ) :
    (r = D.Sig *ᵥ (D.thetaStar - θ) ∧ ∀ i, lam * θ i = w i * r i) ↔
      (θ = D.weightedRidge lam w ∧ r = D.Sig *ᵥ (D.thetaStar - θ)) := by
  constructor
  · rintro ⟨hr, hb⟩
    refine ⟨?_, hr⟩
    have hθ : θ ∈ Theta (wSupp w) := by
      refine mem_Theta.mpr fun i hi => ?_
      have hw0 : w i = 0 := by simpa [mem_wSupp] using hi
      have := hb i
      rw [hw0, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hlam.ne'
    refine D.eq_weightedRidge_of_normal hlam.le hw hθ (funext fun i => ?_)
    have hwi : w i ≠ 0 := mem_wSupp.mp i.2
    have hri := congrFun hr i
    rw [mulVec_sub, Pi.sub_apply] at hri
    rw [wMat_mulVec_apply, ← D.mulVec_apply_of_mem_Theta hθ i.2, SigSy_def, vS_apply, vS_apply]
    have h1 : lam * ((w i)⁻¹ * θ i) = r i := by
      rw [← mul_assoc, mul_comm lam, mul_assoc, hb i, ← mul_assoc, inv_mul_cancel₀ hwi,
        one_mul]
    rw [h1, hri]
    ring
  · rintro ⟨rfl, hr⟩
    refine ⟨hr, fun i => ?_⟩
    by_cases hi : i ∈ wSupp w
    · have hwi : w i ≠ 0 := mem_wSupp.mp hi
      rw [hr, D.Sig_mulVec_sub_weightedRidge_apply hlam.le hw hi]
      field_simp
    · have hw0 : w i = 0 := by simpa [mem_wSupp] using hi
      rw [mem_Theta.mp (D.weightedRidge_mem_Theta lam w) i hi, hw0]
      ring

/-- **Proposition D.6** (exact bilinear formulation (26)): for `λ > 0`, the objective values
`MSE_strat(θ, 0)` of the feasible triples `(θ, r, w)` of (26) (`r = Σ(θ* − θ)`,
`λ θᵢ = wᵢ rᵢ`, `w ∈ 𝒲_s`) are exactly the values `MSE_strat(θ_λ(w), 0)`, `w ∈ 𝒲_s`. -/
theorem propD6_bilinear_equiv {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    {v | ∃ θ r w : ι → ℝ, w ∈ Wpoly s ∧ r = D.Sig *ᵥ (D.thetaStar - θ) ∧
        (∀ i, lam * θ i = w i * r i) ∧ v = D.mse0 θ} =
      (fun w => D.mse0 (D.weightedRidge lam w)) '' Wpoly s := by
  ext v
  constructor
  · rintro ⟨θ, r, w, hw, hr, hb, rfl⟩
    have hw0 : ∀ i, 0 ≤ w i := nonneg_of_mem_Wpoly hw
    obtain ⟨rfl, -⟩ := (D.propD6_feasible_iff hlam hw0 θ r).1 ⟨hr, hb⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw0 : ∀ i, 0 ≤ w i := nonneg_of_mem_Wpoly hw
    obtain ⟨hr, hb⟩ := (D.propD6_feasible_iff hlam hw0 (D.weightedRidge lam w)
      (D.Sig *ᵥ (D.thetaStar - D.weightedRidge lam w))).2 ⟨rfl, rfl⟩
    exact ⟨_, _, w, hw, hr, hb, rfl⟩

/-- **Proposition D.6**: the optimal value of the bilinear program (26) is `L^wt_{λ,s}`. -/
theorem propD6_value_eq_Lwt {lam : ℝ} (hlam : 0 < lam) (s : ℕ) :
    sInf {v | ∃ θ r w : ι → ℝ, w ∈ Wpoly (s : ℝ) ∧ r = D.Sig *ᵥ (D.thetaStar - θ) ∧
        (∀ i, lam * θ i = w i * r i) ∧ v = D.mse0 θ} = D.Lwt lam s := by
  rw [D.propD6_bilinear_equiv hlam, Lwt_def]

/-! ### McCormick inequalities (27)–(30) and the bound `|rᵢ| ≤ Rᵢ` -/

omit [Fintype ι] [DecidableEq ι] in
/-- **McCormick inequalities (27)–(30)**: if `0 ≤ wᵢ ≤ 1`, `|rᵢ| ≤ Rᵢ` and `λ θᵢ = wᵢ rᵢ`, then
`λθᵢ ≥ −Rᵢwᵢ`, `λθᵢ ≤ Rᵢwᵢ`, `λθᵢ ≥ rᵢ − Rᵢ(1 − wᵢ)` and `λθᵢ ≤ rᵢ + Rᵢ(1 − wᵢ)`. -/
theorem mccormick_valid {lam θi wi ri Ri : ℝ} (hw0 : 0 ≤ wi) (hw1 : wi ≤ 1) (hr : |ri| ≤ Ri)
    (h : lam * θi = wi * ri) :
    -(Ri * wi) ≤ lam * θi ∧ lam * θi ≤ Ri * wi ∧ ri - Ri * (1 - wi) ≤ lam * θi ∧
      lam * θi ≤ ri + Ri * (1 - wi) := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have h1w : 0 ≤ 1 - wi := by linarith
  rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hw0 (by linarith : 0 ≤ ri + Ri)]
  · nlinarith [mul_nonneg hw0 (by linarith : 0 ≤ Ri - ri)]
  · nlinarith [mul_nonneg h1w (by linarith : 0 ≤ Ri - ri)]
  · nlinarith [mul_nonneg h1w (by linarith : 0 ≤ ri + Ri)]

omit [Fintype ι] [DecidableEq ι] in
/-- Cauchy–Schwarz for a positive semidefinite form: `(xᵀAy)² ≤ (xᵀAx)(yᵀAy)` when `xᵀAx > 0`. -/
theorem sq_dotProduct_mulVec_le {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (x y : n → ℝ) (hx : 0 < qf A x) : (x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ qf A x * qf A y := by
  set a := qf A x
  set b := x ⬝ᵥ (A *ᵥ y)
  set t := -b / a
  have h := qf_nonneg hA (y + t • x)
  rw [qf_add_smul (posSemidef_isSymm hA), dotProduct_mulVec_comm (posSemidef_isSymm hA) y x]
    at h
  have ht : t * a = -b := by
    simp only [t]
    field_simp
  have h2 : 0 ≤ a * (qf A y + 2 * t * b + t ^ 2 * a) := mul_nonneg hx.le h
  have e : a * (qf A y + 2 * t * b + t ^ 2 * a) = a * qf A y + 2 * (t * a) * b + (t * a) ^ 2 :=
    by ring
  rw [e, ht] at h2
  nlinarith

/-- The residual bound of Appendix D.6: if `(θ − θ*)ᵀ Σ (θ − θ*) ≤ B₀ := θ*ᵀ Σ θ*`, then
`|(Σ(θ* − θ))ᵢ| ≤ Rᵢ := √(Σᵢᵢ B₀)` (Cauchy–Schwarz for the `Σ` inner product). -/
theorem abs_r_le_of_pred_le {θ : ι → ℝ} (h : qf D.Sig (θ - D.thetaStar) ≤ qf D.Sig D.thetaStar)
    (i : ι) :
    |(D.Sig *ᵥ (D.thetaStar - θ)) i| ≤ Real.sqrt (D.Sig i i * qf D.Sig D.thetaStar) := by
  apply Real.abs_le_sqrt
  have he : qf D.Sig (Pi.single i 1) = D.Sig i i := by
    simp [qf_def]
  have hpos : 0 < qf D.Sig (Pi.single i 1) :=
    qf_pos D.Sig_posDef (by simp)
  have hcs := sq_dotProduct_mulVec_le D.Sig_posDef.posSemidef (Pi.single i 1)
    (D.thetaStar - θ) hpos
  rw [single_one_dotProduct, he] at hcs
  rw [he] at hpos
  have hq : qf D.Sig (D.thetaStar - θ) = qf D.Sig (θ - D.thetaStar) := by
    rw [← neg_sub, qf_neg]
  rw [hq] at hcs
  nlinarith

/-- `θ_λ(0) = 0`. -/
theorem weightedRidge_zero (lam : ℝ) : D.weightedRidge lam 0 = 0 := by
  funext i
  rw [weightedRidge_def, extend_apply_not_mem _ _ (by simp [mem_wSupp]), Pi.zero_apply]

omit [DecidableEq ι] in
/-- `0 ∈ 𝒲_s` for `s ≥ 0`. -/
theorem zero_mem_Wpoly {s : ℝ} (hs : 0 ≤ s) : (0 : ι → ℝ) ∈ Wpoly s :=
  mem_Wpoly.mpr ⟨fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hs⟩

/-- Every weighted ridge fit has prediction error at most `B₀ = θ*ᵀ Σ θ*` (`θ = 0` is feasible
for (10)). -/
theorem weightedRidge_pred_le {lam : ℝ} (hlam : 0 ≤ lam) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    qf D.Sig (D.weightedRidge lam w - D.thetaStar) ≤ qf D.Sig D.thetaStar := by
  obtain ⟨-, hmin, -⟩ := D.weightedRidge_isMinOn hlam hw
  have h := isMinOn_iff.mp hmin 0
    (show (0 : ι → ℝ) ∈ {θ | wFeasible w θ} from fun _ _ => rfl)
  rw [wObj_def, wObj_def, zero_sub, qf_neg] at h
  have hp0 : wPenalty w 0 = 0 := by simp [wPenalty_def]
  rw [hp0] at h
  nlinarith [wPenalty_nonneg hw (D.weightedRidge lam w)]

/-- Appendix D.6 (`λ > 0`): since `w = 0` is feasible and gives `θ = 0`, any minimiser `w̄` of the
weighted relaxation over `𝒲_s` has prediction error `(θ − θ*)ᵀ Σ (θ − θ*) ≤ B₀`, hence
`|rᵢ| ≤ Rᵢ = √(Σᵢᵢ B₀)` for `θ = θ_λ(w̄)`, `r = Σ(θ* − θ)`. -/
theorem pred_le_of_isMinOn {lam s : ℝ} (_hlam : 0 < lam) (hs : 0 ≤ s) {w : ι → ℝ}
    (hmin : IsMinOn (fun w => D.mse0 (D.weightedRidge lam w)) (Wpoly s) w) :
    qf D.Sig (D.weightedRidge lam w - D.thetaStar) ≤ qf D.Sig D.thetaStar ∧
      ∀ i, |(D.Sig *ᵥ (D.thetaStar - D.weightedRidge lam w)) i| ≤
        Real.sqrt (D.Sig i i * qf D.Sig D.thetaStar) := by
  have h := isMinOn_iff.mp hmin 0 (zero_mem_Wpoly hs)
  rw [D.weightedRidge_zero, mse0_def, mse0_def, zero_sub, qf_neg, qf_zero_right] at h
  have hB : qf D.Sig (D.weightedRidge lam w - D.thetaStar) ≤ qf D.Sig D.thetaStar := by
    nlinarith [sq_nonneg (qf D.K (D.weightedRidge lam w))]
  exact ⟨hB, D.abs_r_le_of_pred_le hB⟩

end StratData

end Papers.arxiv_2606_18867
