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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The probabilistic model (Section 2 and Appendix A)

A `Population ι` is a probability distribution `P_{X,Y}` of a feature vector `X ∈ ℝ^ι` and an
outcome `Y ∈ ℝ` with finite second moments, centred (`E[X] = 0`, `E[Y] = 0`) and with positive
definite feature covariance `Σ = E[X Xᵀ]`. We define

* `Σ`, `Σ_xy = E[X Y]`, the projection parameter `θ* = Σ⁻¹ E[X Y]` (1), the residual
  `ε = Y − θ*ᵀ X` and `σ² = E[ε²]`;
* the organisation's objective and best-response set (2), and the best response `H⁻¹ θ`;
* the strategic MSE (3) and the benchmarks `OPT` (4), `OPT~`, `OPT~(S)`;
* the bridge `toData H hH : StratData ι` to the algebraic core, with `K = H⁻¹`.

We prove the projection decomposition (Lemma A.2), the best-response formula (Lemma A.3), the
strategic MSE identity (16) (Lemma A.4), the strategic optimum characterisation (Lemma A.1),
and the population form of the closed form of support-restricted ridge (Lemma A.5).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix MeasureTheory

/-- The population model of Section 2: a probability distribution of `(X, Y) ∈ ℝ^ι × ℝ` with
finite second moments, `E[X] = 0`, `E[Y] = 0` and feature covariance `Σ = E[X Xᵀ] ≻ 0`. -/
structure Population (ι : Type*) [Fintype ι] where
  /-- The joint law `P_{X,Y}`; a point is `z = (x, y)`. -/
  P : Measure ((ι → ℝ) × ℝ)
  /-- `P_{X,Y}` is a probability measure. -/
  [isProb : IsProbabilityMeasure P]
  /-- Finite second moments of the features. -/
  memLp_X : ∀ i, MemLp (fun z : (ι → ℝ) × ℝ => z.1 i) 2 P
  /-- Finite second moment of the outcome. -/
  memLp_Y : MemLp (fun z : (ι → ℝ) × ℝ => z.2) 2 P
  /-- Centering `E[X] = 0`. -/
  mean_X : ∀ i, ∫ z, z.1 i ∂P = 0
  /-- Centering `E[Y] = 0`. -/
  mean_Y : ∫ z, z.2 ∂P = 0
  /-- `Σ = E[X Xᵀ] ≻ 0`. -/
  cov_posDef : (Matrix.of fun i j => ∫ z, z.1 i * z.1 j ∂P).PosDef

attribute [instance] Population.isProb

namespace Population

variable {ι : Type*} [Fintype ι] (M : Population ι)

/-! ### Moments -/

/-- The feature covariance `Σ = E[X Xᵀ]`. -/
def Sig : Matrix ι ι ℝ := Matrix.of fun i j => ∫ z, z.1 i * z.1 j ∂M.P

theorem Sig_def : M.Sig = Matrix.of fun i j => ∫ z, z.1 i * z.1 j ∂M.P := (rfl)

theorem Sig_apply (i j : ι) : M.Sig i j = ∫ z, z.1 i * z.1 j ∂M.P := (rfl)

theorem Sig_posDef : M.Sig.PosDef := M.cov_posDef

theorem Sig_isSymm : M.Sig.IsSymm := posDef_isSymm M.Sig_posDef

/-- The cross moment `Σ_xy = E[X Y]`. -/
def Sxy : ι → ℝ := fun i => ∫ z, z.1 i * z.2 ∂M.P

theorem Sxy_def (i : ι) : M.Sxy i = ∫ z, z.1 i * z.2 ∂M.P := (rfl)

/-- The second moment `E[Y²]`. -/
def EYsq : ℝ := ∫ z, z.2 ^ 2 ∂M.P

theorem EYsq_def : M.EYsq = ∫ z, z.2 ^ 2 ∂M.P := (rfl)

theorem integrable_X (i : ι) : Integrable (fun z : (ι → ℝ) × ℝ => z.1 i) M.P :=
  (M.memLp_X i).integrable one_le_two

theorem integrable_Y : Integrable (fun z : (ι → ℝ) × ℝ => z.2) M.P :=
  M.memLp_Y.integrable one_le_two

theorem integrable_XX (i j : ι) : Integrable (fun z : (ι → ℝ) × ℝ => z.1 i * z.1 j) M.P :=
  (M.memLp_X i).integrable_mul (M.memLp_X j)

theorem integrable_XY (i : ι) : Integrable (fun z : (ι → ℝ) × ℝ => z.1 i * z.2) M.P :=
  (M.memLp_X i).integrable_mul M.memLp_Y

theorem integrable_YY : Integrable (fun z : (ι → ℝ) × ℝ => z.2 ^ 2) M.P := by
  have h : Integrable (fun z : (ι → ℝ) × ℝ => z.2 * z.2) M.P :=
    M.memLp_Y.integrable_mul M.memLp_Y
  simpa [sq] using h

theorem integrable_dot (θ : ι → ℝ) : Integrable (fun z : (ι → ℝ) × ℝ => θ ⬝ᵥ z.1) M.P := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ => (M.integrable_X i).const_mul _

theorem integral_dot (θ : ι → ℝ) : ∫ z, θ ⬝ᵥ z.1 ∂M.P = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => (M.integrable_X i).const_mul _]
  simp [integral_const_mul, M.mean_X]

omit [Fintype ι] in
/-- Linearity of the integral for the specific combination used in `integral_sq_affine`. -/
theorem integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (k : ℝ) :
    ∫ z, (f₁ z - 2 * f₂ z + f₃ z + f₄ z - f₅ z + k) ∂μ =
      ∫ z, f₁ z ∂μ - 2 * ∫ z, f₂ z ∂μ + ∫ z, f₃ z ∂μ + ∫ z, f₄ z ∂μ - ∫ z, f₅ z ∂μ + k := by
  have g₁ : Integrable (fun z => f₁ z - 2 * f₂ z) μ := h₁.sub (h₂.const_mul 2)
  have g₂ : Integrable (fun z => f₁ z - 2 * f₂ z + f₃ z) μ := g₁.add h₃
  have g₃ : Integrable (fun z => f₁ z - 2 * f₂ z + f₃ z + f₄ z) μ := g₂.add h₄
  have g₄ : Integrable (fun z => f₁ z - 2 * f₂ z + f₃ z + f₄ z - f₅ z) μ := g₃.sub h₅
  rw [integral_add g₄ (integrable_const k), integral_sub g₃ h₅, integral_add g₂ h₄,
    integral_add g₁ h₃, integral_sub h₁ (h₂.const_mul 2), integral_const_mul]
  simp

/-- **Key second-moment identity**: `E[(θᵀX − Y + c)²] = θᵀΣθ − 2 θᵀ E[XY] + E[Y²] + c²`
(the cross terms with the constant `c` vanish by centering). -/
theorem integral_sq_affine (θ : ι → ℝ) (c : ℝ) :
    ∫ z, (θ ⬝ᵥ z.1 - z.2 + c) ^ 2 ∂M.P =
      qf M.Sig θ - 2 * (θ ⬝ᵥ M.Sxy) + M.EYsq + c ^ 2 := by
  have hpt : ∀ z : (ι → ℝ) × ℝ, (θ ⬝ᵥ z.1 - z.2 + c) ^ 2 =
      ∑ i, ∑ j, θ i * θ j * (z.1 i * z.1 j) - 2 * ∑ i, θ i * (z.1 i * z.2) + z.2 ^ 2 +
        2 * c * (θ ⬝ᵥ z.1) - 2 * c * z.2 + c ^ 2 := by
    intro z
    have h1 : ∑ i, ∑ j, θ i * θ j * (z.1 i * z.1 j) = (θ ⬝ᵥ z.1) ^ 2 := by
      rw [sq, dotProduct, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, θ i * (z.1 i * z.2) = (θ ⬝ᵥ z.1) * z.2 := by
      rw [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    ring
  have hA : Integrable (fun z : (ι → ℝ) × ℝ => ∑ i, ∑ j, θ i * θ j * (z.1 i * z.1 j)) M.P :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (M.integrable_XX i j).const_mul _
  have hB : Integrable (fun z : (ι → ℝ) × ℝ => ∑ i, θ i * (z.1 i * z.2)) M.P :=
    integrable_finsetSum _ fun i _ => (M.integrable_XY i).const_mul _
  have hC := M.integrable_YY
  have hD := (M.integrable_dot θ).const_mul (2 * c)
  have hE := M.integrable_Y.const_mul (2 * c)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [integral_comb hA hB hC hD hE, integral_const_mul, integral_const_mul, integral_dot,
    M.mean_Y, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (M.integrable_XX i j).const_mul _,
    integral_finsetSum _ fun i _ => (M.integrable_XY i).const_mul _]
  simp only [integral_finsetSum _ fun j _ => (M.integrable_XX _ j).const_mul _,
    integral_const_mul]
  rw [qf_def, EYsq_def]
  simp only [dotProduct, mulVec, Sig_apply, Sxy_def, Finset.mul_sum]
  have : ∑ i, ∑ j, θ i * θ j * ∫ z, z.1 i * z.1 j ∂M.P =
      ∑ i, ∑ j, θ i * ((∫ z, z.1 i * z.1 j ∂M.P) * θ j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

variable [DecidableEq ι]

/-! ### The projection parameter and the residual -/

/-- The best-linear-projection coefficient `θ* = Σ⁻¹ E[X Y]` (the minimiser of (1), see
`thetaStar_isMinOn`). -/
def thetaStar : ι → ℝ := M.Sig⁻¹ *ᵥ M.Sxy

theorem thetaStar_def : M.thetaStar = M.Sig⁻¹ *ᵥ M.Sxy := (rfl)

theorem Sig_det_isUnit : IsUnit M.Sig.det := M.Sig_posDef.isUnit.map Matrix.detMonoidHom

/-- The normal equations `Σ θ* = E[X Y]`. -/
theorem Sig_mulVec_thetaStar : M.Sig *ᵥ M.thetaStar = M.Sxy := by
  rw [thetaStar, mulVec_mulVec, mul_nonsing_inv _ M.Sig_det_isUnit, one_mulVec]

/-- The projection residual `ε = Y − θ*ᵀ X`. -/
def eps (z : (ι → ℝ) × ℝ) : ℝ := z.2 - M.thetaStar ⬝ᵥ z.1

theorem eps_def (z : (ι → ℝ) × ℝ) : M.eps z = z.2 - M.thetaStar ⬝ᵥ z.1 := (rfl)

/-- The residual variance `σ² = E[ε²]`. -/
def sigmaSq : ℝ := ∫ z, (M.eps z) ^ 2 ∂M.P

theorem sigmaSq_def : M.sigmaSq = ∫ z, (M.eps z) ^ 2 ∂M.P := (rfl)

omit [DecidableEq ι] in
/-- The objective `E[(Y − θᵀX)²]` of the projection problem (1). -/
def projRisk (θ : ι → ℝ) : ℝ := ∫ z, (z.2 - θ ⬝ᵥ z.1) ^ 2 ∂M.P

omit [DecidableEq ι] in
theorem projRisk_def (θ : ι → ℝ) : M.projRisk θ = ∫ z, (z.2 - θ ⬝ᵥ z.1) ^ 2 ∂M.P := (rfl)

theorem sigmaSq_eq : M.sigmaSq = M.EYsq - qf M.Sig M.thetaStar := by
  have h := M.integral_sq_affine M.thetaStar 0
  have hc : ∀ z : (ι → ℝ) × ℝ, (M.eps z) ^ 2 = (M.thetaStar ⬝ᵥ z.1 - z.2 + 0) ^ 2 := by
    intro z
    rw [eps_def]
    ring
  rw [sigmaSq_def, integral_congr_ae (Filter.Eventually.of_forall hc), h, qf_def M.Sig,
    M.Sig_mulVec_thetaStar]
  ring

/-- The population squared error of an affine predictor:
`E[(θᵀX − Y + c)²] = (θ − θ*)ᵀ Σ (θ − θ*) + c² + σ²`. -/
theorem integral_sq_affine_eq (θ : ι → ℝ) (c : ℝ) :
    ∫ z, (θ ⬝ᵥ z.1 - z.2 + c) ^ 2 ∂M.P = qf M.Sig (θ - M.thetaStar) + c ^ 2 + M.sigmaSq := by
  rw [M.integral_sq_affine, M.sigmaSq_eq, qf_sub M.Sig_isSymm, M.Sig_mulVec_thetaStar]
  ring

/-- **Lemma A.2** (projection decomposition): `E[ε] = 0`, `E[X ε] = 0`, and for every `θ`,
`E[(Y − θᵀX)²] = (θ − θ*)ᵀ Σ (θ − θ*) + σ²`. -/
theorem lemA2_projection_decomposition :
    ∫ z, M.eps z ∂M.P = 0 ∧ (∀ i, ∫ z, z.1 i * M.eps z ∂M.P = 0) ∧
      ∀ θ, M.projRisk θ = qf M.Sig (θ - M.thetaStar) + M.sigmaSq := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [eps_def]
    rw [integral_sub M.integrable_Y (M.integrable_dot _), M.mean_Y, M.integral_dot, sub_zero]
  · intro i
    have hpt : ∀ z : (ι → ℝ) × ℝ, z.1 i * M.eps z =
        z.1 i * z.2 - ∑ j, M.thetaStar j * (z.1 i * z.1 j) := by
      intro z
      rw [eps_def, dotProduct, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub (M.integrable_XY i)
        (integrable_finsetSum _ fun j _ => (M.integrable_XX i j).const_mul _),
      integral_finsetSum _ fun j _ => (M.integrable_XX i j).const_mul _]
    simp only [integral_const_mul]
    have h := congrFun M.Sig_mulVec_thetaStar i
    rw [mulVec, dotProduct] at h
    rw [← Sxy_def, ← h]
    simp only [Sig_apply]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro θ
    have hc : ∀ z : (ι → ℝ) × ℝ, (z.2 - θ ⬝ᵥ z.1) ^ 2 = (θ ⬝ᵥ z.1 - z.2 + 0) ^ 2 := by
      intro z
      ring
    rw [projRisk_def, integral_congr_ae (Filter.Eventually.of_forall hc),
      M.integral_sq_affine_eq]
    ring

/-- `θ*` minimises the projection objective (1). -/
theorem thetaStar_isMinOn : IsMinOn M.projRisk Set.univ M.thetaStar := by
  rw [isMinOn_iff]
  intro θ _
  obtain ⟨-, -, hdec⟩ := M.lemA2_projection_decomposition
  rw [hdec, hdec, sub_self, qf_zero_right]
  have := qf_nonneg M.Sig_posDef.posSemidef (θ - M.thetaStar)
  linarith

/-- (1): `θ*` is the unique minimiser of the projection objective. -/
theorem thetaStar_unique {θ : ι → ℝ} (h : IsMinOn M.projRisk Set.univ θ) :
    θ = M.thetaStar := by
  have h1 : M.projRisk θ ≤ M.projRisk M.thetaStar := h (Set.mem_univ _)
  obtain ⟨-, -, hdec⟩ := M.lemA2_projection_decomposition
  rw [hdec, hdec, sub_self, qf_zero_right] at h1
  have h2 := qf_nonneg M.Sig_posDef.posSemidef (θ - M.thetaStar)
  have h3 : qf M.Sig (θ - M.thetaStar) = 0 := by linarith
  rwa [qf_eq_zero_iff M.Sig_posDef, sub_eq_zero] at h3

/-- (1): `argmin_θ E[(Y − θᵀX)²] = {θ*}`. -/
theorem eq1_argmin_projRisk : {θ | IsMinOn M.projRisk Set.univ θ} = {M.thetaStar} := by
  ext θ
  exact ⟨fun h => M.thetaStar_unique h, fun h => h ▸ M.thetaStar_isMinOn⟩

/-! ### The bridge to the algebraic core -/

/-- The population data `(Σ, K = H⁻¹, θ*, σ²)` of the model, for a cost matrix `H ≻ 0`. -/
def toData (H : Matrix ι ι ℝ) (hH : H.PosDef) : StratData ι where
  Sig := M.Sig
  K := H⁻¹
  thetaStar := M.thetaStar
  sigmaSq := M.sigmaSq
  Sig_posDef := M.Sig_posDef
  K_posDef := hH.inv

variable {M}

@[simp] theorem toData_Sig {H : Matrix ι ι ℝ} (hH : H.PosDef) : (M.toData H hH).Sig = M.Sig :=
  (rfl)

@[simp] theorem toData_K {H : Matrix ι ι ℝ} (hH : H.PosDef) : (M.toData H hH).K = H⁻¹ := (rfl)

@[simp] theorem toData_thetaStar {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    (M.toData H hH).thetaStar = M.thetaStar := (rfl)

@[simp] theorem toData_sigmaSq {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    (M.toData H hH).sigmaSq = M.sigmaSq := (rfl)

variable (M)

/-! ### The organisation's best response (2) -/

omit [DecidableEq ι] in
/-- The organisation's objective `θᵀ(x + a) + b − ½ aᵀ H a` in (2). -/
def orgObj (H : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) (x a : ι → ℝ) : ℝ :=
  θ ⬝ᵥ (x + a) + b - (1 / 2) * qf H a

omit [DecidableEq ι] in
theorem orgObj_def (H : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) (x a : ι → ℝ) :
    orgObj H θ b x a = θ ⬝ᵥ (x + a) + b - (1 / 2) * qf H a := (rfl)

omit [DecidableEq ι] in
/-- The best-response set `argmax_a {θᵀ(x + a) + b − ½ aᵀ H a}` of (2). -/
def bestResponseSet (H : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) (x : ι → ℝ) : Set (ι → ℝ) :=
  {a | ∀ a', orgObj H θ b x a' ≤ orgObj H θ b x a}

omit [DecidableEq ι] in
theorem mem_bestResponseSet {H : Matrix ι ι ℝ} {θ : ι → ℝ} {b : ℝ} {x a : ι → ℝ} :
    a ∈ bestResponseSet H θ b x ↔ ∀ a', orgObj H θ b x a' ≤ orgObj H θ b x a := (Iff.rfl)

/-- The best response `a*(θ) = H⁻¹ θ`. -/
def bestResponse (H : Matrix ι ι ℝ) (θ : ι → ℝ) : ι → ℝ := H⁻¹ *ᵥ θ

theorem bestResponse_def (H : Matrix ι ι ℝ) (θ : ι → ℝ) : bestResponse H θ = H⁻¹ *ᵥ θ := (rfl)

/-- Completing the square in the organisation's objective. -/
theorem orgObj_eq {H : Matrix ι ι ℝ} (hH : H.PosDef) (θ : ι → ℝ) (b : ℝ) (x a : ι → ℝ) :
    orgObj H θ b x a =
      orgObj H θ b x (bestResponse H θ) - (1 / 2) * qf H (a - bestResponse H θ) := by
  have hu : IsUnit H.det := hH.isUnit.map Matrix.detMonoidHom
  have hHa : H *ᵥ bestResponse H θ = θ := by
    rw [bestResponse, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  rw [orgObj_def, orgObj_def, qf_sub (posDef_isSymm hH), hHa, qf_def H (bestResponse H θ), hHa,
    dotProduct_add, dotProduct_add, dotProduct_comm a θ, dotProduct_comm (bestResponse H θ) θ]
  ring

/-- **Lemma A.3** (organisation's best response): for `H ≻ 0` the best response in (2) is
unique and equals `a*(x; θ) = H⁻¹ θ`, independently of `x` and `b`. -/
theorem lemA3_bestResponseSet_eq {H : Matrix ι ι ℝ} (hH : H.PosDef) (θ : ι → ℝ) (b : ℝ)
    (x : ι → ℝ) : bestResponseSet H θ b x = {H⁻¹ *ᵥ θ} := by
  ext a
  rw [mem_bestResponseSet, Set.mem_singleton_iff, ← bestResponse_def]
  constructor
  · intro h
    have h1 := h (bestResponse H θ)
    rw [orgObj_eq hH θ b x a] at h1
    have h2 : qf H (a - bestResponse H θ) = 0 := by
      have := qf_nonneg hH.posSemidef (a - bestResponse H θ)
      linarith
    rwa [qf_eq_zero_iff hH, sub_eq_zero] at h2
  · rintro rfl a'
    rw [orgObj_eq hH θ b x a']
    have := qf_nonneg hH.posSemidef (a' - bestResponse H θ)
    linarith

/-! ### The strategic MSE (3) and the benchmarks -/

/-- The strategic MSE `E[(θᵀ(X + a*(θ)) + b − Y)²]` (3). -/
def mseStrat (H : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) : ℝ :=
  ∫ z, (θ ⬝ᵥ (z.1 + bestResponse H θ) + b - z.2) ^ 2 ∂M.P

theorem mseStrat_def (H : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) :
    M.mseStrat H θ b = ∫ z, (θ ⬝ᵥ (z.1 + bestResponse H θ) + b - z.2) ^ 2 ∂M.P := (rfl)

/-- (3) with an arbitrary best-response selection: if `a x` is a best response for every `x`,
the post-response MSE is `mseStrat H θ b`. -/
theorem mseStrat_eq_of_bestResponse {H : Matrix ι ι ℝ} (hH : H.PosDef) (θ : ι → ℝ) (b : ℝ)
    (a : (ι → ℝ) → ι → ℝ) (ha : ∀ x, a x ∈ bestResponseSet H θ b x) :
    ∫ z, (θ ⬝ᵥ (z.1 + a z.1) + b - z.2) ^ 2 ∂M.P = M.mseStrat H θ b := by
  have : ∀ x, a x = bestResponse H θ := fun x => by
    have := ha x
    rwa [lemA3_bestResponseSet_eq hH, Set.mem_singleton_iff] at this
  simp only [this, mseStrat_def]

/-- **Lemma A.4** (strategic MSE identity (16)):
`MSE_strat(θ, b) = (θ − θ*)ᵀ Σ (θ − θ*) + (b + θᵀ H⁻¹ θ)² + σ²`. -/
theorem lemA4_mseStrat_eq {H : Matrix ι ι ℝ} (hH : H.PosDef) (θ : ι → ℝ) (b : ℝ) :
    M.mseStrat H θ b = (M.toData H hH).mse θ b := by
  have hc : ∀ z : (ι → ℝ) × ℝ, (θ ⬝ᵥ (z.1 + bestResponse H θ) + b - z.2) ^ 2 =
      (θ ⬝ᵥ z.1 - z.2 + (b + qf H⁻¹ θ)) ^ 2 := by
    intro z
    rw [dotProduct_add, qf_def, bestResponse_def]
    ring
  rw [mseStrat_def, integral_congr_ae (Filter.Eventually.of_forall hc),
    M.integral_sq_affine_eq, StratData.mse_def]
  simp

/-- The strategic optimum `OPT = min_{θ, b} MSE_strat(θ, b)` (4). -/
def OPT (H : Matrix ι ι ℝ) : ℝ := sInf (Set.range fun p : (ι → ℝ) × ℝ => M.mseStrat H p.1 p.2)

theorem OPT_def (H : Matrix ι ι ℝ) :
    M.OPT H = sInf (Set.range fun p : (ι → ℝ) × ℝ => M.mseStrat H p.1 p.2) := (rfl)

/-- The zero-intercept benchmark `OPT~ = min_θ MSE_strat(θ, 0)`. -/
def OPTt (H : Matrix ι ι ℝ) : ℝ := sInf (Set.range fun θ => M.mseStrat H θ 0)

theorem OPTt_def (H : Matrix ι ι ℝ) : M.OPTt H = sInf (Set.range fun θ => M.mseStrat H θ 0) :=
  (rfl)

/-- The support-restricted benchmark `OPT~(S) = min_{θ ∈ Θ(S)} MSE_strat(θ, 0)`. -/
def OPTtS (H : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  sInf ((fun θ => M.mseStrat H θ 0) '' Theta S)

theorem OPTtS_def (H : Matrix ι ι ℝ) (S : Finset ι) :
    M.OPTtS H S = sInf ((fun θ => M.mseStrat H θ 0) '' Theta S) := (rfl)

theorem mseStrat_zero_eq {H : Matrix ι ι ℝ} (hH : H.PosDef) (θ : ι → ℝ) :
    M.mseStrat H θ 0 = (M.toData H hH).mse0 θ := by
  rw [lemA4_mseStrat_eq _ hH, StratData.mse0_def, StratData.mse_def, zero_add]

/-- The population `OPT` is the core `OPT` of `toData H hH`. -/
theorem OPT_eq_core {H : Matrix ι ι ℝ} (hH : H.PosDef) : M.OPT H = (M.toData H hH).OPT := by
  rw [OPT_def, StratData.OPT_def]
  simp only [M.lemA4_mseStrat_eq hH]

/-- The population `OPT~` is the core `OPT~` of `toData H hH`. -/
theorem OPTt_eq_core {H : Matrix ι ι ℝ} (hH : H.PosDef) : M.OPTt H = (M.toData H hH).OPTt := by
  rw [OPTt_def, StratData.OPTt_def]
  simp only [M.mseStrat_zero_eq hH]

/-- The population `OPT~(S)` is the core `OPT~(S)` of `toData H hH`. -/
theorem OPTtS_eq_core {H : Matrix ι ι ℝ} (hH : H.PosDef) (S : Finset ι) :
    M.OPTtS H S = (M.toData H hH).OPTtS S := by
  rw [OPTtS_def, StratData.OPTtS_def]
  simp only [M.mseStrat_zero_eq hH]

/-- **Lemma A.1** (strategic optimum characterisation): the strategic optimum (4) is attained at
`(θ*, −θ*ᵀ H⁻¹ θ*)` … -/
theorem lemA1_isMinOn {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    IsMinOn (fun p : (ι → ℝ) × ℝ => M.mseStrat H p.1 p.2) Set.univ
      (M.thetaStar, -qf H⁻¹ M.thetaStar) := by
  rw [isMinOn_iff]
  intro p _
  dsimp only
  rw [M.lemA4_mseStrat_eq hH, M.lemA4_mseStrat_eq hH]
  refine le_of_eq_of_le ?_ ((M.toData H hH).sigmaSq_le_mse p.1 p.2)
  rw [StratData.mse_def]
  simp [qf_zero_right]

/-- … and its value is `OPT = σ²` (**Lemma A.1**). -/
theorem lemA1_OPT_eq {H : Matrix ι ι ℝ} (hH : H.PosDef) : M.OPT H = M.sigmaSq := by
  have hval : M.mseStrat H M.thetaStar (-qf H⁻¹ M.thetaStar) = M.sigmaSq := by
    rw [M.lemA4_mseStrat_eq hH, StratData.mse_def]
    simp [qf_zero_right]
  rw [OPT_def]
  refine IsLeast.csInf_eq ⟨⟨(M.thetaStar, -qf H⁻¹ M.thetaStar), hval⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [← hval]
  exact M.lemA1_isMinOn hH (Set.mem_univ p)

/-! ### Lemma A.5 in population form -/

omit [DecidableEq ι] in
/-- The population objective of the support-restricted ridge program (7),
`E[(Y − θᵀX − b)²] + λ ‖θ‖²`. -/
def ridgeRisk (lam : ℝ) (θ : ι → ℝ) (b : ℝ) : ℝ :=
  ∫ z, (z.2 - θ ⬝ᵥ z.1 - b) ^ 2 ∂M.P + lam * (θ ⬝ᵥ θ)

omit [DecidableEq ι] in
theorem ridgeRisk_def (lam : ℝ) (θ : ι → ℝ) (b : ℝ) :
    M.ridgeRisk lam θ b = ∫ z, (z.2 - θ ⬝ᵥ z.1 - b) ^ 2 ∂M.P + lam * (θ ⬝ᵥ θ) := (rfl)

/-- The population ridge objective is the core `ridgeObj` (for any cost matrix `H ≻ 0`, on
which it does not depend). -/
theorem ridgeRisk_eq {H : Matrix ι ι ℝ} (hH : H.PosDef) (lam : ℝ) (θ : ι → ℝ) (b : ℝ) :
    M.ridgeRisk lam θ b = (M.toData H hH).ridgeObj lam θ b := by
  have hc : ∀ z : (ι → ℝ) × ℝ, (z.2 - θ ⬝ᵥ z.1 - b) ^ 2 = (θ ⬝ᵥ z.1 - z.2 + b) ^ 2 := by
    intro z
    ring
  rw [ridgeRisk_def, integral_congr_ae (Filter.Eventually.of_forall hc),
    M.integral_sq_affine_eq, StratData.ridgeObj_def, StratData.lsObj_def]
  simp

/-- The support-restricted ridge estimator `θ^OR(S, λ)` does not depend on the cost matrix. -/
theorem thetaORS_toData_indep {H H' : Matrix ι ι ℝ} (hH : H.PosDef) (hH' : H'.PosDef)
    (S : Finset ι) (lam : ℝ) :
    (M.toData H hH).thetaORS S lam = (M.toData H' hH').thetaORS S lam := by
  simp only [StratData.thetaORS_def, StratData.thetaORSS_def, StratData.SigSy_def,
    toData_Sig, toData_thetaStar]

/-- **Lemma A.5** (population form): for `λ ≥ 0`, `(θ^OR(S, λ), 0)` minimises
`E[(Y − θᵀX − b)²] + λ ‖θ‖²` over `Θ(S) × ℝ`. -/
theorem lemA5_thetaORS_isMinOn {H : Matrix ι ι ℝ} (hH : H.PosDef) (S : Finset ι) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsMinOn (fun p : (ι → ℝ) × ℝ => M.ridgeRisk lam p.1 p.2) (Theta S ×ˢ Set.univ)
      ((M.toData H hH).thetaORS S lam, 0) := by
  have h := (M.toData H hH).lemA5_thetaORS_isMinOn S hlam
  intro p hp
  have := h hp
  simp only [Set.mem_ofPred_eq] at this ⊢
  rwa [M.ridgeRisk_eq hH, M.ridgeRisk_eq hH]

/-- **Lemma A.5** (population form, uniqueness): the minimiser is unique; in particular the
optimal intercept is `0`. -/
theorem lemA5_thetaORS_unique {H : Matrix ι ι ℝ} (hH : H.PosDef) (S : Finset ι) {lam : ℝ}
    (hlam : 0 ≤ lam) {θ : ι → ℝ} {b : ℝ} (hθ : θ ∈ Theta S)
    (h : M.ridgeRisk lam θ b ≤ M.ridgeRisk lam ((M.toData H hH).thetaORS S lam) 0) :
    θ = (M.toData H hH).thetaORS S lam ∧ b = 0 := by
  rw [M.ridgeRisk_eq hH, M.ridgeRisk_eq hH] at h
  exact (M.toData H hH).lemA5_thetaORS_unique S hlam hθ h

end Population

/-! ### Non-vacuity -/

/-- The point `(x, y) = ((1), 1)` of `ℝ¹ × ℝ`. -/
def examplePoint : (Fin 1 → ℝ) × ℝ := (fun _ => 1, 1)

/-- A concrete population on `ℝ¹ × ℝ`: `P = ½ (δ_{(1,1)} + δ_{(−1,−1)})`. -/
def examplePopulation : Population (Fin 1) where
  P := (2⁻¹ : ENNReal) • (Measure.dirac examplePoint + Measure.dirac (-examplePoint))
  isProb := ⟨by
    simp [add_apply, ENNReal.inv_two_add_inv_two]⟩
  memLp_X i := by
    refine (MemLp.add_measure (memLp_dirac (by simp)) (memLp_dirac (by simp))).smul_measure
      (by simp)
  memLp_Y := by
    refine (MemLp.add_measure (memLp_dirac (by simp)) (memLp_dirac (by simp))).smul_measure
      (by simp)
  mean_X i := by
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp [examplePoint]
  mean_Y := by
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp [examplePoint]
  cov_posDef := by
    have : (Matrix.of fun i j : Fin 1 => ∫ z, z.1 i * z.1 j ∂((2⁻¹ : ENNReal) •
        (Measure.dirac examplePoint + Measure.dirac (-examplePoint)))) = 1 := by
      ext i j
      rw [of_apply, integral_smul_measure,
        integral_add_measure (integrable_dirac (by simp [examplePoint]))
        (integrable_dirac (by simp [examplePoint])), integral_dirac, integral_dirac]
      fin_cases i; fin_cases j
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, examplePoint, Fin.zero_eta, Fin.isValue,
          mul_one, Prod.neg_mk, Pi.neg_apply, mul_neg, neg_neg, smul_eq_mul, one_apply_eq]
      norm_num
    rw [this]
    exact PosDef.one

/-! ### A two-feature population with positive residual variance -/

/-- The symmetric six-point measure `δ_a + δ_{−a} + δ_b + δ_{−b} + δ_c + δ_{−c}` on
`ℝ² × ℝ` (unnormalized). -/
def sixDirac (a b c : (Fin 2 → ℝ) × ℝ) : Measure ((Fin 2 → ℝ) × ℝ) :=
  Measure.dirac a + Measure.dirac (-a) + Measure.dirac b + Measure.dirac (-b) +
    Measure.dirac c + Measure.dirac (-c)

/-- Every function is in `L²` for the normalized six-point measure. -/
theorem memLp_sixDirac (a b c : (Fin 2 → ℝ) × ℝ) (f : (Fin 2 → ℝ) × ℝ → ℝ) :
    MemLp f 2 ((6⁻¹ : ENNReal) • sixDirac a b c) := by
  refine MemLp.smul_measure ?_ (by simp)
  unfold sixDirac
  repeat' refine MemLp.add_measure ?_ ?_
  all_goals exact memLp_dirac eNorm_lt_top

/-- Integrals against the normalized six-point measure are averages over the six points. -/
theorem integral_sixDirac (a b c : (Fin 2 → ℝ) × ℝ) (f : (Fin 2 → ℝ) × ℝ → ℝ) :
    ∫ z, f z ∂((6⁻¹ : ENNReal) • sixDirac a b c) =
      6⁻¹ * (f a + f (-a) + f b + f (-b) + f c + f (-c)) := by
  have hi : ∀ p, Integrable f (Measure.dirac p) := fun p => integrable_dirac eNorm_lt_top
  rw [integral_smul_measure, sixDirac]
  rw [integral_add_measure (((((hi _).add_measure (hi _)).add_measure (hi _)).add_measure
    (hi _)).add_measure (hi _)) (hi _)]
  rw [integral_add_measure ((((hi _).add_measure (hi _)).add_measure (hi _)).add_measure
    (hi _)) (hi _)]
  rw [integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _)]
  rw [integral_add_measure ((hi _).add_measure (hi _)) (hi _)]
  rw [integral_add_measure (hi _) (hi _)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

/-- The point `((1, 0), 1)`. -/
def exA : (Fin 2 → ℝ) × ℝ := (![1, 0], 1)
/-- The point `((0, 1), 0)`. -/
def exB : (Fin 2 → ℝ) × ℝ := (![0, 1], 0)
/-- The point `((0, 0), 1)`. -/
def exC : (Fin 2 → ℝ) × ℝ := (![0, 0], 1)

/-- A population on `ℝ² × ℝ`: the uniform law on `±((1, 0), 1)`, `±((0, 1), 0)` and
`±((0, 0), 1)`. It has `Σ = diag(1/3, 1/3)`, `θ* = (1, 0)` and residual variance `σ² = 1/3 > 0`
(`examplePopulation2_Sig`, `examplePopulation2_thetaStar`, `examplePopulation2_sigmaSq`). -/
def examplePopulation2 : Population (Fin 2) where
  P := (6⁻¹ : ENNReal) • sixDirac exA exB exC
  isProb := ⟨by
    simp only [smul_apply, sixDirac, add_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 + 1 + 1 + 1 = 6 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  memLp_X _ := memLp_sixDirac _ _ _ _
  memLp_Y := memLp_sixDirac _ _ _ _
  mean_X i := by
    rw [integral_sixDirac]
    simp only [Prod.fst_neg, Pi.neg_apply]
    ring
  mean_Y := by
    rw [integral_sixDirac]
    simp only [Prod.snd_neg]
    ring
  cov_posDef := by
    have : (Matrix.of fun i j : Fin 2 => ∫ z, z.1 i * z.1 j ∂((6⁻¹ : ENNReal) •
        sixDirac exA exB exC)) = (3⁻¹ : ℝ) • 1 := by
      ext i j
      rw [of_apply, integral_sixDirac]
      fin_cases i <;> fin_cases j <;> norm_num [exA, exB, exC]
    rw [this]
    exact PosDef.one.smul (by norm_num)

/-- The law of `examplePopulation2`. -/
theorem examplePopulation2_P :
    examplePopulation2.P = (6⁻¹ : ENNReal) • sixDirac exA exB exC := (rfl)

/-- `Σ = (1/3) I` for `examplePopulation2`. -/
theorem examplePopulation2_Sig : examplePopulation2.Sig = (3⁻¹ : ℝ) • 1 := by
  ext i j
  rw [Population.Sig_apply, examplePopulation2_P, integral_sixDirac]
  fin_cases i <;> fin_cases j <;> norm_num [exA, exB, exC]

/-- `Σ_xy = (1/3, 0)` for `examplePopulation2`. -/
theorem examplePopulation2_Sxy : examplePopulation2.Sxy = ![3⁻¹, 0] := by
  ext i
  rw [Population.Sxy_def, examplePopulation2_P, integral_sixDirac]
  fin_cases i <;> norm_num [exA, exB, exC]

/-- `E[Y²] = 2/3` for `examplePopulation2`. -/
theorem examplePopulation2_EYsq : examplePopulation2.EYsq = 2 / 3 := by
  rw [Population.EYsq, examplePopulation2_P, integral_sixDirac]
  norm_num [exA, exB, exC]

/-- `θ* = (1, 0)` for `examplePopulation2`. -/
theorem examplePopulation2_thetaStar : examplePopulation2.thetaStar = ![1, 0] := by
  have h := examplePopulation2.Sig_mulVec_thetaStar
  rw [examplePopulation2_Sig, examplePopulation2_Sxy, smul_mulVec, one_mulVec] at h
  ext i
  have hi := congrFun h i
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] at hi <;> norm_num at hi ⊢ <;> linarith

/-- The example has positive residual variance: `σ² = 1/3`. -/
theorem examplePopulation2_sigmaSq : examplePopulation2.sigmaSq = 3⁻¹ := by
  rw [Population.sigmaSq_eq, examplePopulation2_EYsq, examplePopulation2_Sig,
    examplePopulation2_thetaStar, qf_def, smul_mulVec, one_mulVec]
  norm_num [dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2606_18867
