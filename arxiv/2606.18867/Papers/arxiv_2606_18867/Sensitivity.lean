/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Whitening
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Error sensitivity (Sections 7.2 and 7.3)

* **Proposition 3** (error sensitivity under feature-dependent manipulation, Eqs. (12)–(13)):
  for a fixed model `(θ, b)` and a random inverse-cost matrix `K(X)`, the strategic MSE
  `E[(θᵀX + b + θᵀK(X)θ − Y)²]` differs from the reference risk with a constant `K ≻ 0` by at
  most `ν_θ = (E[(θᵀ(K(X) − K)θ)²])^{1/2}` on the RMSE scale, and by at most
  `2 √MSE_K ν_θ + ν_θ²` on the MSE scale; and `ν_θ ≤ δ ‖θ‖₂²` when `‖K(X) − K‖_op ≤ δ` a.s.
* **Proposition 4** (error sensitivity under cost misspecification, Eqs. (14)–(15)):
  `|MSE_{K'}(θ̂, 0) − MSE_K(θ̂, 0)| ≤ 2 M δ ‖θ̂‖₂⁴`, and the refined bound with the retained
  blocks `(K' − K)_{ŜŜ}`, `K_{ŜŜ}`, `K'_{ŜŜ}`.

The Euclidean norm `‖·‖₂` and the spectral norm `‖·‖_op` are `l2norm` and `opNorm` from
`Whitening`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix MeasureTheory

/-! ### Norm facts (local helpers, in the namespace `Sensitivity` to avoid name clashes) -/

namespace Sensitivity

section NormFacts

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped RealInnerProductSpace in
omit [DecidableEq n] in
/-- `‖v‖₂² = vᵀ v`. -/
theorem l2norm_sq (v : n → ℝ) : l2norm v ^ 2 = v ⬝ᵥ v := by
  rw [l2norm_def, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
  simp

omit [DecidableEq n] in
/-- `0 ≤ ‖v‖₂`. -/
theorem l2norm_nonneg (v : n → ℝ) : 0 ≤ l2norm v := by
  rw [l2norm_def]
  exact norm_nonneg _

/-- `0 ≤ ‖A‖_op`. -/
theorem opNorm_nonneg (A : Matrix n n ℝ) : 0 ≤ opNorm A := by
  rw [opNorm_def]
  exact norm_nonneg _

open scoped RealInnerProductSpace in
/-- `|vᵀ A v| ≤ ‖A‖_op ‖v‖₂²`. -/
theorem abs_qf_le_opNorm (A : Matrix n n ℝ) (x : n → ℝ) :
    |qf A x| ≤ opNorm A * l2norm x ^ 2 := by
  have h := Matrix.inner_toEuclideanCLM A (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  rw [qf_def]
  change |(WithLp.toLp 2 x : EuclideanSpace ℝ n).ofLp ⬝ᵥ A *ᵥ (WithLp.toLp 2 x).ofLp| ≤ _
  rw [← h, opNorm_def, l2norm_def]
  calc _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 x)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

omit [DecidableEq n] in
/-- `xᵀ(A − B)x = xᵀAx − xᵀBx`. -/
theorem qf_sub_left (A B : Matrix n n ℝ) (x : n → ℝ) : qf (A - B) x = qf A x - qf B x := by
  simp only [qf_def, sub_mulVec, dotProduct_sub]

/-- The core estimate of Proposition 4 for arbitrary square matrices:
`|(xᵀA'x)² − (xᵀAx)²| ≤ 2 M δ ‖x‖₂⁴`. -/
theorem abs_qf_sq_sub_le {A A' : Matrix n n ℝ} {δ M : ℝ} (hδ : opNorm (A' - A) ≤ δ)
    (hA : opNorm A ≤ M) (hA' : opNorm A' ≤ M) (x : n → ℝ) :
    |qf A' x ^ 2 - qf A x ^ 2| ≤ 2 * M * δ * l2norm x ^ 4 := by
  have hx := sq_nonneg (l2norm x)
  have h1 : |qf A' x - qf A x| ≤ δ * l2norm x ^ 2 := by
    rw [← qf_sub_left]
    exact (abs_qf_le_opNorm _ x).trans (mul_le_mul_of_nonneg_right hδ hx)
  have h2 : |qf A' x + qf A x| ≤ 2 * M * l2norm x ^ 2 := by
    have a := (abs_qf_le_opNorm A x).trans (mul_le_mul_of_nonneg_right hA hx)
    have a' := (abs_qf_le_opNorm A' x).trans (mul_le_mul_of_nonneg_right hA' hx)
    calc _ ≤ |qf A' x| + |qf A x| := abs_add_le _ _
      _ ≤ _ := by linarith
  have e : qf A' x ^ 2 - qf A x ^ 2 = (qf A' x - qf A x) * (qf A' x + qf A x) := by ring
  rw [e, abs_mul]
  calc _ ≤ (δ * l2norm x ^ 2) * (2 * M * l2norm x ^ 2) :=
        mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = _ := by ring

end NormFacts

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `‖θ_S‖₂ = ‖θ‖₂` for `θ ∈ Θ(S)`. -/
theorem l2norm_vS {S : Finset ι} {θ : ι → ℝ} (hθ : θ ∈ Theta S) :
    l2norm (vS S θ) = l2norm θ := by
  classical
  have h : l2norm (vS S θ) ^ 2 = l2norm θ ^ 2 := by
    rw [l2norm_sq, l2norm_sq, dotProduct_split S θ θ]
    have : vR S θ = 0 := by
      funext i
      rw [vR_apply, Pi.zero_apply]
      exact mem_Theta.mp hθ i i.2
    rw [this, zero_dotProduct, add_zero]
  exact (sq_eq_sq₀ (l2norm_nonneg _) (l2norm_nonneg _)).mp h

omit [Fintype ι] [DecidableEq ι] in
/-- Blocks of a difference. -/
theorem bSS_sub (A B : Matrix ι ι ℝ) (S : Finset ι) : bSS (A - B) S = bSS A S - bSS B S := by
  ext i j
  simp [bSS_apply]

end Blocks

end Sensitivity

open Sensitivity

/-! ### Proposition 3: feature-dependent manipulation -/

section FeatureDependent

variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The reference residual `e_K = θᵀX + b + θᵀKθ − Y` (constant inverse cost `K`). -/
def resK (X : Ω → ι → ℝ) (Y : Ω → ℝ) (K : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) (ω : Ω) : ℝ :=
  θ ⬝ᵥ X ω + b + qf K θ - Y ω

omit [MeasurableSpace Ω] in
theorem resK_def (X : Ω → ι → ℝ) (Y : Ω → ℝ) (K : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ) (ω : Ω) :
    resK X Y K θ b ω = θ ⬝ᵥ X ω + b + qf K θ - Y ω := (rfl)

/-- The directional perturbation `D_θ(X) = θᵀ(K(X) − K)θ`. -/
def dirPert (KX : Ω → Matrix ι ι ℝ) (K : Matrix ι ι ℝ) (θ : ι → ℝ) (ω : Ω) : ℝ :=
  qf (KX ω - K) θ

omit [MeasurableSpace Ω] in
theorem dirPert_def (KX : Ω → Matrix ι ι ℝ) (K : Matrix ι ι ℝ) (θ : ι → ℝ) (ω : Ω) :
    dirPert KX K θ ω = qf (KX ω - K) θ := (rfl)

/-- The strategic MSE under feature-dependent costs,
`MSE_{X-dep}(θ, b) = E[(θᵀX + b + θᵀK(X)θ − Y)²]`. -/
def mseXdep (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) (KX : Ω → Matrix ι ι ℝ)
    (θ : ι → ℝ) (b : ℝ) : ℝ :=
  ∫ ω, (θ ⬝ᵥ X ω + b + qf (KX ω) θ - Y ω) ^ 2 ∂P

theorem mseXdep_def (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) (KX : Ω → Matrix ι ι ℝ)
    (θ : ι → ℝ) (b : ℝ) :
    mseXdep P X Y KX θ b = ∫ ω, (θ ⬝ᵥ X ω + b + qf (KX ω) θ - Y ω) ^ 2 ∂P := (rfl)

/-- The reference risk with a constant inverse cost `K`, `MSE_K(θ, b) = E[e_K²]` (by Lemma A.4
this equals the quadratic expression `(θ − θ*)ᵀΣ(θ − θ*) + (b + θᵀKθ)² + σ²`). -/
def mseRef (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) (K : Matrix ι ι ℝ) (θ : ι → ℝ)
    (b : ℝ) : ℝ :=
  ∫ ω, resK X Y K θ b ω ^ 2 ∂P

theorem mseRef_def (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) (K : Matrix ι ι ℝ)
    (θ : ι → ℝ) (b : ℝ) : mseRef P X Y K θ b = ∫ ω, resK X Y K θ b ω ^ 2 ∂P := (rfl)

/-- `ν_θ = (E[D_θ(X)²])^{1/2}`. -/
def nuTheta (P : Measure Ω) (KX : Ω → Matrix ι ι ℝ) (K : Matrix ι ι ℝ) (θ : ι → ℝ) : ℝ :=
  √(∫ ω, dirPert KX K θ ω ^ 2 ∂P)

theorem nuTheta_def (P : Measure Ω) (KX : Ω → Matrix ι ι ℝ) (K : Matrix ι ι ℝ)
    (θ : ι → ℝ) : nuTheta P KX K θ = √(∫ ω, dirPert KX K θ ω ^ 2 ∂P) := (rfl)

omit [MeasurableSpace Ω] in
/-- The feature-dependent residual is `e_K + D_θ(X)`. -/
theorem res_xdep_eq (X : Ω → ι → ℝ) (Y : Ω → ℝ) (KX : Ω → Matrix ι ι ℝ) (K : Matrix ι ι ℝ)
    (θ : ι → ℝ) (b : ℝ) (ω : Ω) :
    θ ⬝ᵥ X ω + b + qf (KX ω) θ - Y ω = resK X Y K θ b ω + dirPert KX K θ ω := by
  rw [resK_def, dirPert_def, qf_sub_left]
  ring

/-- Expansion `E[(f + t g)²] = E f² + 2 t E[f g] + t² E g²` for `f, g ∈ L²`. -/
theorem integral_add_smul_sq {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) (t : ℝ) :
    ∫ ω, (f ω + t * g ω) ^ 2 ∂P =
      ∫ ω, f ω ^ 2 ∂P + 2 * t * ∫ ω, f ω * g ω ∂P + t ^ 2 * ∫ ω, g ω ^ 2 ∂P := by
  have i1 := hf.integrable_sq
  have i2 : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have i3 := hg.integrable_sq
  have e : (fun ω => (f ω + t * g ω) ^ 2) =
      fun ω => (f ω ^ 2 + (2 * t) * (f ω * g ω)) + t ^ 2 * g ω ^ 2 := by
    funext ω; ring
  rw [e, integral_add, integral_add, integral_const_mul, integral_const_mul] <;>
    first | exact i1 | exact i2.const_mul _ | exact i3.const_mul _ |
      exact i1.add (i2.const_mul _)

/-- Cauchy–Schwarz in `L²`: `(E[f g])² ≤ E f² · E g²`. -/
theorem integral_mul_sq_le {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  have h : ∀ t : ℝ, 0 ≤ (∫ ω, g ω ^ 2 ∂P) * (t * t) + (2 * ∫ ω, f ω * g ω ∂P) * t +
      ∫ ω, f ω ^ 2 ∂P := by
    intro t
    have := integral_add_smul_sq hf hg t
    have h0 : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    nlinarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- Elementary consequences of `E[(e + D)²] = A + 2C + B` with `C² ≤ AB`. -/
theorem sqrt_bounds_of_cs {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : C ^ 2 ≤ A * B) :
    |√(A + 2 * C + B) - √A| ≤ √B ∧ |A + 2 * C + B - A| ≤ 2 * √A * √B + √B ^ 2 := by
  have hCab : |C| ≤ √A * √B := by
    rw [← Real.sqrt_mul hA]
    exact Real.abs_le_sqrt hC
  have ha := Real.sq_sqrt hA
  have hb := Real.sq_sqrt hB
  have ha0 := Real.sqrt_nonneg A
  have hb0 := Real.sqrt_nonneg B
  obtain ⟨hC1, hC2⟩ := abs_le.mp hCab
  refine ⟨?_, ?_⟩
  · have up : √(A + 2 * C + B) ≤ √A + √B := by
      rw [← Real.sqrt_sq (add_nonneg ha0 hb0)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have lo : |√A - √B| ≤ √(A + 2 * C + B) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (√A - √B), le_abs_self (√A - √B)]
    · linarith
  · rw [hb, show A + 2 * C + B - A = 2 * C + B by ring]
    rw [abs_le]
    constructor <;> nlinarith

variable (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) (KX : Ω → Matrix ι ι ℝ)
  (K : Matrix ι ι ℝ) (θ : ι → ℝ) (b : ℝ)

/-- `MSE_{X-dep} = MSE_K + 2 E[e_K D_θ] + ν_θ²`, together with Cauchy–Schwarz. -/
theorem mseXdep_expand (he : MemLp (resK X Y K θ b) 2 P) (hD : MemLp (dirPert KX K θ) 2 P) :
    mseXdep P X Y KX θ b = mseRef P X Y K θ b + 2 * (∫ ω, resK X Y K θ b ω * dirPert KX K θ ω ∂P)
      + ∫ ω, dirPert KX K θ ω ^ 2 ∂P := by
  have := integral_add_smul_sq he hD 1
  simp only [one_mul, mul_one, one_pow] at this
  rw [mseXdep_def, mseRef_def]
  simp_rw [res_xdep_eq X Y KX K θ b]
  exact this

/-- **Proposition 3**, Eq. (12): `|√MSE_{X-dep}(θ, b) − √MSE_K(θ, b)| ≤ ν_θ`.
Here `MSE_K(θ, b) < ∞` is `e_K ∈ L²(P)` and `ν_θ < ∞` is `D_θ ∈ L²(P)`; `K ≻ 0` is the constant
reference inverse cost. -/
theorem prop3_rmse_sensitivity (_hK : K.PosDef)
    (he : MemLp (resK X Y K θ b) 2 P) (hD : MemLp (dirPert KX K θ) 2 P) :
    |√(mseXdep P X Y KX θ b) - √(mseRef P X Y K θ b)| ≤ nuTheta P KX K θ := by
  rw [mseXdep_expand P X Y KX K θ b he hD, nuTheta_def]
  exact (sqrt_bounds_of_cs (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (integral_mul_sq_le he hD)).1

/-- **Proposition 3**, Eq. (13):
`|MSE_{X-dep}(θ, b) − MSE_K(θ, b)| ≤ 2 √MSE_K(θ, b) ν_θ + ν_θ²`. -/
theorem prop3_mse_sensitivity (_hK : K.PosDef)
    (he : MemLp (resK X Y K θ b) 2 P) (hD : MemLp (dirPert KX K θ) 2 P) :
    |mseXdep P X Y KX θ b - mseRef P X Y K θ b| ≤
      2 * √(mseRef P X Y K θ b) * nuTheta P KX K θ + nuTheta P KX K θ ^ 2 := by
  rw [mseXdep_expand P X Y KX K θ b he hD, nuTheta_def]
  exact (sqrt_bounds_of_cs (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (integral_mul_sq_le he hD)).2

/-- **Proposition 3**, operator-norm case: if `‖K(X) − K‖_op ≤ δ` almost surely, then
`ν_θ ≤ δ ‖θ‖₂²`. -/
theorem prop3_nu_le [DecidableEq ι] [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : ∀ᵐ ω ∂P, opNorm (KX ω - K) ≤ δ) :
    nuTheta P KX K θ ≤ δ * l2norm θ ^ 2 := by
  have hδ0 : 0 ≤ δ := by
    obtain ⟨ω, hω⟩ := hδ.exists
    exact (opNorm_nonneg _).trans hω
  have hc : 0 ≤ δ * l2norm θ ^ 2 := mul_nonneg hδ0 (sq_nonneg _)
  rw [nuTheta_def, ← Real.sqrt_sq hc]
  apply Real.sqrt_le_sqrt
  have hle : ∀ᵐ ω ∂P, dirPert KX K θ ω ^ 2 ≤ (δ * l2norm θ ^ 2) ^ 2 := by
    filter_upwards [hδ] with ω hω
    have h1 : |dirPert KX K θ ω| ≤ δ * l2norm θ ^ 2 :=
      (abs_qf_le_opNorm _ θ).trans (mul_le_mul_of_nonneg_right hω (sq_nonneg _))
    exact sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  calc ∫ ω, dirPert KX K θ ω ^ 2 ∂P ≤ ∫ _ω, (δ * l2norm θ ^ 2) ^ 2 ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (integrable_const _) hle
    _ = (δ * l2norm θ ^ 2) ^ 2 := by simp

/-- **Proposition 3**, final display: if `‖K(X) − K‖_op ≤ δ` almost surely, then
`|MSE_{X-dep}(θ, b) − MSE_K(θ, b)| ≤ 2 δ ‖θ‖₂² √MSE_K(θ, b) + δ² ‖θ‖₂⁴`. -/
theorem prop3_opNorm_sensitivity [DecidableEq ι] [IsProbabilityMeasure P] (hK : K.PosDef)
    (he : MemLp (resK X Y K θ b) 2 P) (hD : MemLp (dirPert KX K θ) 2 P) {δ : ℝ}
    (hδ : ∀ᵐ ω ∂P, opNorm (KX ω - K) ≤ δ) :
    |mseXdep P X Y KX θ b - mseRef P X Y K θ b| ≤
      2 * δ * l2norm θ ^ 2 * √(mseRef P X Y K θ b) + δ ^ 2 * l2norm θ ^ 4 := by
  have h1 := prop3_mse_sensitivity P X Y KX K θ b hK he hD
  have h2 := prop3_nu_le P KX K θ hδ
  have hn : 0 ≤ nuTheta P KX K θ := Real.sqrt_nonneg _
  have hs := Real.sqrt_nonneg (mseRef P X Y K θ b)
  calc _ ≤ _ := h1
    _ ≤ 2 * √(mseRef P X Y K θ b) * (δ * l2norm θ ^ 2) + (δ * l2norm θ ^ 2) ^ 2 := by
        gcongr
    _ = _ := by ring

end FeatureDependent

/-! ### Proposition 4: cost misspecification -/

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- The population data `D` with its inverse-cost matrix replaced by `K' ≻ 0`, the baseline
`(Σ, θ*, σ²)` being held fixed; `(D.withK K' h).mse θ b` is the paper's `MSE_{K'}(θ, b)`. -/
def withK (K' : Matrix ι ι ℝ) (hK' : K'.PosDef) : StratData ι :=
  { D with K := K', K_posDef := hK' }

theorem withK_mse (K' : Matrix ι ι ℝ) (hK' : K'.PosDef) (θ : ι → ℝ) (b : ℝ) :
    (D.withK K' hK').mse θ b = qf D.Sig (θ - D.thetaStar) + (b + qf K' θ) ^ 2 + D.sigmaSq := by
  rw [mse_def]
  rfl

/-- **Proposition 4**, Eq. (14): for symmetric `K, K' ≻ 0` with `‖K' − K‖_op ≤ δ` and
`max {‖K‖_op, ‖K'‖_op} ≤ M`, and the baseline `(Σ, θ*, σ²)` of `D` held fixed,
`|MSE_{K'}(θ̂, 0) − MSE_K(θ̂, 0)| ≤ 2 M δ ‖θ̂‖₂⁴`. (The support of `θ̂` plays no role in this
bound, so it holds for every `θ̂ ∈ ℝᵈ`.) -/
theorem prop4_cost_sensitivity {K K' : Matrix ι ι ℝ} (hK : K.PosDef) (hK' : K'.PosDef)
    {δ M : ℝ} (hδ : opNorm (K' - K) ≤ δ) (hM : max (opNorm K) (opNorm K') ≤ M)
    (θ : ι → ℝ) :
    |(D.withK K' hK').mse θ 0 - (D.withK K hK).mse θ 0| ≤ 2 * M * δ * l2norm θ ^ 4 := by
  have e : (D.withK K' hK').mse θ 0 - (D.withK K hK).mse θ 0 = qf K' θ ^ 2 - qf K θ ^ 2 := by
    rw [withK_mse, withK_mse]
    ring
  rw [e]
  exact abs_qf_sq_sub_le hδ (le_of_max_le_left hM) (le_of_max_le_right hM) θ

/-- **Proposition 4**, Eq. (15) (support-specific bound): for `θ̂ ∈ Θ(Ŝ)`, with
`δ_Ŝ ≥ ‖(K' − K)_{ŜŜ}‖_op` and `M_Ŝ ≥ max {‖K_{ŜŜ}‖_op, ‖K'_{ŜŜ}‖_op}`,
`|MSE_{K'}(θ̂, 0) − MSE_K(θ̂, 0)| ≤ 2 M_Ŝ δ_Ŝ ‖θ̂‖₂⁴`. The paper states this for `Ŝ ≠ ∅`; the
proof does not use it (for `Ŝ = ∅` both sides vanish, see `prop4_empty_support`). -/
theorem prop4_support_cost_sensitivity {K K' : Matrix ι ι ℝ} (hK : K.PosDef) (hK' : K'.PosDef)
    (S : Finset ι) {δS MS : ℝ} (hδ : opNorm (bSS (K' - K) S) ≤ δS)
    (hM : max (opNorm (bSS K S)) (opNorm (bSS K' S)) ≤ MS) {θ : ι → ℝ} (hθ : θ ∈ Theta S) :
    |(D.withK K' hK').mse θ 0 - (D.withK K hK).mse θ 0| ≤ 2 * MS * δS * l2norm θ ^ 4 := by
  have hq : ∀ {A : Matrix ι ι ℝ}, A.PosDef → qf A θ = qf (bSS A S) (vS S θ) := by
    intro A hA
    conv_lhs => rw [← extend_vS_of_mem_Theta hθ]
    exact qf_extend (posDef_isSymm hA) S _
  have e : (D.withK K' hK').mse θ 0 - (D.withK K hK).mse θ 0 =
      qf (bSS K' S) (vS S θ) ^ 2 - qf (bSS K S) (vS S θ) ^ 2 := by
    rw [withK_mse, withK_mse, hq hK, hq hK']
    ring
  rw [e, ← l2norm_vS hθ]
  rw [bSS_sub] at hδ
  exact abs_qf_sq_sub_le hδ (le_of_max_le_left hM) (le_of_max_le_right hM) _

/-- **Proposition 4**, empty support: if `Ŝ = ∅` then `θ̂ = 0` and the risk does not depend on
the inverse-cost matrix. -/
theorem prop4_empty_support {θ : ι → ℝ} (hθ : θ ∈ Theta (∅ : Finset ι)) :
    θ = 0 ∧ ∀ (K K' : Matrix ι ι ℝ) (hK : K.PosDef) (hK' : K'.PosDef) (b : ℝ),
      (D.withK K' hK').mse θ b = (D.withK K hK).mse θ b := by
  have h0 : θ = 0 := funext fun i => mem_Theta.mp hθ i (Finset.notMem_empty i)
  refine ⟨h0, fun K K' hK hK' b => ?_⟩
  rw [withK_mse, withK_mse, h0, qf_zero_right, qf_zero_right]

end StratData

end Papers.arxiv_2606_18867
