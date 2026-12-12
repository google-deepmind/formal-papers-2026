module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Appendix D.1 (Lemmas D.1 and D.2).
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2610_40510.ComplexLaplace
public import Papers.arxiv_2610_40510.MomentBoundsRateCore

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import PaperLib.Analysis.Calculus.AnalyticImplicit

/-!
# Saddle Multipliers, Derivatives of the Profile Rate Function, and Local Quadratic Gap

This module formalizes **Lemma D.1** (`lem:gradient`) and **Lemma D.2** (`lem:local-gap`) from
Appendix D.1 of Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2), building on `MomentBoundsRateCore` (Definition 5.2, Pinsker's inequality,
local spectral positivity, and the determinant identity).

## Main declarations

* `vertexMarginal`, `saddleL`, `saddleQ`, `saddleRateFn`: vertex marginal `π(ζ)`, normalization
  `L(P, s')`, saddle edge marginal `Q^*(P, s')`, and reduced profile rate function `f(ρ', ζ)`
  (Eqs. `eq:def-of-Q-star`–`eq:decomposition`).
* `lem_gradient`: **Lemma D.1** (`lem:gradient`), proving holomorphic existence and local
  uniqueness of saddle multipliers `s'(ρ', ζ)` via `AnalyticImplicit`, reality at real parameters,
  analyticity of `f`, exact first derivative (`eq:grad_f`), exact second derivative at the
  stationary point (`eq:hessian`), and positive definiteness of `-D²_ρ f(π(t₀), t₀)`.
* `lem_local_gap`, `lem_local_gap_ereal`: **Lemma D.2** (`lem:local-gap`), establishing the
  uniform local quadratic upper bound `Φ_ζ(ρ, Q) ≤ -c (‖ρ - π(ζ)‖₂² + ‖Q - P(ζ)‖_F²)` on real
  neighborhoods near `(π(t₀), t₀)`.
-/

public section

noncomputable section

open Complex Filter Matrix Metric Set Topology
open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2610_40510

/-! ### 1. Saddle Multipliers and Derivatives of `f` (Lemma D.1) -/

section SaddleAndGradient

/-- Vertex marginal `π_a = ∑_b P_{ab}` of a complex edge-marginal matrix `P`. -/
@[expose] def vertexMarginal {k : ℕ} (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    Fin (k + 1) → ℂ :=
  fun a ↦ ∑ b : Fin (k + 1), P a b

/-- Saddle normalization `L(P, s') = ∑_{a,b} P_{ab} exp(s_a + s_b)` with `s_last = 0`
(Eq. `eq:def-of-Q-star`). -/
@[expose] noncomputable def saddleL {k : ℕ} (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (s' : Fin k → ℂ) : ℂ :=
  ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
    P a b * Complex.exp (zeroExtend s' a + zeroExtend s' b)

/-- Saddle edge-marginal matrix `Q^*_{ab}(P, s') = P_{ab} exp(s_a + s_b) / L(P, s')`
(Eq. `eq:def-of-Q-star`). -/
@[expose] noncomputable def saddleQ {k : ℕ} (P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (s' : Fin k → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun a b ↦
    P a b * Complex.exp (zeroExtend s' a + zeroExtend s' b) / saddleL P s'

/-- Reduced holomorphic profile rate function `f(x, ζ)` in free simplex coordinates `x : Fin k → ℂ`
with multipliers `s'(x, ζ)` (Eq. `eq:decomposition`). -/
@[expose] noncomputable def saddleRateFn {k k_par : ℕ} (d : ℕ)
    (P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (s' : (Fin k → ℂ) → (Fin k_par → ℂ) → (Fin k → ℂ))
    (x : Fin k → ℂ) (ζ : Fin k_par → ℂ) : ℂ :=
  let ρ := simplexLift x
  let π := vertexMarginal (P ζ)
  ((d : ℂ) - 1) * (∑ a : Fin (k + 1), ρ a * Complex.log (ρ a / π a)) -
    (d : ℂ) * (∑ a : Fin (k + 1), ρ a * zeroExtend (s' x ζ) a) +
    ((d : ℂ) / 2) * Complex.log (saddleL (P ζ) (s' x ζ))

private lemma analyticAt_pi_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {f : E → Fin k → ℂ} {x : E} :
    AnalyticAt ℂ f x ↔ ∀ i : Fin k, AnalyticAt ℂ (fun y ↦ f y i) x := by
  constructor
  · intro hf i
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).analyticAt (f x) |>.comp hf
  · intro hcomp
    have heq : f = fun y ↦ ∑ i : Fin k, f y i • (Pi.single i (1 : ℂ) : Fin k → ℂ) := by
      funext y; ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hcomp i).smul analyticAt_const

private lemma analyticAt_complex_log {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.log z :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hw ↦ (Complex.differentiableAt_log hw).differentiableWithinAt)
    Complex.isOpen_slitPlane) z (Complex.mem_slitPlane_iff.mpr (.inl hz))

private lemma analyticAt_slice {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F → G} {x : E} {y : F} (hf : AnalyticAt ℂ (Function.uncurry f) (x, y)) :
    AnalyticAt ℂ (fun u ↦ f u y) x :=
  (AnalyticAt.comp (g := Function.uncurry f) (f := fun u ↦ (u, y)) hf
    (analyticAt_id.prod analyticAt_const)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private noncomputable def matrixMulVecCLM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) :=
  ⟨Matrix.mulVecLin M, by
    change Continuous fun v : Fin k → ℂ ↦ M.mulVec v
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]; fun_prop⟩

private noncomputable def matrixMulVecCLE {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : IsUnit M.det) : (Fin k → ℂ) ≃L[ℂ] (Fin k → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (matrixMulVecCLM M) (matrixMulVecCLM M⁻¹)
    (fun v ↦ by simp [matrixMulVecCLM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM])
    (fun v ↦ by simp [matrixMulVecCLM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM])

private lemma map_ofReal_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = (A * B).map ((↑) : ℝ → ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma isUnit_det_map_ofReal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    IsUnit (M.map ((↑) : ℝ → ℂ)).det := by
  have hdet : (M.map ((↑) : ℝ → ℂ)).det = (M.det : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) M).symm
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hM))

private lemma inv_map_ofReal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    (M.map ((↑) : ℝ → ℂ))⁻¹ = M⁻¹.map ((↑) : ℝ → ℂ) := by
  have hmul : M.map ((↑) : ℝ → ℂ) * M⁻¹.map ((↑) : ℝ → ℂ) = 1 := by
    rw [map_ofReal_mul, Matrix.mul_nonsing_inv _ hM]
    ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  calc (M.map ((↑) : ℝ → ℂ))⁻¹ = (M.map ((↑) : ℝ → ℂ))⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (M.map ((↑) : ℝ → ℂ))⁻¹ * (M.map ((↑) : ℝ → ℂ) * M⁻¹.map ((↑) : ℝ → ℂ)) := by rw [hmul]
    _ = M⁻¹.map ((↑) : ℝ → ℂ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_map_ofReal hM),
            Matrix.one_mul]

/-- Polynomial saddle residual `F((x, ζ), s')_i = ∑_b P_{ib} e^{s_i + s_b} - x_i L(P, s')`. -/
private noncomputable def saddleResPoly {k k_par : ℕ}
    (P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (q : ((Fin k → ℂ) × (Fin k_par → ℂ)) × (Fin k → ℂ)) : Fin k → ℂ :=
  fun i ↦ (∑ b : Fin (k + 1),
    P q.1.2 i.castSucc b * Complex.exp (zeroExtend q.2 i.castSucc + zeroExtend q.2 b)) -
    q.1.1 i * saddleL (P q.1.2) q.2

private lemma analyticAt_zeroExtend_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {g : E → Fin k → ℂ} {p : E} (hg : AnalyticAt ℂ g p) (a : Fin (k + 1)) :
    AnalyticAt ℂ (fun y ↦ zeroExtend (g y) a) p :=
  Fin.lastCases (by simpa [zeroExtend] using analyticAt_const)
    (fun j ↦ by simpa [zeroExtend] using (analyticAt_pi_iff.mp hg) j) a

private lemma zeroExtend_zero_apply {k : ℕ} (a : Fin (k + 1)) :
    zeroExtend (0 : Fin k → ℂ) a = 0 :=
  Fin.lastCases (by simp [zeroExtend]) (fun i ↦ by simp [zeroExtend]) a

private lemma analyticAt_simplexLift_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {g : E → Fin k → ℂ} {p : E} (hg : AnalyticAt ℂ g p) (a : Fin (k + 1)) :
    AnalyticAt ℂ (fun y ↦ simplexLift (g y) a) p :=
  Fin.lastCases (by
    have h1 : AnalyticAt ℂ (fun y ↦ (1 : ℂ) - ∑ i : Fin k, g y i) p :=
      (analyticAt_const (v := (1 : ℂ))).sub
        (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (analyticAt_pi_iff.mp hg) i)
    simpa [simplexLift] using h1)
    (fun j ↦ by simpa [simplexLift] using (analyticAt_pi_iff.mp hg) j) a

private lemma analyticAt_saddleL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k k_par : ℕ}
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} {U₀ : Set (Fin k_par → ℂ)}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    {ζf : E → Fin k_par → ℂ} {sf : E → Fin k → ℂ} {p : E}
    (hζ : AnalyticAt ℂ ζf p) (hζU : ζf p ∈ U₀) (hs : AnalyticAt ℂ sf p) :
    AnalyticAt ℂ (fun y ↦ saddleL (P (ζf y)) (sf y)) p :=
  Finset.analyticAt_fun_sum Finset.univ fun a _ ↦
    Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
      ((hP_an a b (ζf p) hζU).comp hζ).mul
        ((analyticAt_zeroExtend_coord hs a).add (analyticAt_zeroExtend_coord hs b)).cexp

private lemma analyticAt_saddleResPoly {k k_par : ℕ}
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} {U₀ : Set (Fin k_par → ℂ)}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    {q : ((Fin k → ℂ) × (Fin k_par → ℂ)) × (Fin k → ℂ)} (hqU : q.1.2 ∈ U₀) :
    AnalyticAt ℂ (saddleResPoly P) q := by
  rw [analyticAt_pi_iff]; intro i
  have hζ : AnalyticAt ℂ (fun y : ((Fin k → ℂ) × (Fin k_par → ℂ)) × (Fin k → ℂ) ↦ y.1.2) q :=
    analyticAt_snd.comp analyticAt_fst
  have hx : AnalyticAt ℂ (fun y : ((Fin k → ℂ) × (Fin k_par → ℂ)) × (Fin k → ℂ) ↦ y.1.1 i) q :=
    (analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_fst)) i
  have h1 : AnalyticAt ℂ (fun y : ((Fin k → ℂ) × (Fin k_par → ℂ)) × (Fin k → ℂ) ↦
      ∑ b : Fin (k + 1),
        P y.1.2 i.castSucc b * Complex.exp (zeroExtend y.2 i.castSucc + zeroExtend y.2 b)) q :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
      (AnalyticAt.comp (g := fun ζ ↦ P ζ i.castSucc b)
        (f := fun y : ((Fin k → ℂ) × (Fin k_par → ℂ)) × (Fin k → ℂ) ↦ y.1.2)
        (hP_an i.castSucc b q.1.2 hqU) hζ).mul
        ((analyticAt_zeroExtend_coord analyticAt_snd i.castSucc).add
          (analyticAt_zeroExtend_coord analyticAt_snd b)).cexp
  exact h1.sub (hx.mul (analyticAt_saddleL hP_an hζ hqU analyticAt_snd))

private noncomputable def zeroExtendCLM {k : ℕ} (a : Fin (k + 1)) : (Fin k → ℂ) →L[ℂ] ℂ :=
  Fin.lastCases (0 : (Fin k → ℂ) →L[ℂ] ℂ)
    (fun j ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j) a

private lemma zeroExtendCLM_apply {k : ℕ} (a : Fin (k + 1)) (v : Fin k → ℂ) :
    zeroExtendCLM a v = zeroExtend v a := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) a <;> simp [zeroExtendCLM, zeroExtend]

private lemma hasFDerivAt_zeroExtend_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {g : E → Fin k → ℂ} {dg : E →L[ℂ] Fin k → ℂ} {x : E}
    (hg : HasFDerivAt g dg x) (a : Fin (k + 1)) :
    HasFDerivAt (fun u ↦ zeroExtend (g u) a) ((zeroExtendCLM a).comp dg) x := by
  have heq : (fun u ↦ zeroExtend (g u) a) = (zeroExtendCLM a) ∘ g :=
    funext fun u ↦ (zeroExtendCLM_apply a _).symm
  rw [heq]; exact (zeroExtendCLM a).hasFDerivAt.comp x hg

private noncomputable def tangentLiftCLM {k : ℕ} (a : Fin (k + 1)) : (Fin k → ℂ) →L[ℂ] ℂ :=
  Fin.lastCases (-∑ i : Fin k, ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i)
    (fun j ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j) a

private lemma tangentLiftCLM_apply {k : ℕ} (a : Fin (k + 1)) (h : Fin k → ℂ) :
    tangentLiftCLM a h = tangentLift h a := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) a <;> simp [tangentLiftCLM, tangentLift]

private lemma hasFDerivAt_simplexLift_coord {k : ℕ} (a : Fin (k + 1)) (x : Fin k → ℂ) :
    HasFDerivAt (fun u : Fin k → ℂ ↦ simplexLift u a) (tangentLiftCLM a) x := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) a
  · have h1 : HasFDerivAt (fun u : Fin k → ℂ ↦ (1 : ℂ) - ∑ i : Fin k, u i)
        (0 - ∑ i : Fin k, ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i) x :=
      (hasFDerivAt_const (1 : ℂ) x).sub
        (HasFDerivAt.fun_sum fun i _ ↦
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).hasFDerivAt)
    simpa [simplexLift, tangentLiftCLM] using h1
  · have h1 : HasFDerivAt (fun u : Fin k → ℂ ↦ u j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j).hasFDerivAt
    simpa [simplexLift, tangentLiftCLM] using h1

private lemma hasFDerivAt_saddleResPoly_snd_zero {k k_par : ℕ}
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} {ζ : Fin k_par → ℂ}
    (hP_symm : (P ζ).IsSymm) :
    let π := vertexMarginal (P ζ)
    HasFDerivAt (fun s' : Fin k → ℂ ↦ saddleResPoly P ((headCoords π, ζ), s'))
      (matrixMulVecCLM (leadingMinor (saddleVMat π (P ζ)))) (0 : Fin k → ℂ) := by
  intro π
  have hexp_d : ∀ a b : Fin (k + 1),
      HasFDerivAt (fun s' : Fin k → ℂ ↦
          P ζ a b * Complex.exp (zeroExtend s' a + zeroExtend s' b))
        (P ζ a b • (zeroExtendCLM a + zeroExtendCLM b)) (0 : Fin k → ℂ) := fun a b ↦ by
    have hlin := (hasFDerivAt_zeroExtend_comp (hasFDerivAt_id (0 : Fin k → ℂ)) a).add
      (hasFDerivAt_zeroExtend_comp (hasFDerivAt_id (0 : Fin k → ℂ)) b)
    have hce := (Complex.hasDerivAt_exp (zeroExtend (0 : Fin k → ℂ) a +
      zeroExtend (0 : Fin k → ℂ) b)).comp_hasFDerivAt (0 : Fin k → ℂ) (by simpa using hlin)
    simpa [zeroExtend_zero_apply, Complex.exp_zero] using hce.const_mul (P ζ a b)
  have hL_d : HasFDerivAt (fun s' : Fin k → ℂ ↦ saddleL (P ζ) s')
      (∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b • (zeroExtendCLM a + zeroExtendCLM b)) 0 :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ hexp_d a b
  have hpi : ∀ i : Fin k,
      HasFDerivAt (fun s' : Fin k → ℂ ↦ saddleResPoly P ((headCoords π, ζ), s') i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).comp
          (matrixMulVecCLM (leadingMinor (saddleVMat π (P ζ))))) (0 : Fin k → ℂ) := fun i ↦ by
    refine ((HasFDerivAt.fun_sum fun b _ ↦ hexp_d i.castSucc b).sub
      (hL_d.const_mul (headCoords π i))).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.add_apply, zeroExtendCLM_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matrixMulVecCLM,
      ContinuousLinearMap.coe_mk', Matrix.mulVecLin_apply]
    have hsum1 : ∑ b : Fin (k + 1), P ζ i.castSucc b * (zeroExtend v i.castSucc + zeroExtend v b) =
        π i.castSucc * v i + ∑ j : Fin k, P ζ i.castSucc j.castSucc * v j := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      · simp [π, vertexMarginal, zeroExtend]
      · rw [Fin.sum_univ_castSucc]; simp [zeroExtend]
    have hsumL : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
        P ζ a b * (zeroExtend v a + zeroExtend v b) = 2 * ∑ j : Fin k, π j.castSucc * v j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hA : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b * zeroExtend v a =
          ∑ j : Fin k, π j.castSucc * v j := by
        simp_rw [← Finset.sum_mul]
        rw [Fin.sum_univ_castSucc]; simp [π, vertexMarginal, zeroExtend]
      have hB : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b * zeroExtend v b =
          ∑ j : Fin k, π j.castSucc * v j := by
        rw [Finset.sum_comm]
        have hcol : ∀ b, ∑ a : Fin (k + 1), P ζ a b * zeroExtend v b = π b * zeroExtend v b :=
          fun b ↦ by
            rw [← Finset.sum_mul]; congr 1
            exact Finset.sum_congr rfl fun a _ ↦ hP_symm.apply b a
        simp_rw [hcol, Fin.sum_univ_castSucc, zeroExtend, Fin.snoc_castSucc, Fin.snoc_last,
          mul_zero, add_zero]
      rw [hA, hB]; ring
    rw [hsum1, hsumL, leadingMinor_mulVec_apply, saddleVMat, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, headCoords]
    rw [Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, zeroExtend, Fin.snoc_castSucc,
      Fin.snoc_last, mul_zero, add_zero]
    ring
  exact (hasFDerivAt_pi.mpr hpi).congr_fderiv (by ext v i; simp)

private lemma saddleL_zero_eq_one {k : ℕ} {P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_sum : ∑ a, ∑ b, P a b = 1) : saddleL P 0 = 1 := by
  simpa [saddleL, zeroExtend_zero_apply] using hP_sum

private lemma saddleQ_rowSum_of_res_zero {k k_par : ℕ}
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} {x : Fin k → ℂ}
    {ζ : Fin k_par → ℂ} {s' : Fin k → ℂ}
    (hL : saddleL (P ζ) s' ≠ 0) (hres : saddleResPoly P ((x, ζ), s') = 0) (a : Fin (k + 1)) :
    ∑ b : Fin (k + 1), saddleQ (P ζ) s' a b = simplexLift x a := by
  have hcast : ∀ i : Fin k, ∑ b : Fin (k + 1), saddleQ (P ζ) s' i.castSucc b = x i := fun i ↦ by
    have hi := sub_eq_zero.mp (congrFun hres i)
    simp only [saddleQ, Matrix.of_apply, ← Finset.sum_div, hi, mul_div_cancel_right₀ _ hL]
  refine Fin.lastCases ?_ (fun i ↦ by simpa [simplexLift] using hcast i) a
  have htot : ∑ a' : Fin (k + 1), ∑ b : Fin (k + 1), saddleQ (P ζ) s' a' b = 1 := by
    simp only [saddleQ, Matrix.of_apply, ← Finset.sum_div]; exact div_self hL
  rw [Fin.sum_univ_castSucc] at htot; simp_rw [hcast] at htot
  simpa [simplexLift] using eq_sub_of_add_eq' htot

/-- Exact first Fréchet derivative of `saddleRateFn` (`eq:grad_f`) at any `(x, ζ)` where `s'` is
differentiable in `x` and solves `saddleResPoly = 0` with `L, ρ/π ∈ {Re > 0}`. -/
private lemma hasFDerivAt_saddleRateFn {k k_par : ℕ} (d : ℕ)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    {s' : (Fin k → ℂ) → (Fin k_par → ℂ) → (Fin k → ℂ)}
    {x : Fin k → ℂ} {ζ : Fin k_par → ℂ}
    (hP_symm : (P ζ).IsSymm)
    (hL_re : 0 < (saddleL (P ζ) (s' x ζ)).re)
    (hρπ_re : ∀ a, 0 < (simplexLift x a / vertexMarginal (P ζ) a).re)
    (hres : saddleResPoly P ((x, ζ), s' x ζ) = 0)
    (hs_diff : DifferentiableAt ℂ (fun u ↦ s' u ζ) x) :
    let π := vertexMarginal (P ζ)
    HasFDerivAt (fun u ↦ saddleRateFn d P s' u ζ)
      (∑ a : Fin (k + 1),
        (((d : ℂ) - 1) * Complex.log (simplexLift x a / π a) -
          (d : ℂ) * zeroExtend (s' x ζ) a) • tangentLiftCLM a) x := by
  intro π
  have hQ_row := saddleQ_rowSum_of_res_zero (fun h0 ↦ by simp [h0] at hL_re) hres
  have hQ_symm : ∀ a b, saddleQ (P ζ) (s' x ζ) a b = saddleQ (P ζ) (s' x ζ) b a := fun a b ↦ by
    simp only [saddleQ, Matrix.of_apply, hP_symm.apply b a, add_comm]
  set ds := fderiv ℂ (fun u ↦ s' u ζ) x
  have hze_d : ∀ a, HasFDerivAt (fun u ↦ zeroExtend (s' u ζ) a) ((zeroExtendCLM a).comp ds) x :=
    hasFDerivAt_zeroExtend_comp hs_diff.hasFDerivAt
  have hL_d : HasFDerivAt (fun u ↦ saddleL (P ζ) (s' u ζ))
      (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
        (P ζ a b * Complex.exp (zeroExtend (s' x ζ) a + zeroExtend (s' x ζ) b)) •
          ((zeroExtendCLM a).comp ds + (zeroExtendCLM b).comp ds)) x :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ by
      simpa [smul_smul, mul_assoc] using
        ((Complex.hasDerivAt_exp _).comp_hasFDerivAt x ((hze_d a).add (hze_d b))).const_mul
          (P ζ a b)
  have hlogL_d : HasFDerivAt (fun u ↦ Complex.log (saddleL (P ζ) (s' u ζ)))
      ((2 : ℂ) • ∑ a : Fin (k + 1), simplexLift x a • ((zeroExtendCLM a).comp ds)) x := by
    refine ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl hL_re)))
      |>.comp_hasFDerivAt x hL_d).congr_fderiv ?_
    ext h
    simp only [FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add, Pi.smul_apply, Finset.sum_apply,
      Pi.add_apply, ContinuousLinearMap.comp_apply, zeroExtendCLM_apply, smul_eq_mul]
    have hQ_eq : ∀ a b, (saddleL (P ζ) (s' x ζ))⁻¹ *
        (P ζ a b * Complex.exp (zeroExtend (s' x ζ) a + zeroExtend (s' x ζ) b) *
          (zeroExtend (ds h) a + zeroExtend (ds h) b)) =
        saddleQ (P ζ) (s' x ζ) a b * (zeroExtend (ds h) a + zeroExtend (ds h) b) := fun a b ↦ by
      simp only [saddleQ, Matrix.of_apply]; ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hQ_eq, mul_add, Finset.sum_add_distrib]
    have hA : ∑ a, ∑ b, saddleQ (P ζ) (s' x ζ) a b * zeroExtend (ds h) a =
        ∑ a, simplexLift x a * zeroExtend (ds h) a :=
      Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hQ_row a]
    have hB : ∑ a, ∑ b, saddleQ (P ζ) (s' x ζ) a b * zeroExtend (ds h) b =
        ∑ a, simplexLift x a * zeroExtend (ds h) a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul]; simp_rw [hQ_symm _ b, hQ_row b]
    rw [hA, hB, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hkl_d : HasFDerivAt (fun u ↦ ∑ a : Fin (k + 1),
        simplexLift u a * Complex.log (simplexLift u a / π a))
      (∑ a : Fin (k + 1), Complex.log (simplexLift x a / π a) • tangentLiftCLM a) x := by
    have hterm : ∀ a : Fin (k + 1),
        HasFDerivAt (fun u ↦ simplexLift u a * Complex.log (simplexLift u a / π a))
          ((Complex.log (simplexLift x a / π a) + 1) • tangentLiftCLM a) x := fun a ↦ by
      have hρ_d := hasFDerivAt_simplexLift_coord a x
      have hdiv_d : HasFDerivAt (fun u ↦ simplexLift u a / π a) ((π a)⁻¹ • tangentLiftCLM a) x := by
        simpa [div_eq_mul_inv] using hρ_d.mul_const (π a)⁻¹
      have hlog_d := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl (hρπ_re a))))
        |>.comp_hasFDerivAt x hdiv_d
      refine (hρ_d.mul hlog_d).congr_fderiv ?_
      have hρπ_ne : simplexLift x a / π a ≠ 0 := fun h0 ↦ by
        have hlt := hρπ_re a; change 0 < (simplexLift x a / π a).re at hlt; simp [h0] at hlt
      have hπ_ne : π a ≠ 0 := fun h0 ↦ by
        have hlt := hρπ_re a; change 0 < (simplexLift x a / π a).re at hlt; simp [h0] at hlt
      ext h
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply]
      change simplexLift x a * ((simplexLift x a / π a)⁻¹ * ((π a)⁻¹ * tangentLiftCLM a h)) +
          Complex.log (simplexLift x a / π a) * tangentLiftCLM a h =
        (Complex.log (simplexLift x a / π a) + 1) * tangentLiftCLM a h
      field_simp [hπ_ne, (div_ne_zero_iff.mp hρπ_ne).1]; ring
    refine (HasFDerivAt.fun_sum fun a _ ↦ hterm a).congr_fderiv ?_
    ext h
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      tangentLiftCLM_apply, add_mul, one_mul, Finset.sum_add_distrib, sum_tangentLift, add_zero]
  have hlin_d : HasFDerivAt (fun u ↦ ∑ a : Fin (k + 1), simplexLift u a * zeroExtend (s' u ζ) a)
      (∑ a : Fin (k + 1), (zeroExtend (s' x ζ) a • tangentLiftCLM a +
        simplexLift x a • ((zeroExtendCLM a).comp ds))) x :=
    HasFDerivAt.fun_sum fun a _ ↦
      ((hasFDerivAt_simplexLift_coord a x).mul (hze_d a)).congr_fderiv (by ext h; simp [add_comm])
  refine (((hkl_d.const_mul ((d : ℂ) - 1)).sub (hlin_d.const_mul (d : ℂ))).add
    (hlogL_d.const_mul ((d : ℂ) / 2))).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma saddle_hessian_eq {k k_par : ℕ} (d : ℕ) {U₀ : Set (Fin k_par → ℂ)}
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    {s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ} {ζ : Fin k_par → ℂ}
    (hζU₀ : ζ ∈ U₀) (hP_symm : (P ζ).IsSymm)
    (hP_sum : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b = 1)
    (hπ_ne : ∀ a, vertexMarginal (P ζ) a ≠ 0)
    (hAP_unit : IsUnit (Matrix.diagonal (vertexMarginal (P ζ)) + P ζ).det)
    (hs_stat : s' (headCoords (vertexMarginal (P ζ))) ζ = 0)
    (hs_an : AnalyticAt ℂ (fun u ↦ s' u ζ) (headCoords (vertexMarginal (P ζ))))
    (hres_nhds : ∀ᶠ u in 𝓝 (headCoords (vertexMarginal (P ζ))),
      saddleResPoly P ((u, ζ), s' u ζ) = 0)
    (hf_an : AnalyticAt ℂ (fun u ↦ saddleRateFn d P s' u ζ) (headCoords (vertexMarginal (P ζ))))
    (hf_fderiv_nhds : ∀ v₂ : Fin k → ℂ,
      (fun u ↦ fderiv ℂ (fun w ↦ saddleRateFn d P s' w ζ) u v₂) =ᶠ[
          𝓝 (headCoords (vertexMarginal (P ζ)))]
        fun u ↦ ∑ a : Fin (k + 1),
          (((d : ℂ) - 1) * Complex.log (simplexLift u a / vertexMarginal (P ζ) a) -
            (d : ℂ) * zeroExtend (s' u ζ) a) * tangentLift v₂ a) :
    -complexHessian (fun u ↦ saddleRateFn d P s' u ζ) (headCoords (vertexMarginal (P ζ))) =
      (simplexJacobian k ℂ)ᵀ * saddleHessianMat d (vertexMarginal (P ζ)) (P ζ) *
        simplexJacobian k ℂ := by
  set π := vertexMarginal (P ζ)
  set x := headCoords π
  have hπ_sum : ∑ a, π a = 1 := by simpa [π, vertexMarginal] using hP_sum
  have hlift : simplexLift x = π := simplexLift_headCoords hπ_sum
  set ds := fderiv ℂ (fun u ↦ s' u ζ) x
  have hds_eq : ∀ h : Fin k → ℂ, ds h =
      ((simplexJacobian k ℂ)ᵀ * (Matrix.diagonal π + P ζ)⁻¹ * simplexJacobian k ℂ).mulVec h := by
    let F : (Fin k → ℂ) × (Fin k → ℂ) → Fin k → ℂ := fun q ↦ saddleResPoly P ((q.1, ζ), q.2)
    have hF_diff : DifferentiableAt ℂ F (x, 0) :=
      ((analyticAt_saddleResPoly hP_an hζU₀).comp
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)).differentiableAt
    have hD1 : HasFDerivAt (fun u ↦ F (u, 0)) (-(ContinuousLinearMap.id ℂ (Fin k → ℂ))) x := by
      have hpi : ∀ i : Fin k, HasFDerivAt (fun u ↦ F (u, 0) i)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).comp
            (-(ContinuousLinearMap.id ℂ (Fin k → ℂ)))) x := fun i ↦ by
        simp_rw [show ∀ u, F (u, 0) i = (∑ b, P ζ i.castSucc b) - u i from fun u ↦ by
          simp [F, saddleResPoly, zeroExtend_zero_apply, saddleL_zero_eq_one hP_sum]]
        exact ((hasFDerivAt_const (∑ b, P ζ i.castSucc b) x).sub
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).hasFDerivAt).congr_fderiv
          (by ext v; simp)
      exact (hasFDerivAt_pi.mpr hpi).congr_fderiv (by ext v i; simp)
    have hzero_clm : fderiv ℂ F (x, 0) ∘L ((ContinuousLinearMap.id ℂ (Fin k → ℂ)).prod ds) = 0 := by
      have hFd := hF_diff.hasFDerivAt; rw [← hs_stat] at hFd
      have hchain : HasFDerivAt (fun u ↦ F (u, s' u ζ))
          (fderiv ℂ F (x, 0) ∘L ((ContinuousLinearMap.id ℂ (Fin k → ℂ)).prod ds)) x := by
        simpa [Function.comp_def, hs_stat] using
          hFd.comp x ((hasFDerivAt_id x).prodMk hs_an.differentiableAt.hasFDerivAt)
      exact (hchain.congr_of_eventuallyEq (hres_nhds.mono fun _ h ↦ h.symm)).unique
        (hasFDerivAt_const 0 x)
    have hD1_eq : fderiv ℂ F (x, 0) ∘L ContinuousLinearMap.inl ℂ _ _ =
        -(ContinuousLinearMap.id ℂ (Fin k → ℂ)) := by
      have hc := hF_diff.hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const (𝕜 := ℂ) (0 : Fin k → ℂ) x))
      rw [Function.comp_def] at hc; exact hc.unique hD1
    have hD2_eq : fderiv ℂ F (x, 0) ∘L ContinuousLinearMap.inr ℂ _ _ =
        matrixMulVecCLM (leadingMinor (saddleVMat π (P ζ))) := by
      have hc := hF_diff.hasFDerivAt.comp (0 : Fin k → ℂ)
        ((hasFDerivAt_const (𝕜 := ℂ) x (0 : Fin k → ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℂ) 0))
      rw [Function.comp_def] at hc
      exact hc.unique (hasFDerivAt_saddleResPoly_snd_zero (P := P) hP_symm)
    have hVds : ∀ h : Fin k → ℂ, (leadingMinor (saddleVMat π (P ζ))).mulVec (ds h) = h := fun h ↦ by
      have hsum := congrArg (fun L ↦ L h) hzero_clm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at hsum
      rw [show (h, ds h) = ContinuousLinearMap.inl ℂ _ _ h +
          ContinuousLinearMap.inr ℂ _ _ (ds h) by simp, map_add] at hsum
      have h1 := congrArg (fun L ↦ L h) hD1_eq
      have h2 := congrArg (fun L ↦ L (ds h)) hD2_eq
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        matrixMulVecCLM, ContinuousLinearMap.coe_mk', Matrix.mulVecLin_apply] at h1 h2
      rw [h1, h2] at hsum; exact (neg_add_eq_zero.mp hsum).symm
    have hR := leadingMinor_V_mul_J_AP_inv_J hπ_sum hP_symm (fun _ ↦ rfl) hAP_unit
    have hV_unit : IsUnit (leadingMinor (saddleVMat π (P ζ))).det :=
      isUnit_iff_exists_inv.mpr ⟨_, by rw [← Matrix.det_mul, hR, Matrix.det_one]⟩
    have hM_eq : (simplexJacobian k ℂ)ᵀ * (Matrix.diagonal π + P ζ)⁻¹ * simplexJacobian k ℂ =
        (leadingMinor (saddleVMat π (P ζ)))⁻¹ := by
      rw [← Matrix.one_mul (_ * _), ← Matrix.nonsing_inv_mul _ hV_unit, Matrix.mul_assoc, hR,
        Matrix.mul_one]
    intro h
    conv_rhs => rw [hM_eq, ← hVds h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV_unit,
      Matrix.one_mulVec]
  have hA_unit : IsUnit (Matrix.diagonal π).det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ hπ_ne a)
  have hAinv_mul : ∀ u : Fin (k + 1) → ℂ, ∀ a, ((Matrix.diagonal π)⁻¹.mulVec u) a = u a / π a :=
    fun u a ↦ by
      have ha := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit,
        Matrix.one_mulVec] : (Matrix.diagonal π).mulVec ((Matrix.diagonal π)⁻¹.mulVec u) = u) a
      rw [Matrix.mulVec_diagonal] at ha
      exact (eq_div_iff (hπ_ne a)).mpr (by rw [mul_comm]; exact ha)
  ext i j
  simp only [Matrix.neg_apply, complexHessian, Matrix.of_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set v₁ : Fin k → ℂ := Pi.single i (1 : ℂ)
  set v₂ : Fin k → ℂ := Pi.single j (1 : ℂ)
  have hclm_eval : HasFDerivAt (fun u ↦ fderiv ℂ (fun w ↦ saddleRateFn d P s' w ζ) u v₂)
      ((fderiv ℂ (fderiv ℂ (fun w ↦ saddleRateFn d P s' w ζ)) x).flip v₂) x := by
    simpa using (hf_an.fderiv.differentiableAt.hasFDerivAt).clm_apply (hasFDerivAt_const v₂ x)
  have hgrad_d : HasFDerivAt
      (fun u ↦ ∑ a : Fin (k + 1),
        (((d : ℂ) - 1) * Complex.log (simplexLift u a / π a) -
          (d : ℂ) * zeroExtend (s' u ζ) a) * tangentLift v₂ a)
      (∑ a : Fin (k + 1), tangentLift v₂ a •
        (((d : ℂ) - 1) • ((π a)⁻¹ • tangentLiftCLM a) -
          (d : ℂ) • ((zeroExtendCLM a).comp ds))) x :=
    HasFDerivAt.fun_sum fun a _ ↦ by
      have hdiv_d : HasFDerivAt (fun u ↦ simplexLift u a / π a) ((π a)⁻¹ • tangentLiftCLM a) x := by
        simpa [div_eq_mul_inv] using (hasFDerivAt_simplexLift_coord a x).mul_const (π a)⁻¹
      have hlog_d : HasFDerivAt (fun u ↦ Complex.log (simplexLift u a / π a))
          ((π a)⁻¹ • tangentLiftCLM a) x := by
        have h1 := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl
          (by rw [hlift, div_self (hπ_ne a), Complex.one_re]; exact zero_lt_one))))
          |>.comp_hasFDerivAt x hdiv_d
        simpa [Function.comp_def, hlift, div_self (hπ_ne a)] using h1
      simpa [mul_comm] using ((hlog_d.const_mul ((d : ℂ) - 1)).sub
        ((hasFDerivAt_zeroExtend_comp hs_an.differentiableAt.hasFDerivAt a).const_mul (d : ℂ)))
        |>.mul_const (tangentLift v₂ a)
  have hval := congrArg (fun L ↦ L v₁)
    ((hclm_eval.congr_of_eventuallyEq (hf_fderiv_nhds v₂).symm).unique hgrad_d)
  simp only [ContinuousLinearMap.flip_apply, FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_sub,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    tangentLiftCLM_apply, zeroExtendCLM_apply, smul_eq_mul] at hval
  have hrhs : ((simplexJacobian k ℂ)ᵀ * saddleHessianMat d π (P ζ) * simplexJacobian k ℂ) i j =
      dotProduct v₂ (((simplexJacobian k ℂ)ᵀ * saddleHessianMat d π (P ζ) *
        simplexJacobian k ℂ).mulVec v₁) := by
    have hsymm : ((simplexJacobian k ℂ)ᵀ * saddleHessianMat d π (P ζ) *
        simplexJacobian k ℂ).IsSymm := by
      have hH_s : (saddleHessianMat d π (P ζ))ᵀ = saddleHessianMat d π (P ζ) := by
        rw [saddleHessianMat, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
          Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
          Matrix.diagonal_transpose, hP_symm.eq]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hH_s, Matrix.mul_assoc]
    simp [v₁, v₂, Matrix.mulVec, dotProduct, Pi.single_apply, hsymm.apply i j]
  rw [hval, hrhs]
  have hterm_s : ∑ a : Fin (k + 1), tangentLift v₂ a * ((d : ℂ) * zeroExtend (ds v₁) a) =
      (d : ℂ) * dotProduct v₂ (((simplexJacobian k ℂ)ᵀ * (Matrix.diagonal π + P ζ)⁻¹ *
        simplexJacobian k ℂ).mulVec v₁) := by
    rw [← hds_eq v₁, show dotProduct v₂ (ds v₁) = ∑ a, tangentLift v₂ a * zeroExtend (ds v₁) a by
      rw [Fin.sum_univ_castSucc, dotProduct]; simp [tangentLift, zeroExtend], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_A : ∑ a : Fin (k + 1), tangentLift v₂ a * (((d : ℂ) - 1) * ((π a)⁻¹ *
        tangentLift v₁ a)) = ((d : ℂ) - 1) * dotProduct v₂ (((simplexJacobian k ℂ)ᵀ *
        (Matrix.diagonal π)⁻¹ * simplexJacobian k ℂ).mulVec v₁) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, simplexJacobian_mulVec,
      simplexJacobian_mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hAinv_mul _ a]; ring
  simp only [saddleHessianMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [← hterm_s, ← hterm_A, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma saddle_hessian_real_posDef {k d : ℕ} (hd : 2 ≤ d)
    {P_C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hP_real : ∀ a b, (P_C a b).im = 0)
    (hspec : LocalSpectrumCond d (fun a ↦ (vertexMarginal P_C a).re)
      (Matrix.of fun a b ↦ (P_C a b).re))
    {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : M = (simplexJacobian k ℂ)ᵀ * saddleHessianMat d (vertexMarginal P_C) P_C *
      simplexJacobian k ℂ) : (M.map Complex.re).PosDef := by
  let π₀ : Fin (k + 1) → ℝ := fun a ↦ (vertexMarginal P_C a).re
  let P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun a b ↦ (P_C a b).re
  have hP₀_eq : P_C = P₀.map ((↑) : ℝ → ℂ) := by ext a b; exact Complex.ext rfl (hP_real a b)
  have hπ₀_eq : vertexMarginal P_C = ofRealVec π₀ := funext fun a ↦
    Complex.ext rfl (by simp [vertexMarginal, hP_real, ofRealVec])
  have hJ : simplexJacobian k ℂ = (simplexJacobian k ℝ).map ((↑) : ℝ → ℂ) := by
    ext a j; refine Fin.lastCases (by simp [simplexJacobian, tangentLift, Pi.single_apply])
      (fun i ↦ by by_cases hij : i = j <;>
        simp [simplexJacobian, tangentLift, Pi.single_apply, hij]) a
  have hAP_eq : Matrix.diagonal (vertexMarginal P_C) + P_C =
      (Matrix.diagonal π₀ + P₀).map ((↑) : ℝ → ℂ) := by
    rw [hπ₀_eq, hP₀_eq]; ext a b; by_cases hab : a = b <;> simp [ofRealVec, hab]
  have hA_eq : Matrix.diagonal (vertexMarginal P_C) = (Matrix.diagonal π₀).map ((↑) : ℝ → ℂ) := by
    rw [hπ₀_eq]; ext a b; by_cases hab : a = b <;> simp [ofRealVec, hab]
  have hAP_inv : (Matrix.diagonal (vertexMarginal P_C) + P_C)⁻¹ =
      (Matrix.diagonal π₀ + P₀)⁻¹.map ((↑) : ℝ → ℂ) := by
    rw [hAP_eq]
    exact inv_map_ofReal (isUnit_iff_ne_zero.mpr (diag_add_P_posDef hd hspec).det_pos.ne')
  have hA_inv : (Matrix.diagonal (vertexMarginal P_C))⁻¹ =
      (Matrix.diagonal π₀)⁻¹.map ((↑) : ℝ → ℂ) := by
    rw [hA_eq]
    exact inv_map_ofReal (isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hspec.1 a).ne'))
  have hH_map : saddleHessianMat d (vertexMarginal P_C) P_C =
      (saddleHessianMat d π₀ P₀).map ((↑) : ℝ → ℂ) := by
    ext a b; simp [saddleHessianMat, hAP_inv, hA_inv]
  have hreal_M : M.map Complex.re =
      (simplexJacobian k ℝ)ᵀ * saddleHessianMat d π₀ P₀ * simplexJacobian k ℝ := by
    rw [hM, hJ, hH_map, show ((simplexJacobian k ℝ).map ((↑) : ℝ → ℂ))ᵀ =
        (simplexJacobian k ℝ)ᵀ.map ((↑) : ℝ → ℂ) from rfl, map_ofReal_mul, map_ofReal_mul]
    ext i j; simp
  rw [hreal_M]; exact constrained_hessian_posDef hd hspec

private lemma analyticAt_saddleRateFn {k k_par : ℕ} (d : ℕ) {U₀ : Set (Fin k_par → ℂ)}
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    {s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ}
    {q : (Fin k → ℂ) × (Fin k_par → ℂ)} (hqU : q.2 ∈ U₀)
    (hs'_an : AnalyticAt ℂ (Function.uncurry s') q)
    (hL_re : 0 < (saddleL (P q.2) (s' q.1 q.2)).re)
    (hρπ_re : ∀ a : Fin (k + 1), 0 < (simplexLift q.1 a / vertexMarginal (P q.2) a).re) :
    AnalyticAt ℂ (Function.uncurry (saddleRateFn d P s')) q := by
  have hπ_an : ∀ a, AnalyticAt ℂ
      (fun y : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ vertexMarginal (P y.2) a) q := fun a ↦
    Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
      AnalyticAt.comp (g := fun ζ ↦ P ζ a b) (f := Prod.snd) (hP_an a b q.2 hqU) analyticAt_snd
  have h1 : AnalyticAt ℂ (fun y : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ ∑ a : Fin (k + 1),
      simplexLift y.1 a * Complex.log (simplexLift y.1 a / vertexMarginal (P y.2) a)) q :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ ↦
      ((analyticAt_simplexLift_coord analyticAt_fst a).mul
        (AnalyticAt.comp (g := Complex.log) (analyticAt_complex_log (hρπ_re a))
          (((analyticAt_simplexLift_coord analyticAt_fst a).div (hπ_an a)
            (fun h0 ↦ by have := hρπ_re a; simp [h0] at this)).congr
            (Filter.Eventually.of_forall fun _ ↦ rfl)))).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h2 : AnalyticAt ℂ (fun y : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
      ∑ a : Fin (k + 1), simplexLift y.1 a * zeroExtend (s' y.1 y.2) a) q :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ ↦
      ((analyticAt_simplexLift_coord analyticAt_fst a).mul
        (analyticAt_zeroExtend_coord hs'_an a)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h3 : AnalyticAt ℂ (fun y : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
      Complex.log (saddleL (P y.2) (s' y.1 y.2))) q :=
    AnalyticAt.comp (g := Complex.log) (analyticAt_complex_log hL_re)
      (analyticAt_saddleL hP_an analyticAt_snd hqU hs'_an)
  exact ((((analyticAt_const (v := ((d : ℂ) - 1))).mul h1).sub
    ((analyticAt_const (v := (d : ℂ))).mul h2)).add
    ((analyticAt_const (v := ((d : ℂ) / 2))).mul h3)).congr
    (Filter.Eventually.of_forall fun y ↦ by simp [Function.uncurry, saddleRateFn])

private lemma saddle_real_of_im_zero {k k_par : ℕ} (d : ℕ)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    {s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ}
    {x : Fin k → ℝ} {t : Fin k_par → ℝ} {r_s : ℝ}
    (hP_im : ∀ a b, (P (ofRealVec t) a b).im = 0)
    (hs_ball : s' (ofRealVec x) (ofRealVec t) ∈ Metric.ball (0 : Fin k → ℂ) r_s)
    (hres : saddleResPoly P ((ofRealVec x, ofRealVec t), s' (ofRealVec x) (ofRealVec t)) = 0)
    (huniq : ∀ y ∈ Metric.ball (0 : Fin k → ℂ) r_s,
      saddleResPoly P ((ofRealVec x, ofRealVec t), y) = 0 → y = s' (ofRealVec x) (ofRealVec t))
    (hL_re : 0 < (saddleL (P (ofRealVec t)) (s' (ofRealVec x) (ofRealVec t))).re)
    (hρπ_re : ∀ a : Fin (k + 1),
      0 < (simplexLift (ofRealVec x) a / vertexMarginal (P (ofRealVec t)) a).re) :
    (∀ i : Fin k, (s' (ofRealVec x) (ofRealVec t) i).im = 0) ∧
      (saddleRateFn d P s' (ofRealVec x) (ofRealVec t)).im = 0 := by
  set s_val := s' (ofRealVec x) (ofRealVec t)
  let s_conj : Fin k → ℂ := fun i ↦ starRingEnd ℂ (s_val i)
  have hs_conj_ball : s_conj ∈ Metric.ball (0 : Fin k → ℂ) r_s := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖s_conj‖ = ‖s_val‖ := by
      simp only [Pi.norm_def, s_conj]
      exact congrArg _ (Finset.sup_congr rfl fun b _ ↦ by
        rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]; exact Complex.norm_conj (s_val b))
    rw [hnorm]; simpa [dist_zero_right] using Metric.mem_ball.mp hs_ball
  have hze_conj : ∀ a, zeroExtend s_conj a = starRingEnd ℂ (zeroExtend s_val a) :=
    Fin.lastCases (by simp [zeroExtend]) (fun i ↦ by simp [zeroExtend, s_conj])
  have hL_conj : saddleL (P (ofRealVec t)) s_conj =
      starRingEnd ℂ (saddleL (P (ofRealVec t)) s_val) := by
    simp only [saddleL, map_sum, map_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [Complex.conj_eq_iff_im.mpr (hP_im a b), hze_conj a, hze_conj b,
        ← map_add, Complex.exp_conj]
  have hres_conj : saddleResPoly P ((ofRealVec x, ofRealVec t), s_conj) = 0 := by
    funext i
    have hci : saddleResPoly P ((ofRealVec x, ofRealVec t), s_conj) i =
        starRingEnd ℂ (saddleResPoly P ((ofRealVec x, ofRealVec t), s_val) i) := by
      simp only [saddleResPoly, map_sub, map_sum, map_mul, hL_conj]
      congr 1
      · exact Finset.sum_congr rfl fun b _ ↦ by
          rw [Complex.conj_eq_iff_im.mpr (hP_im i.castSucc b), hze_conj i.castSucc, hze_conj b,
            ← map_add, Complex.exp_conj]
      · simp [ofRealVec]
    rw [hci, congrFun hres i, Pi.zero_apply, map_zero]
  have hs_eq : s_conj = s_val := huniq s_conj hs_conj_ball hres_conj
  have hs_im : ∀ i : Fin k, (s_val i).im = 0 := fun i ↦
    Complex.conj_eq_iff_im.mp (congrFun hs_eq i)
  refine ⟨hs_im, ?_⟩
  have hπ_im : ∀ a, (vertexMarginal (P (ofRealVec t)) a).im = 0 := fun a ↦ by
    simp [vertexMarginal, hP_im]
  have hρ_im : ∀ a, (simplexLift (ofRealVec x) a).im = 0 :=
    Fin.lastCases (by simp [simplexLift, ofRealVec]) (fun i ↦ by simp [simplexLift, ofRealVec])
  have hze_im : ∀ a, (zeroExtend s_val a).im = 0 :=
    Fin.lastCases (by simp [zeroExtend]) (fun i ↦ by simp [zeroExtend, hs_im i])
  have hlog_im : ∀ z : ℂ, 0 < z.re → z.im = 0 → (Complex.log z).im = 0 := fun z hre him ↦ by
    rw [show z = (z.re : ℂ) from Complex.ext rfl him, ← Complex.ofReal_log hre.le,
      Complex.ofReal_im]
  have hterm1 : (∑ a : Fin (k + 1), simplexLift (ofRealVec x) a *
      Complex.log (simplexLift (ofRealVec x) a / vertexMarginal (P (ofRealVec t)) a)).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by
      have hdiv : (simplexLift (ofRealVec x) a / vertexMarginal (P (ofRealVec t)) a).im = 0 := by
        rw [show simplexLift (ofRealVec x) a = ((simplexLift (ofRealVec x) a).re : ℂ) from
            Complex.ext rfl (hρ_im a),
          show vertexMarginal (P (ofRealVec t)) a = ((vertexMarginal (P (ofRealVec t)) a).re : ℂ)
            from Complex.ext rfl (hπ_im a), ← Complex.ofReal_div, Complex.ofReal_im]
      rw [Complex.mul_im, hρ_im a, hlog_im _ (hρπ_re a) hdiv]; ring
  have hterm2 : (∑ a : Fin (k + 1), simplexLift (ofRealVec x) a * zeroExtend s_val a).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [Complex.mul_im, hρ_im a, hze_im a]; ring
  have hterm3 : (Complex.log (saddleL (P (ofRealVec t)) s_val)).im = 0 :=
    hlog_im _ hL_re (Complex.conj_eq_iff_im.mp (by rw [← hL_conj, hs_eq]))
  change (((d : ℂ) - 1) * _ - (d : ℂ) * _ + ((d : ℂ) / 2) * _).im = 0
  rw [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_im, Complex.mul_im, hterm1,
    hterm2, hterm3]; norm_num

/-- **Lemma D.1 (`lem:gradient`)**: Given a complex-analytic family of symmetric edge-marginal
matrices `P(ζ)` (`∑_{a,b} P_{ab}(ζ) = 1`) that is real at `t₀` and satisfies `LocalSpectrumCond`
at `t₀` (`2 ≤ d`), there exist open neighborhoods `D` of `x₀ = headCoords π₀` and `U ⊆ U₀` of `t₀`
and a holomorphic multiplier branch `s' : D × U → ℂ^k` such that:
1. `s'` and `f = saddleRateFn d P s'` are analytic on `D × U`, with `s'(p(ζ), ζ) = 0`,
   `f(p(ζ), ζ) = 0`, and `D_x f(p(ζ), ζ) = 0` for all `ζ ∈ U`;
2. `Q^*(P(ζ), s'(x, ζ))` has row sums `simplexLift x`, and `Re L > 0`, `Re (ρ_a / π_a) > 0`;
3. `s'(x, t)` and `f(x, t)` are real at every real `(x, t) ∈ D × U` where `P(t)` is real;
4. `D_x f(x, ζ)` satisfies `eq:grad_f` on `D × U`, and `-complexHessian (f · ζ) (p ζ) = Jᵀ H(ζ) J`
   (`eq:hessian`) for all `ζ ∈ U`;
5. `((-complexHessian (f · t₀) x₀).map Complex.re).PosDef` (for `complex_discrete_laplace`). -/
theorem lem_gradient {k k_par d : ℕ} (hd : 2 ≤ d)
    {U₀ : Set (Fin k_par → ℂ)} (hU₀ : IsOpen U₀)
    {t₀ : Fin k_par → ℝ} (ht₀ : ofRealVec t₀ ∈ U₀)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    (hP_symm : ∀ ζ ∈ U₀, (P ζ).IsSymm)
    (hP_sum : ∀ ζ ∈ U₀, ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b = 1)
    (hP_t₀_real : ∀ a b, (P (ofRealVec t₀) a b).im = 0)
    (hspec : LocalSpectrumCond d
      (fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re)
      (Matrix.of fun a b ↦ (P (ofRealVec t₀) a b).re)) :
    let π₀ : Fin (k + 1) → ℝ := fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re
    let x₀ : Fin k → ℝ := headCoords π₀
    let p : (Fin k_par → ℂ) → Fin k → ℂ := fun ζ ↦ headCoords (vertexMarginal (P ζ))
    ∃ (D : Set (Fin k → ℂ)) (U : Set (Fin k_par → ℂ))
      (s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ),
      let f := saddleRateFn d P s'
      IsOpen D ∧ ofRealVec x₀ ∈ D ∧ IsOpen U ∧ ofRealVec t₀ ∈ U ∧ U ⊆ U₀ ∧
      Set.MapsTo p U D ∧ p (ofRealVec t₀) = ofRealVec x₀ ∧
      AnalyticOnNhd ℂ (Function.uncurry s') (D ×ˢ U) ∧
      AnalyticOnNhd ℂ (Function.uncurry f) (D ×ˢ U) ∧
      (∀ ζ ∈ U, s' (p ζ) ζ = 0 ∧ f (p ζ) ζ = 0 ∧ fderiv ℂ (fun u ↦ f u ζ) (p ζ) = 0) ∧
      (∀ x ∈ D, ∀ ζ ∈ U,
        0 < (saddleL (P ζ) (s' x ζ)).re ∧
        (∀ a : Fin (k + 1), 0 < (simplexLift x a / vertexMarginal (P ζ) a).re) ∧
        (∀ a : Fin (k + 1), ∑ b : Fin (k + 1), saddleQ (P ζ) (s' x ζ) a b = simplexLift x a)) ∧
      (∀ (x : Fin k → ℝ) (t : Fin k_par → ℝ),
        ofRealVec x ∈ D → ofRealVec t ∈ U → (∀ a b, (P (ofRealVec t) a b).im = 0) →
        (∀ i : Fin k, (s' (ofRealVec x) (ofRealVec t) i).im = 0) ∧
          (f (ofRealVec x) (ofRealVec t)).im = 0) ∧
      (∀ x ∈ D, ∀ ζ ∈ U, ∀ h : Fin k → ℂ,
        fderiv ℂ (fun u ↦ f u ζ) x h =
          ∑ a : Fin (k + 1),
            (((d : ℂ) - 1) * Complex.log (simplexLift x a / vertexMarginal (P ζ) a) -
              (d : ℂ) * zeroExtend (s' x ζ) a) * tangentLift h a) ∧
      (∀ ζ ∈ U,
        IsUnit (Matrix.diagonal (vertexMarginal (P ζ)) + P ζ).det ∧
        -complexHessian (fun u ↦ f u ζ) (p ζ) =
          (simplexJacobian k ℂ)ᵀ * saddleHessianMat d (vertexMarginal (P ζ)) (P ζ) *
            simplexJacobian k ℂ) ∧
      ((-complexHessian (fun u ↦ f u (ofRealVec t₀)) (ofRealVec x₀)).map Complex.re).PosDef := by
  intro π₀ x₀ p
  set z₀ : Fin k_par → ℂ := ofRealVec t₀
  set w₀ : Fin k → ℂ := ofRealVec x₀
  let P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun a b ↦ (P z₀ a b).re
  have hP₀_eq : P z₀ = P₀.map ((↑) : ℝ → ℂ) := by ext a b; exact Complex.ext rfl (hP_t₀_real a b)
  have hπ₀_eq : vertexMarginal (P z₀) = ofRealVec π₀ := funext fun a ↦
    Complex.ext rfl (by simp [vertexMarginal, hP_t₀_real, ofRealVec])
  have hp_t₀ : p z₀ = w₀ := by funext i; exact congrFun hπ₀_eq i.castSucc
  have hV₀_unit : IsUnit (leadingMinor (saddleVMat (vertexMarginal (P z₀)) (P z₀))).det := by
    have hEq : leadingMinor (saddleVMat (vertexMarginal (P z₀)) (P z₀)) =
        (leadingMinor (saddleVMat π₀ P₀)).map ((↑) : ℝ → ℂ) := by
      rw [hπ₀_eq, hP₀_eq]; ext i j
      by_cases hij : i = j <;>
        simp [leadingMinor, saddleVMat, ofRealVec, Matrix.vecMulVec_apply, hij]
    rw [hEq]
    exact isUnit_det_map_ofReal
      (isUnit_iff_ne_zero.mpr (leadingMinor_V_posDef hd hspec).det_pos.ne')
  have hAP₀_unit : IsUnit (Matrix.diagonal (vertexMarginal (P z₀)) + P z₀).det := by
    have hEq : Matrix.diagonal (vertexMarginal (P z₀)) + P z₀ =
        (Matrix.diagonal π₀ + P₀).map ((↑) : ℝ → ℂ) := by
      rw [hπ₀_eq, hP₀_eq]; ext a b; by_cases hab : a = b <;> simp [ofRealVec, hab]
    rw [hEq]
    exact isUnit_det_map_ofReal (isUnit_iff_ne_zero.mpr (diag_add_P_posDef hd hspec).det_pos.ne')
  have hF_zero : saddleResPoly P ((w₀, z₀), 0) = 0 := funext fun i ↦ by
    simp [saddleResPoly, zeroExtend_zero_apply, saddleL_zero_eq_one (hP_sum z₀ ht₀), ← hp_t₀, p,
      headCoords, vertexMarginal]
  have hF_deriv : HasFDerivAt (fun s' ↦ saddleResPoly P ((w₀, z₀), s'))
      ((matrixMulVecCLE hV₀_unit : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ))) 0 := by
    change HasFDerivAt (fun s' ↦ saddleResPoly P ((w₀, z₀), s'))
      (matrixMulVecCLM (leadingMinor (saddleVMat (vertexMarginal (P z₀)) (P z₀)))) 0
    rw [← hp_t₀]; exact hasFDerivAt_saddleResPoly_snd_zero (P := P) (hP_symm z₀ ht₀)
  obtain ⟨W, V, g, hW_open, hwzW, hV_open, h0V, hg0, hg_an, _, hfg⟩ :=
    (analyticAt_saddleResPoly hP_an ht₀).exists_analyticOnNhd_implicit hF_zero
      (matrixMulVecCLE hV₀_unit) hF_deriv
  obtain ⟨r_s, hr_s, hball_V⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  have hp_an : AnalyticOnNhd ℂ p U₀ := fun ζ hζ ↦ analyticAt_pi_iff.mpr fun i ↦
    Finset.analyticAt_fun_sum Finset.univ fun b _ ↦ hP_an i.castSucc b ζ hζ
  have hdetAP_cont : ContinuousAt (fun ζ ↦ (Matrix.diagonal (vertexMarginal (P ζ)) + P ζ).det)
      z₀ :=
    (Continuous.matrix_det (continuous_id : Continuous (fun M :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ M))).continuousAt.comp
      (continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦ by
        have hπa := (Finset.analyticAt_fun_sum Finset.univ fun c _ ↦ hP_an a c z₀ ht₀).continuousAt
        by_cases hab : a = b
        · subst hab
          exact (hπa.add (hP_an a a z₀ ht₀).continuousAt).congr
            (Filter.Eventually.of_forall fun _ ↦ by simp [vertexMarginal])
        · exact (hP_an a b z₀ ht₀).continuousAt.congr
            (Filter.Eventually.of_forall fun _ ↦ by simp [hab]))
  have hL_ev : ∀ᶠ q : (Fin k → ℂ) × (Fin k_par → ℂ) in 𝓝 (w₀, z₀),
      0 < (saddleL (P q.2) (g q)).re := by
    have hL_cont : ContinuousAt (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
        (saddleL (P q.2) (g q)).re) (w₀, z₀) :=
      Complex.continuous_re.continuousAt.comp
        (analyticAt_saddleL hP_an analyticAt_snd ht₀ (hg_an _ hwzW)).continuousAt
    exact hL_cont.eventually (isOpen_Ioi.mem_nhds
      (show (0 : ℝ) < (saddleL (P z₀) (g (w₀, z₀))).re by
        rw [hg0, saddleL_zero_eq_one (hP_sum z₀ ht₀), Complex.one_re]; exact zero_lt_one))
  have hρπ_ev : ∀ᶠ q : (Fin k → ℂ) × (Fin k_par → ℂ) in 𝓝 (w₀, z₀),
      ∀ a : Fin (k + 1), 0 < (simplexLift q.1 a / vertexMarginal (P q.2) a).re := by
    refine Filter.eventually_all.mpr fun a ↦ ?_
    have hπne : vertexMarginal (P z₀) a ≠ 0 := by
      rw [hπ₀_eq]; exact Complex.ofReal_ne_zero.mpr (hspec.1 a).ne'
    have h2 : ContinuousAt (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
        vertexMarginal (P q.2) a) (w₀, z₀) :=
      (Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
        AnalyticAt.comp (g := fun ζ ↦ P ζ a b) (f := Prod.snd) (hP_an a b z₀ ht₀)
          analyticAt_snd).continuousAt
    have hcont := Complex.continuous_re.continuousAt.comp
      ((analyticAt_simplexLift_coord analyticAt_fst a).continuousAt.div h2 hπne)
    have hlift : simplexLift w₀ = vertexMarginal (P z₀) := by
      rw [← hp_t₀]; exact simplexLift_headCoords (by simpa [vertexMarginal] using hP_sum z₀ ht₀)
    exact hcont.eventually (isOpen_Ioi.mem_nhds
      (show (0 : ℝ) < (simplexLift w₀ a / vertexMarginal (P z₀) a).re by
        rw [hlift, div_self hπne, Complex.one_re]; exact zero_lt_one))
  have hgood_nhds : ∀ᶠ q : (Fin k → ℂ) × (Fin k_par → ℂ) in 𝓝 (w₀, z₀),
      q ∈ W ∧ q.2 ∈ U₀ ∧ g q ∈ Metric.ball 0 r_s ∧ 0 < (saddleL (P q.2) (g q)).re ∧
      (∀ a : Fin (k + 1), 0 < (simplexLift q.1 a / vertexMarginal (P q.2) a).re) ∧
      IsUnit (Matrix.diagonal (vertexMarginal (P q.2)) + P q.2).det :=
    Filter.Eventually.and (hW_open.mem_nhds hwzW)
      (Filter.Eventually.and (continuous_snd.continuousAt.preimage_mem_nhds (hU₀.mem_nhds ht₀))
        (Filter.Eventually.and ((hg_an _ hwzW).continuousAt.preimage_mem_nhds
          (by rw [hg0]; exact Metric.ball_mem_nhds 0 hr_s))
          (hL_ev.and (hρπ_ev.and ((continuous_snd.continuousAt.eventually (hdetAP_cont.eventually
            (isOpen_ne.mem_nhds (isUnit_iff_ne_zero.mp hAP₀_unit)))).mono
            fun _ ↦ isUnit_iff_ne_zero.mpr)))))
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hgood_nhds
  obtain ⟨D₁, hD₁_nhds, U₁, hU₁_nhds, hDU_good⟩ := hgood_nhds
  obtain ⟨D, hD_sub, hD_open, hw₀D⟩ := _root_.mem_nhds_iff.mp hD₁_nhds
  obtain ⟨U₂, hU₂_sub, hU₂_open, hz₀U₂⟩ := _root_.mem_nhds_iff.mp hU₁_nhds
  obtain ⟨U₃, hU₃_sub, hU₃_open, hz₀U₃⟩ := _root_.mem_nhds_iff.mp
    ((hp_an z₀ ht₀).continuousAt.preimage_mem_nhds (hp_t₀ ▸ hD_open.mem_nhds hw₀D))
  let U : Set (Fin k_par → ℂ) := U₂ ∩ U₃
  let s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ := fun x ζ ↦ g (x, ζ)
  let f := saddleRateFn d P s'
  have hgood : ∀ x ∈ D, ∀ ζ ∈ U, (x, ζ) ∈ W ∧ ζ ∈ U₀ ∧ s' x ζ ∈ Metric.ball 0 r_s ∧
      0 < (saddleL (P ζ) (s' x ζ)).re ∧
      (∀ a : Fin (k + 1), 0 < (simplexLift x a / vertexMarginal (P ζ) a).re) ∧
      IsUnit (Matrix.diagonal (vertexMarginal (P ζ)) + P ζ).det :=
    fun x hx ζ hζ ↦ hDU_good ⟨hD_sub hx, hU₂_sub hζ.1⟩
  have hU_sub_U₀ : U ⊆ U₀ := fun ζ hζ ↦ (hgood w₀ hw₀D ζ hζ).2.1
  have hp_maps : Set.MapsTo p U D := fun ζ hζ ↦ hU₃_sub hζ.2
  have hs'_an : AnalyticOnNhd ℂ (Function.uncurry s') (D ×ˢ U) := fun q hq ↦
    hg_an q (hgood q.1 hq.1 q.2 hq.2).1
  have hres_zero : ∀ x ∈ D, ∀ ζ ∈ U, saddleResPoly P ((x, ζ), s' x ζ) = 0 := fun x hx ζ hζ ↦
    (hfg (x, ζ) (hgood x hx ζ hζ).1 (s' x ζ) (hball_V (hgood x hx ζ hζ).2.2.1)).mpr rfl
  have hs'_stat : ∀ ζ ∈ U, s' (p ζ) ζ = 0 := fun ζ hζ ↦
    ((hfg (p ζ, ζ) (hgood (p ζ) (hp_maps hζ) ζ hζ).1 0 h0V).mp (funext fun i ↦ by
      simp [saddleResPoly, zeroExtend_zero_apply, saddleL_zero_eq_one (hP_sum ζ (hU_sub_U₀ hζ)),
        p, headCoords, vertexMarginal])).symm
  have hf_an : AnalyticOnNhd ℂ (Function.uncurry f) (D ×ˢ U) := fun q hq ↦
    let hq_good := hgood q.1 hq.1 q.2 hq.2
    analyticAt_saddleRateFn d hP_an hq_good.2.1 (hs'_an q hq) hq_good.2.2.2.1 hq_good.2.2.2.2.1
  have hf_fderiv : ∀ x ∈ D, ∀ ζ ∈ U, ∀ h : Fin k → ℂ,
      fderiv ℂ (fun u ↦ f u ζ) x h =
        ∑ a : Fin (k + 1),
          (((d : ℂ) - 1) * Complex.log (simplexLift x a / vertexMarginal (P ζ) a) -
            (d : ℂ) * zeroExtend (s' x ζ) a) * tangentLift h a := fun x hx ζ hζ h ↦ by
    have hq_good := hgood x hx ζ hζ
    rw [(hasFDerivAt_saddleRateFn d (hP_symm ζ hq_good.2.1) hq_good.2.2.2.1
      hq_good.2.2.2.2.1 (hres_zero x hx ζ hζ)
      (analyticAt_slice (hs'_an (x, ζ) ⟨hx, hζ⟩)).differentiableAt).fderiv]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      tangentLiftCLM_apply]
  have hf_stat : ∀ ζ ∈ U, f (p ζ) ζ = 0 ∧ fderiv ℂ (fun u ↦ f u ζ) (p ζ) = 0 := fun ζ hζ ↦ by
    have hq_good := hgood (p ζ) (hp_maps hζ) ζ hζ
    have hlift : simplexLift (p ζ) = vertexMarginal (P ζ) :=
      simplexLift_headCoords (by simpa [vertexMarginal] using hP_sum ζ hq_good.2.1)
    have hπ_ne : ∀ a, vertexMarginal (P ζ) a ≠ 0 := fun a h0 ↦ by
      have := hq_good.2.2.2.2.1 a; simp [h0] at this
    refine ⟨?_, ?_⟩
    · simp only [f, saddleRateFn, hlift, hs'_stat ζ hζ, saddleL_zero_eq_one (hP_sum ζ hq_good.2.1),
        Complex.log_one, mul_zero, add_zero]
      have hdiv : ∀ a, vertexMarginal (P ζ) a / vertexMarginal (P ζ) a = 1 :=
        fun a ↦ div_self (hπ_ne a)
      simp [hdiv, zeroExtend_zero_apply]
    · ext h; rw [hf_fderiv (p ζ) (hp_maps hζ) ζ hζ h]; simp only [hlift, hs'_stat ζ hζ, zero_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [div_self (hπ_ne a), Complex.log_one, zeroExtend_zero_apply]; ring
  have hhess : ∀ ζ ∈ U, -complexHessian (fun u ↦ f u ζ) (p ζ) =
      (simplexJacobian k ℂ)ᵀ * saddleHessianMat d (vertexMarginal (P ζ)) (P ζ) *
        simplexJacobian k ℂ := fun ζ hζ ↦ by
    have hq_good := hgood (p ζ) (hp_maps hζ) ζ hζ
    exact saddle_hessian_eq d hP_an hq_good.2.1 (hP_symm ζ hq_good.2.1) (hP_sum ζ hq_good.2.1)
      (fun a h0 ↦ by have := hq_good.2.2.2.2.1 a; simp [h0] at this) hq_good.2.2.2.2.2
      (hs'_stat ζ hζ) (analyticAt_slice (hs'_an (p ζ, ζ) ⟨hp_maps hζ, hζ⟩))
      (Filter.mem_of_superset (hD_open.mem_nhds (hp_maps hζ)) fun u hu ↦ hres_zero u hu ζ hζ)
      (analyticAt_slice (hf_an (p ζ, ζ) ⟨hp_maps hζ, hζ⟩))
      (fun v₂ ↦ Filter.mem_of_superset (hD_open.mem_nhds (hp_maps hζ))
        fun u hu ↦ hf_fderiv u hu ζ hζ v₂)
  exact ⟨D, U, s', hD_open, hw₀D, hU₂_open.inter hU₃_open, ⟨hz₀U₂, hz₀U₃⟩, hU_sub_U₀, hp_maps,
    hp_t₀, hs'_an, hf_an, fun ζ hζ ↦ ⟨hs'_stat ζ hζ, (hf_stat ζ hζ).1, (hf_stat ζ hζ).2⟩,
    fun x hx ζ hζ ↦ ⟨(hgood x hx ζ hζ).2.2.2.1, (hgood x hx ζ hζ).2.2.2.2.1,
      saddleQ_rowSum_of_res_zero
        (fun h0 ↦ by have hlt := (hgood x hx ζ hζ).2.2.2.1; simp [h0] at hlt)
        (hres_zero x hx ζ hζ)⟩,
    fun x t hx ht hP_im ↦
      let hq_good := hgood (ofRealVec x) hx (ofRealVec t) ht
      saddle_real_of_im_zero d hP_im hq_good.2.2.1 (hres_zero _ hx _ ht)
        (fun y hy h0 ↦ (hfg (ofRealVec x, ofRealVec t) hq_good.1 y (hball_V hy)).mp h0)
        hq_good.2.2.2.1 hq_good.2.2.2.2.1,
    hf_fderiv, fun ζ hζ ↦ ⟨(hgood (p ζ) (hp_maps hζ) ζ hζ).2.2.2.2.2, hhess ζ hζ⟩,
    saddle_hessian_real_posDef hd hP_t₀_real hspec (by simpa [hp_t₀] using hhess z₀ ⟨hz₀U₂, hz₀U₃⟩)⟩

end SaddleAndGradient

/-! ### 2. Local Quadratic Gap (Lemma D.2) -/

section LocalQuadraticGap

private lemma norm_ofRealVec_sub {k : ℕ} (u v : Fin k → ℝ) :
    ‖ofRealVec u - ofRealVec v‖ = ‖u - v‖ := by
  simp only [Pi.norm_def]
  exact congrArg _ (Finset.sup_congr rfl fun i _ ↦ by
    rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
    simp [ofRealVec, ← Complex.ofReal_sub, Complex.norm_real])

private lemma pi_norm_sq_le_sum_sq {k : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (u : Fin k → E) : ‖u‖ ^ 2 ≤ ∑ i : Fin k, ‖u i‖ ^ 2 := by
  have hle : ‖u‖ ≤ Real.sqrt (∑ i : Fin k, ‖u i‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (u i))]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  calc ‖u‖ ^ 2 = ‖u‖ * ‖u‖ := sq _
    _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖u i‖ ^ 2) :=
          mul_self_le_mul_self (norm_nonneg _) hle
    _ = ∑ i, ‖u i‖ ^ 2 := Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma real_quad_upper_of_second_deriv_le {ψ ψ' ψ'' : ℝ → ℝ} {M : ℝ}
    (h0 : ψ 0 = 0) (hd0 : ψ' 0 = 0)
    (h1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' τ) τ)
    (h2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' τ) τ)
    (hbound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ψ'' τ ≤ -2 * M) :
    ψ 1 ≤ -M := by
  let g : ℝ → ℝ := fun τ ↦ ψ τ + M * τ ^ 2
  let g' : ℝ → ℝ := fun τ ↦ ψ' τ + 2 * M * τ
  have hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ hτ ↦
    (h1 τ hτ).add (by convert ((hasDerivAt_pow 2 τ).const_mul M) using 1; ring)
  have hg' : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (ψ'' τ + 2 * M) τ := fun τ hτ ↦
    (h2 τ hτ).add (by simpa using (hasDerivAt_id' τ).const_mul (2 * M))
  have hanti' : AntitoneOn g' (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun τ hτ ↦ (hg' τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hg' τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ by linarith [hbound τ (interior_subset hτ)])
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hg τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ by
        simpa [g', hd0] using hanti' ⟨le_rfl, zero_le_one⟩ (interior_subset hτ)
          (interior_subset hτ).1)
  have h10 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [g, h0, zero_pow two_ne_zero, one_pow, mul_zero, mul_one, add_zero] at h10; linarith

private lemma continuousOn_complexHessian_entry {k k_par : ℕ}
    {D : Set (Fin k → ℂ)} {U : Set (Fin k_par → ℂ)} (hD : IsOpen D)
    {f : (Fin k → ℂ) → (Fin k_par → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ (Function.uncurry f) (D ×ˢ U)) (i j : Fin k) :
    ContinuousOn (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
      complexHessian (fun u ↦ f u q.2) q.1 i j) (D ×ˢ U) := by
  let F := Function.uncurry f
  let ei : (Fin k → ℂ) × (Fin k_par → ℂ) := (Pi.single i (1 : ℂ), 0)
  let ej : (Fin k → ℂ) × (Fin k_par → ℂ) := (Pi.single j (1 : ℂ), 0)
  have hFj : AnalyticOnNhd ℂ (fun q ↦ fderiv ℂ F q ej) (D ×ˢ U) := fun q hq ↦
    ((ContinuousLinearMap.apply ℂ ℂ ej).analyticAt _).comp (hf.fderiv q hq)
  have hFij : AnalyticOnNhd ℂ (fun q ↦ fderiv ℂ (fun q' ↦ fderiv ℂ F q' ej) q ei) (D ×ˢ U) :=
    fun q hq ↦ ((ContinuousLinearMap.apply ℂ ℂ ei).analyticAt _).comp (hFj.fderiv q hq)
  refine hFij.continuousOn.congr fun q hq ↦ ?_
  simp only [complexHessian, Matrix.of_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hinl : ∀ u : Fin k → ℂ, HasFDerivAt (fun u' : Fin k → ℂ ↦ (u', q.2))
      (ContinuousLinearMap.inl ℂ (Fin k → ℂ) (Fin k_par → ℂ)) u :=
    fun u ↦ (hasFDerivAt_id u).prodMk (hasFDerivAt_const q.2 u)
  have h2 : HasFDerivAt (fun u ↦ fderiv ℂ (fun u' ↦ f u' q.2) u (Pi.single j 1))
      ((fderiv ℂ (fun q' ↦ fderiv ℂ F q' ej) q).comp
        (ContinuousLinearMap.inl ℂ (Fin k → ℂ) (Fin k_par → ℂ))) q.1 :=
    ((hFj q hq).differentiableAt.hasFDerivAt.comp q.1 (hinl q.1)).congr_of_eventuallyEq
      (Filter.mem_of_superset (hD.mem_nhds hq.1) fun u hu ↦ by
        have hfd := ((hf (u, q.2) ⟨hu, hq.2⟩).differentiableAt.hasFDerivAt.comp u (hinl u)).fderiv
        rw [Function.comp_def] at hfd
        exact congrArg (fun L : (Fin k → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j 1)) hfd)
  have h2' : HasFDerivAt (fun u ↦ fderiv ℂ (fun u' ↦ f u' q.2) u (Pi.single j 1))
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).comp
        (fderiv ℂ (fderiv ℂ (fun u' ↦ f u' q.2)) q.1)) q.1 := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).hasFDerivAt.comp q.1
        (analyticAt_slice (hf q hq)).fderiv.differentiableAt.hasFDerivAt
  exact congrArg (fun L : (Fin k → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) (h2'.unique h2)

private lemma re_line_second_deriv {k : ℕ} {D : Set (Fin k → ℂ)}
    {φ : (Fin k → ℂ) → ℂ} (hφ : AnalyticOnNhd ℂ φ D)
    {x_t h : Fin k → ℝ} (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ofRealVec (x_t + τ • h) ∈ D) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (φ (ofRealVec (x_t + s • h))).re)
        ((fderiv ℂ φ (ofRealVec (x_t + τ • h)) (ofRealVec h)).re) τ) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (fderiv ℂ φ (ofRealVec (x_t + s • h)) (ofRealVec h)).re)
        (∑ i : Fin k, ∑ j : Fin k,
          h i * h j * (complexHessian φ (ofRealVec (x_t + τ • h)) i j).re) τ) := by
  let γ : ℝ → Fin k → ℂ := fun s ↦ ofRealVec (x_t + s • h)
  have hγ : ∀ τ : ℝ, HasDerivAt γ (ofRealVec h) τ := fun τ ↦ by
    have heq : γ = fun s : ℝ ↦ ofRealVec x_t + s • ofRealVec h := by
      funext s; ext i; simp [γ, ofRealVec, Complex.real_smul]
    rw [heq]; simpa using ((hasDerivAt_id' τ).smul_const (ofRealVec h)).const_add (ofRealVec x_t)
  have hvec : ofRealVec h = ∑ i : Fin k, (h i : ℂ) • (Pi.single i (1 : ℂ) : Fin k → ℂ) := by
    ext j; simp [ofRealVec, Finset.sum_apply, Pi.single_apply]
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hd := ((hφ (γ τ) (hseg τ hτ)).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt τ (hγ τ)
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hd
  · have hg_d : HasFDerivAt (fun u ↦ fderiv ℂ φ u (ofRealVec h))
        ((fderiv ℂ (fderiv ℂ φ) (γ τ)).flip (ofRealVec h)) (γ τ) := by
      simpa using ((hφ (γ τ) (hseg τ hτ)).fderiv.differentiableAt.hasFDerivAt).clm_apply
        (hasFDerivAt_const (ofRealVec h) (γ τ))
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
      ((hg_d.restrictScalars ℝ).comp_hasDerivAt τ (hγ τ))
    have hval : (fderiv ℂ (fderiv ℂ φ) (γ τ) (ofRealVec h) (ofRealVec h)).re =
        ∑ i : Fin k, ∑ j : Fin k, h i * h j * (complexHessian φ (γ τ) i j).re := by
      conv_lhs => rw [hvec]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.re_sum, complexHessian,
        Matrix.of_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, mul_comm (h j : ℂ), ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    simpa [Function.comp_def, ContinuousLinearMap.flip_apply, hval] using hre

private lemma saddleQ_lipschitz_on_ball {k k_par : ℕ}
    {U₀ : Set (Fin k_par → ℂ)} {D : Set (Fin k → ℂ)} {U : Set (Fin k_par → ℂ)}
    (hD : IsOpen D) (hU : IsOpen U) (hU_sub : U ⊆ U₀)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    {s' : (Fin k → ℂ) → (Fin k_par → ℂ) → Fin k → ℂ}
    (hs'_an : AnalyticOnNhd ℂ (Function.uncurry s') (D ×ˢ U))
    (hL_ne : ∀ x ∈ D, ∀ ζ ∈ U, saddleL (P ζ) (s' x ζ) ≠ 0)
    {w₀ : Fin k → ℂ} (hw₀ : w₀ ∈ D) {z₀ : Fin k_par → ℂ} (hz₀ : z₀ ∈ U) :
    ∃ r₁ r₂ C_Q : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ 0 ≤ C_Q ∧
      Metric.closedBall w₀ r₁ ⊆ D ∧ Metric.closedBall z₀ r₂ ⊆ U ∧
      ∀ x₁ ∈ Metric.closedBall w₀ r₁, ∀ x₂ ∈ Metric.closedBall w₀ r₁,
        ∀ ζ ∈ Metric.closedBall z₀ r₂,
          ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            ‖saddleQ (P ζ) (s' x₁ ζ) a b - saddleQ (P ζ) (s' x₂ ζ) a b‖ ^ 2 ≤
            C_Q * ∑ i : Fin k, ‖x₁ i - x₂ i‖ ^ 2 := by
  obtain ⟨rD, hrD, hballD⟩ := Metric.isOpen_iff.mp hD w₀ hw₀
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r₁ := rD / 2; let r₂ := rU / 2
  have hcbD : Metric.closedBall w₀ r₁ ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hrD)).trans hballD
  have hcbU : Metric.closedBall z₀ r₂ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hrU)).trans hballU
  let K : Set ((Fin k → ℂ) × (Fin k_par → ℂ)) := Metric.closedBall w₀ r₁ ×ˢ Metric.closedBall z₀ r₂
  have hK_sub : K ⊆ D ×ˢ U := Set.prod_mono hcbD hcbU
  have hQ_an : ∀ a b : Fin (k + 1), AnalyticOnNhd ℂ
      (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦ saddleQ (P q.2) (s' q.1 q.2) a b) (D ×ˢ U) :=
    fun a b q hq ↦
      (((AnalyticAt.comp (g := fun ζ ↦ P ζ a b) (f := Prod.snd) (hP_an a b q.2 (hU_sub hq.2))
          analyticAt_snd).mul
        ((analyticAt_zeroExtend_coord (hs'_an q hq) a).add
          (analyticAt_zeroExtend_coord (hs'_an q hq) b)).cexp).div
        (analyticAt_saddleL hP_an analyticAt_snd (hU_sub hq.2) (hs'_an q hq))
        (hL_ne q.1 hq.1 q.2 hq.2)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [saddleQ, Function.uncurry])
  have hbound_ab : ∀ a b : Fin (k + 1), ∃ M : ℝ, 0 ≤ M ∧
      ∀ q ∈ K, ‖fderiv ℂ (fun y : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
        saddleQ (P y.2) (s' y.1 y.2) a b) q‖ ≤ M := fun a b ↦ by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall w₀ r₁).prod (isCompact_closedBall z₀ r₂))
      |>.exists_bound_of_continuousOn ((hQ_an a b).fderiv.continuousOn.mono hK_sub)
    exact ⟨max M 0, le_max_right _ _, fun q hq ↦ (hM q hq).trans (le_max_left _ _)⟩
  choose M hM_nn hM_le using hbound_ab
  refine ⟨r₁, r₂, ∑ a, ∑ b, M a b ^ 2, half_pos hrD, half_pos hrU,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, hcbD, hcbU,
    fun x₁ hx₁ x₂ hx₂ ζ hζ ↦ ?_⟩
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  have hlip := ((convex_closedBall w₀ r₁).prod (convex_closedBall z₀ r₂))
    |>.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq ↦ (hQ_an a b q (hK_sub hq)).differentiableAt) (hM_le a b)
      (show (x₂, ζ) ∈ K from ⟨hx₂, hζ⟩) (show (x₁, ζ) ∈ K from ⟨hx₁, hζ⟩)
  rw [show ‖((x₁, ζ) : (Fin k → ℂ) × (Fin k_par → ℂ)) - (x₂, ζ)‖ = ‖x₁ - x₂‖ by
    simp [Prod.norm_def]] at hlip
  have hsq : ‖saddleQ (P ζ) (s' x₁ ζ) a b - saddleQ (P ζ) (s' x₂ ζ) a b‖ ^ 2 ≤
      M a b ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hlip
    nlinarith [sq_nonneg (M a b), sq_nonneg ‖x₁ - x₂‖]
  exact hsq.trans (mul_le_mul_of_nonneg_left (pi_norm_sq_le_sum_sq (x₁ - x₂)) (sq_nonneg _))

/-- **Lemma D.2 (`lem:local-gap`)**: Under `LocalSpectrumCond` at `t₀` (`2 ≤ d`), there exist open
real neighborhoods `B₀` of `π(t₀)` and `U_R` of `t₀` and a constant `c > 0` such that for every
`t ∈ U_R` where `P(t)` is real and entrywise nonnegative, every `ρ ∈ B₀`, and every edge marginal
`Q` with vertex marginal `ρ` and `Q ≪ P(t)`,
`Φ_t(ρ, Q) ≤ -c (‖ρ - π(t)‖₂² + ‖Q - P(t)‖_F²)`. -/
theorem lem_local_gap {k k_par d : ℕ} (hd : 2 ≤ d)
    {U₀ : Set (Fin k_par → ℂ)} (hU₀ : IsOpen U₀)
    {t₀ : Fin k_par → ℝ} (ht₀ : ofRealVec t₀ ∈ U₀)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    (hP_symm : ∀ ζ ∈ U₀, (P ζ).IsSymm)
    (hP_sum : ∀ ζ ∈ U₀, ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b = 1)
    (hP_t₀_real : ∀ a b, (P (ofRealVec t₀) a b).im = 0)
    (hspec : LocalSpectrumCond d
      (fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re)
      (Matrix.of fun a b ↦ (P (ofRealVec t₀) a b).re)) :
    let π₀ : Fin (k + 1) → ℝ := fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re
    ∃ (B₀ : Set (Fin (k + 1) → ℝ)) (U_R : Set (Fin k_par → ℝ)) (c : ℝ),
      IsOpen B₀ ∧ π₀ ∈ B₀ ∧ IsOpen U_R ∧ t₀ ∈ U_R ∧ 0 < c ∧
      ∀ t ∈ U_R, ofRealVec t ∈ U₀ ∧
        ((∀ a b, (P (ofRealVec t) a b).im = 0) →
          (∀ a b, 0 ≤ (P (ofRealVec t) a b).re) →
          ∀ ρ ∈ B₀, ∀ Q : Fin (k + 1) → Fin (k + 1) → ℝ,
            IsEdgeMarginal ρ Q →
            (∀ a b, (P (ofRealVec t) a b).re = 0 → Q a b = 0) →
            profileBetheRate d
              (fun a ↦ (vertexMarginal (P (ofRealVec t)) a).re)
              (fun a b ↦ (P (ofRealVec t) a b).re) ρ Q ≤
              -c * ((∑ a : Fin (k + 1),
                  (ρ a - (vertexMarginal (P (ofRealVec t)) a).re) ^ 2) +
                ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
                  (Q a b - (P (ofRealVec t) a b).re) ^ 2)) := by
  intro π₀
  let x₀ : Fin k → ℝ := headCoords π₀
  let p : (Fin k_par → ℂ) → Fin k → ℂ := fun ζ ↦ headCoords (vertexMarginal (P ζ))
  obtain ⟨D, U, s', hD_open, hx₀D, hU_open, ht₀U, hU_sub, _, _, hs'_an, hf_an, hstat,
    hpos, hreal, _, _, hposDef⟩ :=
    lem_gradient hd hU₀ ht₀ hP_an hP_symm hP_sum hP_t₀_real hspec
  let f := saddleRateFn d P s'
  let A₀ : Matrix (Fin k) (Fin k) ℝ :=
    (-complexHessian (fun u ↦ f u (ofRealVec t₀)) (ofRealVec x₀)).map Complex.re
  obtain ⟨c₀, hc₀, hA₀_lb⟩ := posDef_quadForm_lower_bound hposDef
  obtain ⟨rQ₁, rQ₂, C_Q, hrQ₁, hrQ₂, hCQ_nn, hcbD, hcbU, hQ_lip⟩ :=
    saddleQ_lipschitz_on_ball hD_open hU_open hU_sub hP_an hs'_an
      (fun x hx ζ hζ h0 ↦ by have hlt := (hpos x hx ζ hζ).1; simp [h0] at hlt) hx₀D ht₀U
  let ε : ℝ := c₀ / (2 * ((k : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hH_nhds : ∀ᶠ q : (Fin k → ℂ) × (Fin k_par → ℂ) in 𝓝 (ofRealVec x₀, ofRealVec t₀),
      ∀ i j : Fin k, |(-complexHessian (fun u ↦ f u q.2) q.1 i j).re - A₀ i j| ≤ ε :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      have hcont := (continuousOn_complexHessian_entry hD_open hf_an i j).continuousAt
        ((hD_open.prod hU_open).mem_nhds (show (ofRealVec x₀, ofRealVec t₀) ∈ D ×ˢ U from
          ⟨hx₀D, ht₀U⟩))
      have hre_cont : ContinuousAt (fun q : (Fin k → ℂ) × (Fin k_par → ℂ) ↦
          (-complexHessian (fun u ↦ f u q.2) q.1 i j).re) (ofRealVec x₀, ofRealVec t₀) :=
        Complex.continuous_re.continuousAt.comp (continuous_neg.continuousAt.comp hcont)
      exact (hre_cont.eventually (Metric.ball_mem_nhds _ hε_pos)).mono fun _ hq ↦
        (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hq).le
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hH_nhds
  obtain ⟨D_H, hDH_nhds, U_H, hUH_nhds, hDU_H⟩ := hH_nhds
  obtain ⟨rH₁, hrH₁, hball_DH⟩ := Metric.mem_nhds_iff.mp hDH_nhds
  obtain ⟨rH₂, hrH₂, hball_UH⟩ := Metric.mem_nhds_iff.mp hUH_nhds
  let r₁ : ℝ := min rQ₁ rH₁
  have hr₁ : 0 < r₁ := lt_min hrQ₁ hrH₁
  have hofReal_cont : Continuous (ofRealVec : (Fin k_par → ℝ) → Fin k_par → ℂ) :=
    continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)
  have hπR_cont : ∀ a : Fin (k + 1),
      ContinuousAt (fun t : Fin k_par → ℝ ↦ (vertexMarginal (P (ofRealVec t)) a).re) t₀ :=
    fun a ↦ Complex.continuous_re.continuousAt.comp
      ((Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
        hP_an a b (ofRealVec t₀) ht₀).continuousAt.comp hofReal_cont.continuousAt)
  have hU_good_nhds : ∀ᶠ t : Fin k_par → ℝ in 𝓝 t₀,
      ofRealVec t ∈ Metric.ball (ofRealVec t₀) (min rQ₂ rH₂) ∧
      headCoords (fun a ↦ (vertexMarginal (P (ofRealVec t)) a).re) ∈ Metric.ball x₀ r₁ ∧
      ∀ a : Fin (k + 1), 0 < (vertexMarginal (P (ofRealVec t)) a).re :=
    ((hofReal_cont.continuousAt (x := t₀)).eventually
      (Metric.ball_mem_nhds (ofRealVec t₀) (lt_min hrQ₂ hrH₂))).and
      (((continuousAt_pi.mpr fun i : Fin k ↦ hπR_cont i.castSucc).eventually
        (Metric.ball_mem_nhds x₀ hr₁)).and
        (Filter.eventually_all.mpr fun a ↦
          (hπR_cont a).eventually (isOpen_Ioi.mem_nhds (hspec.1 a))))
  obtain ⟨r₂, hr₂, hball_U⟩ := Metric.mem_nhds_iff.mp hU_good_nhds
  let c₁ : ℝ := c₀ / (4 * ((k : ℝ) + 1))
  have hc₁ : 0 < c₁ := by positivity
  let c : ℝ := min (c₁ / (1 + 2 * C_Q)) ((d : ℝ) / 8)
  have hc_pos : 0 < c := lt_min (div_pos hc₁ (by linarith)) (by positivity)
  refine ⟨{ρ | headCoords ρ ∈ Metric.ball x₀ r₁}, Metric.ball t₀ r₂, c,
    Metric.isOpen_ball.preimage (continuous_pi fun i ↦ continuous_apply _),
    Metric.mem_ball_self hr₁, Metric.isOpen_ball, Metric.mem_ball_self hr₂, hc_pos, fun t ht ↦ ?_⟩
  obtain ⟨ht_ball, hxt_ball, hπR_pos⟩ := hball_U ht
  have ht_cbQ : ofRealVec t ∈ Metric.closedBall (ofRealVec t₀) rQ₂ :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) ht_ball)
  have ht_UH : ofRealVec t ∈ U_H := hball_UH (Metric.ball_subset_ball (min_le_right _ _) ht_ball)
  have ht_U : ofRealVec t ∈ U := hcbU ht_cbQ
  refine ⟨hU_sub ht_U, fun hP_im hP_nn ρ hρ Q hQ_marg hsupp ↦ ?_⟩
  let π_R : Fin (k + 1) → ℝ := fun a ↦ (vertexMarginal (P (ofRealVec t)) a).re
  let P_R : Fin (k + 1) → Fin (k + 1) → ℝ := fun a b ↦ (P (ofRealVec t) a b).re
  let x : Fin k → ℝ := headCoords ρ; let x_t : Fin k → ℝ := headCoords π_R; let h := x - x_t
  have hπ_eq : vertexMarginal (P (ofRealVec t)) = ofRealVec π_R := funext fun a ↦
    Complex.ext rfl (by simp [vertexMarginal, hP_im, ofRealVec])
  have hxt_eq : p (ofRealVec t) = ofRealVec x_t := funext fun i ↦ congrFun hπ_eq i.castSucc
  have hcb_of : ∀ {u : Fin k → ℝ}, u ∈ Metric.ball x₀ r₁ →
      ofRealVec u ∈ Metric.closedBall (ofRealVec x₀) rQ₁ := fun hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_ofRealVec_sub, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hu).le.trans (min_le_left _ _)
  have hx_cbQ := hcb_of hρ; have hxt_cbQ := hcb_of hxt_ball
  have hseg_ball : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ofRealVec (x_t + τ • h) ∈ Metric.ball (ofRealVec x₀) r₁ := fun τ hτ ↦ by
    have hmem : x_t + τ • h ∈ Metric.ball x₀ r₁ := by
      have hconv : (1 - τ) • x_t + τ • x ∈ Metric.ball x₀ r₁ :=
        (convex_ball x₀ r₁) hxt_ball hρ (by linarith [hτ.2]) hτ.1 (by ring)
      convert hconv using 1; ext i; simp [h]; ring
    rw [Metric.mem_ball, dist_eq_norm, norm_ofRealVec_sub, ← dist_eq_norm]; exact hmem
  have hseg_D : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ofRealVec (x_t + τ • h) ∈ D := fun τ hτ ↦
    hcbD (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _)
      (hseg_ball τ hτ)))
  obtain ⟨hd1, hd2⟩ := re_line_second_deriv
    (fun u hu ↦ analyticAt_slice (hf_an (u, ofRealVec t) ⟨hu, ht_U⟩)) hseg_D
  have hf_le : (f (ofRealVec x) (ofRealVec t)).re ≤ -(c₀ / 4) * ∑ i : Fin k, h i ^ 2 := by
    have h1 := real_quad_upper_of_second_deriv_le (M := (c₀ / 4) * ∑ i : Fin k, h i ^ 2)
      (by rw [zero_smul, add_zero, ← hxt_eq, (hstat (ofRealVec t) ht_U).2.1, Complex.zero_re])
      (by rw [zero_smul, add_zero, ← hxt_eq, (hstat (ofRealVec t) ht_U).2.2, zero_apply,
        Complex.zero_re]) hd1 hd2 fun τ hτ ↦ ?_
    · simpa [h] using h1
    · have hH_close := hDU_H (Set.mk_mem_prod
        (hball_DH (Metric.ball_subset_ball (min_le_right _ _) (hseg_ball τ hτ))) ht_UH)
      have hdiff_le : |∑ i : Fin k, ∑ j : Fin k, h i * h j *
          ((-complexHessian (fun u ↦ f u (ofRealVec t)) (ofRealVec (x_t + τ • h)) i j).re -
            A₀ i j)| ≤ (c₀ / 2) * ∑ i : Fin k, h i ^ 2 := by
        calc |∑ i, ∑ j, h i * h j *
              ((-complexHessian (fun u ↦ f u (ofRealVec t)) (ofRealVec (x_t + τ • h)) i j).re -
                A₀ i j)|
            ≤ ∑ i, ∑ j, |h i * h j *
                ((-complexHessian (fun u ↦ f u (ofRealVec t)) (ofRealVec (x_t + τ • h)) i j).re -
                  A₀ i j)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i, ∑ j, |h i| * |h j| * ε := Finset.sum_le_sum fun i _ ↦
                Finset.sum_le_sum fun j _ ↦ by
                  rw [abs_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_left (hH_close i j) (by positivity)
          _ = ε * (∑ i : Fin k, |h i|) ^ 2 := by
                simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ε * ((k : ℝ) * ∑ i : Fin k, h i ^ 2) := mul_le_mul_of_nonneg_left
                (by simpa [sq_abs] using
                  sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin k ↦ |h i|))
                hε_pos.le
          _ ≤ (c₀ / 2) * ∑ i : Fin k, h i ^ 2 := by
                have hk_le : ε * (k : ℝ) ≤ c₀ / 2 := by
                  simp only [ε]
                  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hk_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hrew : ∑ i : Fin k, ∑ j : Fin k, h i * h j *
          (complexHessian (fun u ↦ f u (ofRealVec t)) (ofRealVec (x_t + τ • h)) i j).re =
          -dotProduct h (A₀.mulVec h) - ∑ i : Fin k, ∑ j : Fin k, h i * h j *
            ((-complexHessian (fun u ↦ f u (ofRealVec t)) (ofRealVec (x_t + τ • h)) i j).re -
              A₀ i j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_sub_distrib, Complex.neg_re]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew]; linarith [hA₀_lb h, (abs_le.mp hdiff_le).1]
  have hρ_lift : simplexLift x = ρ := simplexLift_headCoords hQ_marg.2.1
  have hπ_lift : simplexLift x_t = π_R := simplexLift_headCoords (by
    simpa [π_R, vertexMarginal, Complex.re_sum] using
      congrArg Complex.re (hP_sum (ofRealVec t) (hU_sub ht_U)))
  have hnorm_ρ : ∑ a : Fin (k + 1), (ρ a - π_R a) ^ 2 ≤ ((k : ℝ) + 1) * ∑ i : Fin k, h i ^ 2 := by
    rw [Fin.sum_univ_castSucc, show ρ (Fin.last k) - π_R (Fin.last k) = -∑ i : Fin k, h i by
      rw [← hρ_lift, ← hπ_lift]; simp [simplexLift, h, Finset.sum_sub_distrib], neg_sq]
    change (∑ i : Fin k, h i ^ 2) + (∑ i : Fin k, h i) ^ 2 ≤ ((k : ℝ) + 1) * ∑ i : Fin k, h i ^ 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := h)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs; linarith
  have hf_le_ρ : (f (ofRealVec x) (ofRealVec t)).re ≤
      -c₁ * ∑ a : Fin (k + 1), (ρ a - π_R a) ^ 2 := by
    have hdiv : c₁ * ((k : ℝ) + 1) = c₀ / 4 := by
      simp only [c₁]; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
    linarith [(mul_le_mul_of_nonneg_left hnorm_ρ hc₁.le).trans_eq (by rw [← mul_assoc, hdiv])]
  have hs_im := (hreal x t (hcbD hx_cbQ) ht_U hP_im).1
  let s_R : Fin (k + 1) → ℝ := fun a ↦ (zeroExtend (s' (ofRealVec x) (ofRealVec t)) a).re
  let L_R : ℝ := ∑ a, ∑ b, P_R a b * Real.exp (s_R a + s_R b)
  let Qstar_R : Fin (k + 1) → Fin (k + 1) → ℝ := fun a b ↦ P_R a b * Real.exp (s_R a + s_R b) / L_R
  have hze_eq : ∀ a, zeroExtend (s' (ofRealVec x) (ofRealVec t)) a = (s_R a : ℂ) := fun a ↦
    Complex.ext rfl (Fin.lastCases (by simp [zeroExtend]) (fun i ↦ by simp [zeroExtend, hs_im i]) a)
  have hL_eq : saddleL (P (ofRealVec t)) (s' (ofRealVec x) (ofRealVec t)) = (L_R : ℂ) := by
    simp only [saddleL, L_R, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [show P (ofRealVec t) a b = (P_R a b : ℂ) from Complex.ext rfl (hP_im a b),
        hze_eq a, hze_eq b, ← Complex.ofReal_add, Complex.ofReal_exp]
  have hL_pos : 0 < L_R := by
    have h1 := (hpos (ofRealVec x) (hcbD hx_cbQ) (ofRealVec t) ht_U).1
    rwa [hL_eq, Complex.ofReal_re] at h1
  have hρ_lift_C : ∀ a, simplexLift (ofRealVec x) a = (ρ a : ℂ) := fun a ↦ by
    rw [← hρ_lift]
    exact Fin.lastCases (by simp [simplexLift, ofRealVec])
      (fun i ↦ by simp [simplexLift, ofRealVec]) a
  have hρ_pos : ∀ a, 0 < ρ a := fun a ↦ by
    have h1 := (hpos (ofRealVec x) (hcbD hx_cbQ) (ofRealVec t) ht_U).2.1 a
    rw [hρ_lift_C a, hπ_eq, ofRealVec, ← Complex.ofReal_div, Complex.ofReal_re] at h1
    exact (div_pos_iff_of_pos_right (hπR_pos a)).mp h1
  have hf_eq_re : ((d : ℝ) - 1) * finKLDivergence ρ π_R - (d : ℝ) * ∑ a, ρ a * s_R a +
      ((d : ℝ) / 2) * Real.log L_R = (f (ofRealVec x) (ofRealVec t)).re := by
    have h1 : (∑ a, simplexLift (ofRealVec x) a *
        Complex.log (simplexLift (ofRealVec x) a / vertexMarginal (P (ofRealVec t)) a)).re =
        finKLDivergence ρ π_R := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [hρ_lift_C a, hπ_eq, ofRealVec, ← Complex.ofReal_div,
          ← Complex.ofReal_log (div_pos (hρ_pos a) (hπR_pos a)).le, ← Complex.ofReal_mul,
          Complex.ofReal_re]
    have h2 : (∑ a, simplexLift (ofRealVec x) a *
        zeroExtend (s' (ofRealVec x) (ofRealVec t)) a).re = ∑ a, ρ a * s_R a := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [hρ_lift_C a, hze_eq a, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h3 : (Complex.log (saddleL (P (ofRealVec t)) (s' (ofRealVec x) (ofRealVec t)))).re =
        Real.log L_R := by rw [hL_eq, ← Complex.ofReal_log hL_pos.le, Complex.ofReal_re]
    change _ = (((d : ℂ) - 1) * _ - (d : ℂ) * _ + ((d : ℂ) / 2) * _).re
    rw [Complex.add_re, Complex.sub_re,
      show ((d : ℂ) - 1) = (((d : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (d : ℂ) = ((d : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1, h2, h3]
  have hdecomp := profileBetheRate_decomposition d (π := π_R) hP_nn hQ_marg hsupp hL_pos
  have hpinsker : (1 / 2 : ℝ) * ∑ a, ∑ b, (Q a b - Qstar_R a b) ^ 2 ≤
      finKLDivergence (Function.uncurry Q) (Function.uncurry Qstar_R) := by
    have h1 := finKLDivergence_sq_le (p := Function.uncurry Q) (q := Function.uncurry Qstar_R)
      (fun p' ↦ hQ_marg.2.2.1 p'.1 p'.2)
      (by rw [Fintype.sum_prod_type]; simp_rw [Function.uncurry, hQ_marg.2.2.2.2]
          exact hQ_marg.2.1)
      (fun p' ↦ div_nonneg (mul_nonneg (hP_nn p'.1 p'.2) (Real.exp_pos _).le) hL_pos.le)
      (by rw [Fintype.sum_prod_type]; simp only [Function.uncurry, Qstar_R, ← Finset.sum_div]
          exact div_self hL_pos.ne')
      (fun p' h0 ↦ hsupp p'.1 p'.2
        ((mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hL_pos.ne')).resolve_right
          (Real.exp_pos _).ne'))
    rwa [Fintype.sum_prod_type] at h1
  have hQstar_lip : ∑ a, ∑ b, (Qstar_R a b - P_R a b) ^ 2 ≤
      C_Q * ∑ a : Fin (k + 1), (ρ a - π_R a) ^ 2 := by
    have h1 := hQ_lip (ofRealVec x) hx_cbQ (ofRealVec x_t) hxt_cbQ (ofRealVec t) ht_cbQ
    have hlhs : ∑ a, ∑ b, ‖saddleQ (P (ofRealVec t)) (s' (ofRealVec x) (ofRealVec t)) a b -
        saddleQ (P (ofRealVec t)) (s' (ofRealVec x_t) (ofRealVec t)) a b‖ ^ 2 =
        ∑ a, ∑ b, (Qstar_R a b - P_R a b) ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        have hQx : saddleQ (P (ofRealVec t)) (s' (ofRealVec x) (ofRealVec t)) a b =
            (Qstar_R a b : ℂ) := by
          simp only [saddleQ, Matrix.of_apply, Qstar_R, hL_eq, hze_eq a, hze_eq b,
            show P (ofRealVec t) a b = (P_R a b : ℂ) from Complex.ext rfl (hP_im a b)]
          rw [← Complex.ofReal_add, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
            ← Complex.ofReal_div]
        have hQxt : saddleQ (P (ofRealVec t)) (s' (ofRealVec x_t) (ofRealVec t)) a b =
            (P_R a b : ℂ) := by
          rw [← hxt_eq, (hstat _ ht_U).1]
          simp only [saddleQ, Matrix.of_apply, zeroExtend_zero_apply, add_zero, Complex.exp_zero,
            mul_one, saddleL_zero_eq_one (hP_sum (ofRealVec t) (hU_sub ht_U)), div_one]
          exact Complex.ext rfl (hP_im a b)
        rw [hQx, hQxt, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hrhs : ∑ i : Fin k, ‖ofRealVec x i - ofRealVec x_t i‖ ^ 2 ≤
        ∑ a : Fin (k + 1), (ρ a - π_R a) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∑ i : Fin k, ‖ofRealVec x i - ofRealVec x_t i‖ ^ 2 =
          ∑ i : Fin k, (ρ i.castSucc - π_R i.castSucc) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        simp [ofRealVec, x, x_t, headCoords, ← Complex.ofReal_sub, Complex.norm_real, sq_abs]
      linarith [sq_nonneg (ρ (Fin.last k) - π_R (Fin.last k))]
    rw [hlhs] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hrhs hCQ_nn)
  have htri : ∑ a, ∑ b, (Q a b - P_R a b) ^ 2 ≤
      2 * (∑ a, ∑ b, (Q a b - Qstar_R a b) ^ 2) + 2 * (∑ a, ∑ b, (Qstar_R a b - P_R a b) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
      nlinarith [sq_nonneg ((Q a b - Qstar_R a b) - (Qstar_R a b - P_R a b))]
  have hc_le1 : c * (1 + 2 * C_Q) ≤ c₁ := (le_div_iff₀ (by linarith)).mp (min_le_left _ _)
  have hc_le2 : 2 * c ≤ (d : ℝ) / 4 := by linarith [min_le_right (c₁ / (1 + 2 * C_Q)) ((d : ℝ) / 8)]
  have hA_nn : 0 ≤ ∑ a : Fin (k + 1), (ρ a - π_R a) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∑ a, ∑ b, (Q a b - Qstar_R a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrate_le : profileBetheRate d π_R P_R ρ Q ≤
      -c₁ * (∑ a : Fin (k + 1), (ρ a - π_R a) ^ 2) -
        ((d : ℝ) / 4) * (∑ a, ∑ b, (Q a b - Qstar_R a b) ^ 2) := by
    rw [hdecomp, hf_eq_re]
    nlinarith [mul_le_mul_of_nonneg_left hpinsker (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)]
  change profileBetheRate d π_R P_R ρ Q ≤
    -c * ((∑ a : Fin (k + 1), (ρ a - π_R a) ^ 2) + ∑ a, ∑ b, (Q a b - P_R a b) ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left htri hc_pos.le,
    mul_le_mul_of_nonneg_left hQstar_lip (show 0 ≤ 2 * c by linarith),
    mul_le_mul_of_nonneg_right hc_le1 hA_nn, mul_le_mul_of_nonneg_right hc_le2 hB_nn]

/-- Unconditional `EReal` version of **Lemma D.2 (`lem:local-gap`)** using `profileBetheRateEReal`
(yielding `⊥ ≤ -c (...)` whenever `Q` assigns positive weight to a zero entry of `P(t)`). -/
theorem lem_local_gap_ereal {k k_par d : ℕ} (hd : 2 ≤ d)
    {U₀ : Set (Fin k_par → ℂ)} (hU₀ : IsOpen U₀)
    {t₀ : Fin k_par → ℝ} (ht₀ : ofRealVec t₀ ∈ U₀)
    {P : (Fin k_par → ℂ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hP_an : ∀ a b, AnalyticOnNhd ℂ (fun ζ ↦ P ζ a b) U₀)
    (hP_symm : ∀ ζ ∈ U₀, (P ζ).IsSymm)
    (hP_sum : ∀ ζ ∈ U₀, ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), P ζ a b = 1)
    (hP_t₀_real : ∀ a b, (P (ofRealVec t₀) a b).im = 0)
    (hspec : LocalSpectrumCond d
      (fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re)
      (Matrix.of fun a b ↦ (P (ofRealVec t₀) a b).re)) :
    let π₀ : Fin (k + 1) → ℝ := fun a ↦ (vertexMarginal (P (ofRealVec t₀)) a).re
    ∃ (B₀ : Set (Fin (k + 1) → ℝ)) (U_R : Set (Fin k_par → ℝ)) (c : ℝ),
      IsOpen B₀ ∧ π₀ ∈ B₀ ∧ IsOpen U_R ∧ t₀ ∈ U_R ∧ 0 < c ∧
      ∀ t ∈ U_R, ofRealVec t ∈ U₀ ∧
        ((∀ a b, (P (ofRealVec t) a b).im = 0) →
          (∀ a b, 0 ≤ (P (ofRealVec t) a b).re) →
          ∀ ρ ∈ B₀, ∀ Q : Fin (k + 1) → Fin (k + 1) → ℝ, IsEdgeMarginal ρ Q →
            profileBetheRateEReal d
              (fun a ↦ (vertexMarginal (P (ofRealVec t)) a).re)
              (fun a b ↦ (P (ofRealVec t) a b).re) ρ Q ≤
              ((-c * ((∑ a : Fin (k + 1),
                  (ρ a - (vertexMarginal (P (ofRealVec t)) a).re) ^ 2) +
                ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
                  (Q a b - (P (ofRealVec t) a b).re) ^ 2) : ℝ) : EReal)) := by
  obtain ⟨B₀, U_R, c, hB₀, hπ₀, hU_R, ht₀_U, hc, hgap⟩ :=
    lem_local_gap hd hU₀ ht₀ hP_an hP_symm hP_sum hP_t₀_real hspec
  refine ⟨B₀, U_R, c, hB₀, hπ₀, hU_R, ht₀_U, hc, fun t ht ↦ ⟨(hgap t ht).1,
    fun hP_im hP_nn ρ hρ Q hQ_marg ↦ ?_⟩⟩
  unfold profileBetheRateEReal
  split_ifs with hsupp
  · exact EReal.coe_le_coe_iff.mpr ((hgap t ht).2 hP_im hP_nn ρ hρ Q hQ_marg hsupp)
  · exact bot_le

end LocalQuadraticGap

end Papers.arxiv_2610_40510
