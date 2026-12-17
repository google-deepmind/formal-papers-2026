/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.EvolutionaryIdentities
public import Papers.arxiv_2604_00681.EvolutionaryRegularity
public import Papers.arxiv_2604_00681.StationaryComparison

/-!
# Evolutionary MFG Framework, Solution Notions, and Standing Assumptions (`Problem 2`)

This module formalizes Problem 2 (`\label{Tproblem}`, `\eqref{TMFG}`, `\eqref{TC}`),
evolutionary strong and weak solutions (`Definition 1.7` / `\label{def:strongsol-T}`,
`Definition 1.8` / `\label{Tweak}`, `\eqref{weaksol2}`), and evolutionary standing
assumptions (`2.2`, `2.4`, `2.10`, `2.12`, `2.13`) from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Problem 2 (`Tproblem`), Solution Notions, and Standing Assumptions -/

section EvolutionaryFramework

/-- Problem 2 (`\label{Tproblem}`) time-dependent second-order MFG data on `𝕋^d × (0, T)`. -/
structure EvolutionaryProblem (d : ℕ) where
  /-- Finite time horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Admissible density domain (`(0, ∞)` or `[0, ∞)`). -/
  E : DensityDomain
  /-- Periodic scalar diffusion coefficient `a : 𝕋^d → ℝ`. -/
  a : Euc d → ℝ
  /-- Spatially periodic Hamiltonian `H(x, p, m)`. -/
  H : Euc d → Euc d → ℝ → ℝ
  ha : IsPeriodicContDiff 2 a
  ha_pos : ∀ x : Euc d, 0 < a x
  hH_cd : ContDiffOn ℝ 2 (fun z : Euc d × Euc d × ℝ ↦ H z.1 z.2.1 z.2.2)
    (Set.univ ×ˢ Set.univ ×ˢ E.set)
  hH_per : ∀ (x p : Euc d) (m : ℝ) (k : Fin d → ℤ), H (x + intVec k) p m = H x p m
  /-- Initial density `m₀ ∈ C^∞_per(𝕋^d)` with `m₀ > 0` and unit mass. -/
  m₀ : Euc d → ℝ
  hm₀ : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) m₀
  hm₀_pos : ∀ x : Euc d, 0 < m₀ x
  hm₀_int : ∫ x in unitCube d, m₀ x = 1
  /-- Terminal value function `u_T ∈ C^∞_per(𝕋^d)`. -/
  uT : Euc d → ℝ
  huT : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) uT

/-- Underlying stationary operator data `(E, a, H)` associated with `P : EvolutionaryProblem d`. -/
@[expose] def EvolutionaryProblem.toStationary {d : ℕ} (P : EvolutionaryProblem d) :
    StationaryProblem d :=
  ⟨P.E, P.a, P.H, P.ha, P.ha_pos, P.hH_cd, P.hH_per⟩

/-- **Definition 1.7 (`\label{def:strongsol-T}`)**: strong solution
`(m, u) ∈ W^{1,r₁}(𝕋^d × (0, T)) × W^{1,γ₁}(𝕋^d × (0, T))` to Problem 2 (`\eqref{TMFG}`,
`\eqref{TC}` in `𝒟'(𝕋^d × (0, T))` and in the sense of weak temporal traces). -/
@[expose] def IsEvolutionaryStrongSol {d : ℕ} (P : EvolutionaryProblem d) (r₁ γ₁ : ℝ)
    (m u : Euc d × ℝ → ℝ) : Prop :=
  MemCylinderW1p P.T (ENNReal.ofReal r₁) m ∧
  MemCylinderW1p P.T (ENNReal.ofReal γ₁) u ∧
  (∀ᵐ q ∂cylinderMeasure d P.T, m q ∈ P.E.set) ∧
  Integrable (fun q ↦ P.H q.1 (cylWeakGrad P.T u q) (m q)) (cylinderMeasure d P.T) ∧
  Integrable (fun q ↦ m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
    (cylinderMeasure d P.T) ∧
  HasInitialTrace P.T m P.m₀ ∧
  HasTerminalTrace P.T u P.uT ∧
  (∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest P.T φ →
    ∫ q in cylinderSet d P.T, (-u q * cylTimeDeriv φ q +
      u q * cylLaplacian (fun p ↦ P.a p.1 * φ p) q -
      P.H q.1 (cylWeakGrad P.T u q) (m q) * φ q) = 0) ∧
  (∀ ψ : Euc d × ℝ → ℝ, IsCylinderCompactTest P.T ψ →
    ∫ q in cylinderSet d P.T, (-m q * cylTimeDeriv ψ q -
      (P.a q.1 * m q) * cylLaplacian ψ q +
      ⟪m q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad ψ q⟫_ℝ) = 0)

/-- **Definition 1.8 (`\label{Tweak}`)**: weak solution
`(m_t, u_t) ∈ L^r(𝕋^d × (0, T)) × L^γ(0, T; W^{1,γ}(𝕋^d))` to Problem 2 (`\eqref{weaksol2}`,
`\eqref{TestB.C.}`). -/
@[expose] def IsEvolutionaryWeakSol {d : ℕ} (P : EvolutionaryProblem d) (r γ : ℝ)
    (m_t u_t : Euc d × ℝ → ℝ) : Prop :=
  MemLp m_t (ENNReal.ofReal r) (cylinderMeasure d P.T) ∧
  MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) u_t ∧
  (∀ᵐ q ∂cylinderMeasure d P.T, 0 ≤ m_t q) ∧
  ∀ (η v : Euc d × ℝ → ℝ),
    IsCylinderContDiff P.T ((⊤ : ℕ∞) : WithTop ℕ∞) η →
    (∀ q : Euc d × ℝ, q.2 ∈ Set.Icc 0 P.T → η q ∈ P.E.set) →
    (∀ x : Euc d, η (x, 0) = P.m₀ x) →
    IsCylinderContDiff P.T ((⊤ : ℕ∞) : WithTop ℕ∞) v →
    (∀ x : Euc d, v (x, P.T) = P.uT x) →
    0 ≤ ∫ q in cylinderSet d P.T,
      ((η q - m_t q) * (cylTimeDeriv v q + P.a q.1 * cylLaplacian v q -
          P.H q.1 (cylGrad v q) (η q)) +
        (v q - u_t q) * (cylTimeDeriv η q - cylLaplacian (fun p ↦ P.a p.1 * η p) q -
          cylSpatialDiv (fun p ↦ η p • P.toStationary.gradP p.1 (cylGrad v p) (η p)) q))

/-- **Assumption 2.2 (`\label{2.2}`, evolutionary case)**: `essinf m ≥ c₀ > 0` on
`𝕋^d × (0, T)`. -/
@[expose] def EvolAssump2_2 {d : ℕ} (P : EvolutionaryProblem d) (m : Euc d × ℝ → ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᵐ q ∂cylinderMeasure d P.T, c₀ ≤ m q

/-- Exposed `L^p(0, T; W^{1,p}(𝕋^d))` spatial seminorm sum on `cylinderMeasure d T`. -/
@[expose] def evolSpaceW1pNorm (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : ℝ :=
  (eLpNorm f p (cylinderMeasure d T)).toReal +
    (eLpNorm (cylWeakGrad T f) p (cylinderMeasure d T)).toReal

lemma evolSpaceW1pNorm_nonneg (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) :
    0 ≤ evolSpaceW1pNorm d T p f :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Exposed `W^{1,p}(𝕋^d × (0, T))` space-time norm sum on `cylinderMeasure d T`. -/
@[expose] def evolW1pNorm (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : ℝ :=
  evolSpaceW1pNorm d T p f +
    (eLpNorm (cylWeakTimeDeriv T f) p (cylinderMeasure d T)).toReal

lemma evolW1pNorm_nonneg (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) :
    0 ≤ evolW1pNorm d T p f :=
  add_nonneg (evolSpaceW1pNorm_nonneg d T p f) ENNReal.toReal_nonneg

/-- Exposed parabolic `W^{2,1}_p(𝕋^d × (0, T))` norm sum on `cylinderMeasure d T`. -/
@[expose] def evolParabolicW21pNorm (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : ℝ :=
  evolW1pNorm d T p f +
    (eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T)).toReal

lemma evolParabolicW21pNorm_nonneg (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) :
    0 ≤ evolParabolicW21pNorm d T p f :=
  add_nonneg (evolW1pNorm_nonneg d T p f) ENNReal.toReal_nonneg

/-- **Assumption 2.4 (`\label{2.4}`, evolutionary case)**: `L^{r'}`/`L^{γ'}` boundedness and
smooth positive boundary-preserving `C^∞` approximation on a `W^{1,r₁} × W^{1,γ₁}` neighborhood of
`(m, u)`, including parabolic `E_{r'}` convergence when `v ∈ W^{1,r'}(0, T; L^{r'}) ∩ L^{r'}(0, T;
W^{2,r'})`. -/
@[expose] def EvolAssump24 {d : ℕ} (P : EvolutionaryProblem d) (r γ r₁ γ₁ : ℝ)
    (m u : Euc d × ℝ → ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ (η v : Euc d × ℝ → ℝ),
    MemCylinderW1p P.T (ENNReal.ofReal r₁) η →
    MemCylinderW1p P.T (ENNReal.ofReal γ₁) v →
    evolW1pNorm d P.T (ENNReal.ofReal r₁) (fun q ↦ m q - η q) +
        evolW1pNorm d P.T (ENNReal.ofReal γ₁) (fun q ↦ u q - v q) ≤ ε₀ →
    (∃ cη > 0, ∀ᵐ q ∂cylinderMeasure d P.T, cη ≤ η q) →
    HasInitialTrace P.T η P.m₀ →
    HasTerminalTrace P.T v P.uT →
    MemLp (fun q ↦ P.H q.1 (cylWeakGrad P.T v q) (η q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) ∧
    MemLp (fun q ↦ η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) ∧
    ∃ (ηk vk : ℕ → Euc d × ℝ → ℝ),
      (∀ k, IsCylinderContDiff P.T ((⊤ : ℕ∞) : WithTop ℕ∞) (ηk k) ∧ (∀ q, 0 < ηk k q) ∧
        IsCylinderContDiff P.T ((⊤ : ℕ∞) : WithTop ℕ∞) (vk k) ∧
        (∀ x, ηk k (x, 0) = P.m₀ x) ∧ (∀ x, vk k (x, P.T) = P.uT x)) ∧
      Tendsto (fun k ↦ evolW1pNorm d P.T (ENNReal.ofReal r₁) (fun q ↦ ηk k q - η q))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ evolW1pNorm d P.T (ENNReal.ofReal γ₁) (fun q ↦ vk k q - v q))
        atTop (𝓝 0) ∧
      (MemCylinderParabolicW21p P.T (ENNReal.ofReal (Real.conjExponent r)) v →
        Tendsto (fun k ↦ evolParabolicW21pNorm d P.T (ENNReal.ofReal (Real.conjExponent r))
          (fun q ↦ vk k q - v q)) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ eLpNorm
        (fun q ↦ P.H q.1 (cylGrad (vk k) q) (ηk k q) - P.H q.1 (cylWeakGrad P.T v q) (η q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm
        (fun q ↦ ηk k q • P.toStationary.gradP q.1 (cylGrad (vk k) q) (ηk k q) -
          η q • P.toStationary.gradP q.1 (cylWeakGrad P.T v q) (η q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)) atTop (𝓝 0)

/-- **Assumption 2.10 (`\label{2.10}`, evolutionary case)**: `L^{r'}`/`L^{γ'}` convergence of first
and second derivatives of `H` along `C^2` perturbations `(m + ε η̄, u + ε v̄)` satisfying
`η̄(·, 0) = 0` and `v̄(·, T) = 0`. -/
@[expose] def EvolAssump210 {d : ℕ} (P : EvolutionaryProblem d) (r γ : ℝ)
    (m u : Euc d × ℝ → ℝ) : Prop :=
  ∀ (ηbar vbar : Euc d × ℝ → ℝ),
    IsCylinderContDiff P.T 2 ηbar → (∀ x, ηbar (x, 0) = 0) →
    IsCylinderContDiff P.T 2 vbar → (∀ x, vbar (x, P.T) = 0) →
    ∃ epsBar > 0,
      let mEps : ℝ → Euc d × ℝ → ℝ := fun ε q ↦ m q + ε * ηbar q
      let DuEps : ℝ → Euc d × ℝ → Euc d := fun ε q ↦ cylWeakGrad P.T u q + ε • cylGrad vbar q
      (∀ ε : ℝ, |ε| ≤ epsBar → ∀ᵐ q ∂cylinderMeasure d P.T, 0 < mEps ε q) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ P.toStationary.gradP q.1 (DuEps ε q) (mEps ε q) -
          P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ P.toStationary.gradP q.1 (DuEps ε q) (mEps ε q) -
          P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ P.toStationary.derivM q.1 (DuEps ε q) (mEps ε q) -
          P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ mEps ε q • P.toStationary.hessPP q.1 (DuEps ε q) (mEps ε q) -
          m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ mEps ε q • P.toStationary.derivPM q.1 (DuEps ε q) (mEps ε q) -
          m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0)

/-- **Assumption 4 (`\label{2.10}`, `arXiv:2604.00681v2` evolutionary case)**:
for all `C^2` spatially periodic `(η̄, v̄)` with `η̄(·, 0) = 0` and `v̄(·, T) = 0`, there exists
`0 < ε̄ ≤ ε₀` such that `m + ε η̄ ≥ c₀ / 2` a.e. for `|ε| ≤ ε̄` and the first/second
derivatives of `H` converge in `L^{r'}` and `L^{γ'}` as `ε → 0`. -/
@[expose] def EvolAssump210V2 {d : ℕ} (P : EvolutionaryProblem d) (r γ c₀ ε₀ : ℝ)
    (m u : Euc d × ℝ → ℝ) : Prop :=
  ∀ (ηbar vbar : Euc d × ℝ → ℝ),
    IsCylinderContDiff P.T 2 ηbar → (∀ x, ηbar (x, 0) = 0) →
    IsCylinderContDiff P.T 2 vbar → (∀ x, vbar (x, P.T) = 0) →
    ∃ epsBar, 0 < epsBar ∧ epsBar ≤ ε₀ ∧
      let mEps : ℝ → Euc d × ℝ → ℝ := fun ε q ↦ m q + ε * ηbar q
      let DuEps : ℝ → Euc d × ℝ → Euc d := fun ε q ↦ cylWeakGrad P.T u q + ε • cylGrad vbar q
      (∀ ε : ℝ, |ε| ≤ epsBar → ∀ᵐ q ∂cylinderMeasure d P.T, c₀ / 2 ≤ mEps ε q) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ P.toStationary.gradP q.1 (DuEps ε q) (mEps ε q) -
          P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ P.toStationary.gradP q.1 (DuEps ε q) (mEps ε q) -
          P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ P.toStationary.derivM q.1 (DuEps ε q) (mEps ε q) -
          P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ mEps ε q • P.toStationary.hessPP q.1 (DuEps ε q) (mEps ε q) -
          m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun q ↦ mEps ε q • P.toStationary.derivPM q.1 (DuEps ε q) (mEps ε q) -
          m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T)) (𝓝 0) (𝓝 0)

/-- Equivalence between `EvolAssump210` and the `arXiv:2604.00681v2` statement `EvolAssump210V2`
under `c₀ > 0`, `m ≥ c₀` a.e., and `ε₀ > 0`. -/
theorem evolAssump210_iff_v2 {d : ℕ} {P : EvolutionaryProblem d} {r γ c₀ ε₀ : ℝ}
    {m u : Euc d × ℝ → ℝ} (hc₀ : 0 < c₀)
    (hm_lb : ∀ᵐ q ∂cylinderMeasure d P.T, c₀ ≤ m q) (hε₀ : 0 < ε₀) :
    EvolAssump210 P r γ m u ↔ EvolAssump210V2 P r γ c₀ ε₀ m u := by
  constructor
  · intro h10 ηbar vbar hη hη0 hv hvT
    obtain ⟨epsBar, heps_pos, _, h1, h2, h3, h4, h5⟩ := h10 ηbar vbar hη hη0 hv hvT
    obtain ⟨M, hM0, hM⟩ := (hη.of_le bot_le).bounded_on_Icc
    let δ : ℝ := min epsBar (min ε₀ (c₀ / (2 * (M + 1))))
    have hδ_pos : 0 < δ := lt_min heps_pos (lt_min hε₀ (div_pos hc₀ (by positivity)))
    refine ⟨δ, hδ_pos, (min_le_right _ _).trans (min_le_left _ _), fun ε hε ↦ ?_,
      h1, h2, h3, h4, h5⟩
    have hε_bd : |ε| ≤ c₀ / (2 * (M + 1)) :=
      hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hIoo : ∀ᵐ q : Euc d × ℝ ∂cylinderMeasure d P.T, q.2 ∈ Set.Ioo 0 P.T :=
      ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hm_lb, hIoo] with q hmq hqt
    have hηq : |ηbar q| ≤ M := by
      simpa [Real.norm_eq_abs] using hM q.1 q.2 (Set.Ioo_subset_Icc_self hqt)
    have hprod : |ε * ηbar q| ≤ c₀ / 2 := by
      calc |ε * ηbar q| = |ε| * |ηbar q| := abs_mul ε (ηbar q)
        _ ≤ (c₀ / (2 * (M + 1))) * M :=
          mul_le_mul hε_bd hηq (abs_nonneg _) (div_nonneg hc₀.le (by positivity))
        _ ≤ (c₀ / (2 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc₀.le (by positivity))
        _ = c₀ / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    linarith [neg_abs_le (ε * ηbar q)]
  · intro h10v2 ηbar vbar hη hη0 hv hvT
    obtain ⟨epsBar, heps_pos, _, hlb, h1, h2, h3, h4, h5⟩ := h10v2 ηbar vbar hη hη0 hv hvT
    refine ⟨epsBar, heps_pos, fun ε hε ↦ ?_, h1, h2, h3, h4, h5⟩
    filter_upwards [hlb ε hε] with q hq
    linarith

/-- **Assumption 2.12 (`\label{2.12}`, evolutionary case)**: superquadratic exponent condition
`\eqref{superQ}` and `L^{q_i}` integrability of derivatives of `H` at `(·, Du, m)` over
`𝕋^d × (0, T)`. -/
@[expose] def EvolAssump212 {d : ℕ} (P : EvolutionaryProblem d) (r γ : ℝ)
    (m u : Euc d × ℝ → ℝ) : Prop :=
  (2 / r + 1 / γ < 1 ∧ 1 / r + 2 / γ < 1) ∧
  MemLp (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
    (ENNReal.ofReal (statQ1 r γ)) (cylinderMeasure d P.T) ∧
  MemLp (fun q ↦ P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
    (ENNReal.ofReal (statQ2 r)) (cylinderMeasure d P.T) ∧
  MemLp (fun q ↦ P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
    (ENNReal.ofReal (statQ4 r γ)) (cylinderMeasure d P.T) ∧
  MemLp (fun q ↦ P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
    (ENNReal.ofReal (statQ3 r γ)) (cylinderMeasure d P.T)

/-- **Assumption 2.13 (`\label{2.13}`, evolutionary case)**: strict differential monotonicity
quadratic form along `(m, u)` with a.e. positive weight `ω : 𝕋^d × (0, T) → (0, ∞)`. -/
@[expose] def EvolAssump213 {d : ℕ} (P : EvolutionaryProblem d) (m u : Euc d × ℝ → ℝ) : Prop :=
  ∃ wt : Euc d × ℝ → ℝ, Measurable wt ∧ (∀ᵐ q ∂cylinderMeasure d P.T, 0 < wt q) ∧
    ∀ᵐ q ∂cylinderMeasure d P.T, ∀ (p : Euc d) (s : ℝ),
      wt q * (‖p‖ ^ 2 + s ^ 2) ≤
        m q * ⟪P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q) p, p⟫_ℝ +
          m q * ⟪P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q), p⟫_ℝ * s -
          P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q) * s ^ 2

end EvolutionaryFramework

end Papers.arxiv_2604_00681
