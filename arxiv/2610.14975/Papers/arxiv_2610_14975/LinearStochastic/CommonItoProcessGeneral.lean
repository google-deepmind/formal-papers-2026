module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/- This submission modified the file for the Formal Papers namespace and module system. -/


/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

Common-filtration adaptation of MathFin/Foundations/ItoIntegralProcessGeneral.lean at
99b836298731c432a6242fdb6cb51c1c97f37902. The genuine truncated SimpleProcess
integrals and their probability proofs are retained; all filtration-dependent
objects refer to the specified common filtration, not scalar natural history.
-/
public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoProcessMartingale
public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoCLM
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic
namespace CommonItoProcessGeneral

open MeasureTheory ProbabilityTheory
open CommonItoL2 CommonItoCLM CommonItoProcess
open scoped _root_.NNReal _root_.ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  [hFwd : CommonItoIsometry.ForwardIndependent B 𝓕 μ] (hB : IsPreBrownianReal B μ)

include hB

/-- **The contraction bound** — the one new analytic input. For a `T`-bounded
simple process, the L² norm of the t-process `(V●B)_t` is at most that of its
embedding `simpleProcessL2T (𝓕 := 𝓕) V`: indeed `(V●B)_t = μ[(V●B)_T | 𝓕_t]` (B1a's
martingale at `t ≤ T`, with `(V●B)_T = itoSimple V` since `T` is past every right
endpoint), and conditional expectation is an L² contraction. This is the bound
`LinearMap.extendOfNorm` consumes to produce the general Itô integral CLM. -/
theorem itoSimpleProcessLp_norm_le (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (V : SimpleProcess ℝ (𝓕)) (hVT : ∀ p ∈ V.value.support, p.2 ≤ T) :
    ‖itoSimpleProcessLp hB hBmeas V t‖ ≤ ‖simpleProcessL2T (𝓕 := 𝓕) (μ := μ) T hBmeas V‖ := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  -- `‖simpleProcessL2T (𝓕 := 𝓕) T V‖ = ‖itoSimpleLp V‖`: the T-Itô isometry on simple processes.
  have hnorm_eq : ‖simpleProcessL2T (𝓕 := 𝓕) (μ := μ) T hBmeas V‖ = ‖itoSimpleLp hB hBmeas V‖ :=
    (assembly_isometry_T (𝓕 := 𝓕) hB T hBmeas ⟨V, hVT⟩).symm
  rw [hnorm_eq]
  -- `(V●B)_t = μ[itoSimple V | 𝓕_t]`: B1a's martingale at `t ≤ T' = t ⊔ T`, with
  -- `(V●B)_{T'} = itoSimple V` since `T'` is past every right endpoint.
  have hT'eq : itoSimpleProcess hBmeas V (max t T) = itoSimple hBmeas V :=
    itoSimpleProcess_eq_itoSimple hBmeas V fun p hp ↦ (hVT p hp).trans (le_max_right t T)
  have hcond : (μ[fun ω ↦ itoSimpleProcess hBmeas V (max t T) ω | 𝓕 t])
      =ᵐ[μ] fun ω ↦ itoSimpleProcess hBmeas V t ω :=
    (itoSimpleProcess_isMartingale hB hBmeas V).2 t (max t T) (le_max_left t T)
  simp only [hT'eq] at hcond
  -- conditional expectation is an L² contraction.
  simp only [itoSimpleProcessLp, itoSimpleLp, Lp.norm_toLp]
  refine ENNReal.toReal_mono (memLp_itoSimple hB hBmeas V).eLpNorm_lt_top.ne ?_
  calc eLpNorm (itoSimpleProcess hBmeas V t) 2 μ
      = eLpNorm (μ[itoSimple hBmeas V | 𝓕 t]) 2 μ :=
        (eLpNorm_congr_ae hcond).symm
    _ ≤ eLpNorm (itoSimple hBmeas V) 2 μ := eLpNorm_condExp_le_eLpNorm _ (by simp)

/-- **B1a's t-process as a linear map** on the `T`-bounded simple processes,
`V ↦ (V●B)_t`. The target of the `extendOfNorm` extension. -/
@[expose]
noncomputable def itoProcessLM (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u)) :
    TBoundedSP (𝓕 := 𝓕) T hBmeas →ₗ[ℝ] Lp ℝ 2 μ where
  toFun V := itoSimpleProcessLp hB hBmeas V.val t
  map_add' V W := by
    change itoSimpleProcessLp hB hBmeas ((V + W).val) t = _
    rw [Submodule.coe_add, itoSimpleProcessLp, itoSimpleProcessLp, itoSimpleProcessLp,
        ← MemLp.toLp_add (memLp_itoSimpleProcess hB hBmeas V.val t)
          (memLp_itoSimpleProcess hB hBmeas W.val t)]
    congr 1
    exact itoSimpleProcess_add hBmeas V.val W.val t
  map_smul' c V := by
    change itoSimpleProcessLp hB hBmeas ((c • V).val) t = _
    rw [Submodule.coe_smul, itoSimpleProcessLp, itoSimpleProcessLp, RingHom.id_apply,
        ← MemLp.toLp_const_smul c (memLp_itoSimpleProcess hB hBmeas V.val t)]
    congr 1
    exact itoSimpleProcess_smul hBmeas c V.val t

/-- **The general Itô integral as a CLM on `[0,T]`.** Extends B1a's t-process
`itoProcessLM` along the dense embedding `simpleAssemblyT (𝓕 := 𝓕)` (the same one that
builds `itoIntegralCLMT (𝓕 := 𝓕)`), via `LinearMap.extendOfNorm` with the contraction
bound `itoSimpleProcessLp_norm_le`. For `φ ∈ L²(predictable, [0,T])`, this is
`∫₀ᵗ φ dB ∈ L²(μ)`. -/
@[expose]
noncomputable def itoProcessCLM (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u)) :
    Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas) →L[ℝ] Lp ℝ 2 μ :=
  (itoProcessLM hB T t hBmeas).extendOfNorm (simpleAssemblyT (𝓕 := 𝓕) (μ := μ) T hBmeas)

/-- **The bridge to B1a (definitional).** On the embedding of a `T`-bounded simple
process, the general CLM reproduces B1a's t-process `(V●B)_t`. Immediate from
`extendOfNorm_eq` + the contraction bound + `simpleAssembly_T_denseRange (𝓕 := 𝓕)`. -/
theorem itoProcessCLM_simpleAssembly_T (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (V : TBoundedSP (𝓕 := 𝓕) T hBmeas) :
    itoProcessCLM hB T t hBmeas (simpleAssemblyT (𝓕 := 𝓕) (μ := μ) T hBmeas V)
      = itoSimpleProcessLp hB hBmeas V.val t := by
  rw [itoProcessCLM, LinearMap.extendOfNorm_eq (simpleAssembly_T_denseRange (𝓕 := 𝓕) (μ :=
    μ) T hBmeas)
    ⟨1, fun W ↦ by rw [one_mul]; exact itoSimpleProcessLp_norm_le hB T t hBmeas W.val W.property⟩]
  rfl

/-- **The Itô integral process starts at zero.** On the dense simple processes this is
`itoSimpleProcess_zero_time`, and both sides are continuous-linear in the integrand. -/
@[simp] theorem itoProcessCLM_zero_time (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    itoProcessCLM hB T 0 hBmeas φ = 0 := by
  refine congrFun (DenseRange.equalizer (simpleAssembly_T_denseRange (𝓕 := 𝓕) (μ := μ) T hBmeas)
    (itoProcessCLM hB T 0 hBmeas).continuous
    (continuous_const (y := (0 : Lp ℝ 2 μ))) (funext fun V ↦ ?_)) φ
  simp only [Function.comp_apply, itoProcessCLM_simpleAssembly_T, itoSimpleProcessLp]
  refine Lp.ext (((memLp_itoSimpleProcess hB hBmeas V.val 0).coeFn_toLp).trans ?_)
  rw [itoSimpleProcess_zero_time]
  exact (Lp.coeFn_zero ℝ 2 μ).symm

omit [IsProbabilityMeasure μ] in
/-- B1a's martingale to the terminal: `μ[itoSimple V | 𝓕_t] = (V●B)_t` for
`T`-bounded `V` (`(V●B)_{T'} = itoSimple V` at `T' = t ⊔ T`). -/
theorem condExp_itoSimple_eq (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (V : SimpleProcess ℝ (𝓕)) (hVT : ∀ p ∈ V.value.support, p.2 ≤ T) :
    μ[itoSimple hBmeas V | 𝓕 t]
      =ᵐ[μ] fun ω ↦ itoSimpleProcess hBmeas V t ω := by
  have hT'eq : itoSimpleProcess hBmeas V (max t T) = itoSimple hBmeas V :=
    itoSimpleProcess_eq_itoSimple hBmeas V fun p hp ↦ (hVT p hp).trans (le_max_right t T)
  simpa only [hT'eq] using (itoSimpleProcess_isMartingale hB hBmeas V).2 t (max t T)
    (le_max_left t T)

/-- **The key identity.** The general Itô integral at time `t` is the
conditional-expectation projection of its terminal value `∫₀ᵀ φ dB` onto `𝓕_t`:
`(φ●B)_t = condExpL2 𝓕_t (itoIntegralCLMT (𝓕 := 𝓕) T φ)`. On the dense simple processes
this is B1a's martingale `(V●B)_t = μ[itoSimple V | 𝓕_t]`; both sides are
continuous-linear in `φ`, so it holds for all `φ`. Adaptedness and the martingale
property are corollaries. -/
theorem itoProcessCLM_eq_condExpL2 (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    itoProcessCLM hB T t hBmeas φ
      = (condExpL2 ℝ ℝ ((𝓕).le t)
          (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ) : Lp ℝ 2 μ) := by
  have hcont_R : Continuous fun ψ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas) ↦
      (condExpL2 ℝ ℝ ((𝓕).le t)
        (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas ψ) : Lp ℝ 2 μ) :=
    (continuous_subtype_val.comp (condExpL2 ℝ ℝ ((𝓕).le t)).continuous).comp
      (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas).continuous
  refine congrFun (DenseRange.equalizer (simpleAssembly_T_denseRange (𝓕 := 𝓕) (μ := μ) T hBmeas)
    (itoProcessCLM hB T t hBmeas).continuous hcont_R (funext fun V ↦ ?_)) φ
  simp only [Function.comp_apply]
  rw [itoProcessCLM_simpleAssembly_T, itoIntegralCLM_T_simpleAssembly_T (𝓕 := 𝓕)]
  refine Lp.ext ?_
  simp only [itoSimpleProcessLp, itoSimpleLp]
  filter_upwards [(memLp_itoSimpleProcess hB hBmeas V.val t).coeFn_toLp,
    (memLp_itoSimple hB hBmeas V.val).condExpL2_ae_eq_condExp (𝕜 := ℝ) ((𝓕).le t),
    condExp_itoSimple_eq hB T t hBmeas V.val V.property] with ω hω1 hω2 hω3
  rw [hω1, ← hω3, hω2]

/-- **a.e.-adaptedness.** `(φ●B)_t` is a.e. `𝓕_t`-measurable: by the key identity it
is (a `condExpL2` projection onto) the `𝓕_t`-measurable subspace. -/
theorem itoProcessCLM_aeStronglyMeasurable (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    AEStronglyMeasurable[𝓕 t]
      (itoProcessCLM hB T t hBmeas φ : Ω → ℝ) μ := by
  rw [itoProcessCLM_eq_condExpL2]
  exact mem_lpMeas_iff_aestronglyMeasurable.mp
    (condExpL2 ℝ ℝ ((𝓕).le t) (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ)).2

/-- **The general Itô integral is an L² martingale (B1b).** For `i ≤ j`,
`μ[(φ●B)_j | 𝓕_i] =ᵐ (φ●B)_i`. By the key identity each `(φ●B)_k` is the `𝓕_k`-
conditional expectation of the terminal integral `∫₀ᵀ φ dB`, so the martingale
property is the conditional-expectation tower `μ[μ[X | 𝓕_j] | 𝓕_i] = μ[X | 𝓕_i]`. -/
theorem itoIntegralProcessGen_isMartingale (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) {i j : ℝ≥0} (hij : i ≤ j) :
    μ[(itoProcessCLM hB T j hBmeas φ : Ω → ℝ) | 𝓕 i]
      =ᵐ[μ] (itoProcessCLM hB T i hBmeas φ : Ω → ℝ) := by
  -- each value is the conditional expectation of the terminal integral `X`.
  have hbridge : ∀ k : ℝ≥0,
      ((condExpL2 ℝ ℝ ((𝓕).le k)
          (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ) : Lp ℝ 2 μ) : Ω → ℝ)
        =ᵐ[μ] μ[(itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ : Ω → ℝ) | 𝓕 k] := by
    intro k
    have h := (Lp.memLp (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ)).condExpL2_ae_eq_condExp
      (𝕜 := ℝ) ((𝓕).le k)
    rwa [Lp.toLp_coeFn] at h
  rw [itoProcessCLM_eq_condExpL2, itoProcessCLM_eq_condExpL2]
  calc μ[((condExpL2 ℝ ℝ ((𝓕).le j)
            (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ) : Lp ℝ 2 μ) : Ω → ℝ) | 𝓕 i]
      =ᵐ[μ] μ[μ[(itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ : Ω → ℝ) | 𝓕 j]
              | 𝓕 i] := condExp_congr_ae (hbridge j)
    _ =ᵐ[μ] μ[(itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ : Ω → ℝ) | 𝓕 i] :=
        condExp_condExp_of_le ((𝓕).mono hij) ((𝓕).le j)
    _ =ᵐ[μ] ((condExpL2 ℝ ℝ ((𝓕).le i)
              (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ) : Lp ℝ 2 μ) : Ω → ℝ) := (hbridge i).symm

/-- **The Itô-isometry contraction.** `‖(φ●B)_t‖ ≤ ‖φ‖`: by the key identity
`(φ●B)_t` is the `𝓕_t`-conditional expectation of `∫₀ᵀ φ dB`, and conditional
expectation is an L² contraction; the terminal integral is an isometry
(`itoIntegralCLM_T_norm (𝓕 := 𝓕)`). -/
theorem itoProcessCLM_norm_le (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    ‖itoProcessCLM hB T t hBmeas φ‖ ≤ ‖φ‖ := by
  have hae : (itoProcessCLM hB T t hBmeas φ : Ω → ℝ)
      =ᵐ[μ] μ[(itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ : Ω → ℝ) | 𝓕 t] := by
    rw [itoProcessCLM_eq_condExpL2]
    have h := (Lp.memLp (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ)).condExpL2_ae_eq_condExp
      (𝕜 := ℝ) ((𝓕).le t)
    rwa [Lp.toLp_coeFn] at h
  rw [Lp.norm_def, ← itoIntegralCLM_T_norm (𝓕 := 𝓕) hB T hBmeas φ, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp (itoIntegralCLMT (𝓕 :=
    𝓕) hB T hBmeas φ)).eLpNorm_lt_top.ne ?_
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_condExp_le_eLpNorm _ (by simp)

/-- **At the terminal time the process is the terminal integral.** `(φ●B)_T = itoIntegralCLMT (𝓕 :=
   𝓕) φ`
as `Lp` elements: both are continuous-linear in `φ` and reproduce `itoSimple V` on the dense
simple processes (`(V●B)_T = itoSimple V`). -/
theorem itoProcessCLM_terminal_eq (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    itoProcessCLM hB T T hBmeas φ = itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ :=
  congrFun (DenseRange.equalizer (simpleAssembly_T_denseRange (𝓕 := 𝓕) (μ := μ) T hBmeas)
    (itoProcessCLM hB T T hBmeas).continuous (itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas).continuous
    (funext fun V ↦ by
      simp only [Function.comp_apply, itoProcessCLM_simpleAssembly_T,
        itoIntegralCLM_T_simpleAssembly_T (𝓕 := 𝓕), itoSimpleProcessLp, itoSimpleLp,
        itoSimpleProcess_eq_itoSimple hBmeas V.val (fun p hp ↦ V.property p hp)])) φ

/-- **Terminal Itô isometry.** At the horizon the process is the terminal integral
(`itoProcessCLM_terminal_eq`), so `‖(φ●B)_T‖ = ‖φ‖` exactly. -/
theorem itoProcessCLM_norm_terminal (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    ‖itoProcessCLM hB T T hBmeas φ‖ = ‖φ‖ := by
  rw [itoProcessCLM_terminal_eq hB T hBmeas φ, itoIntegralCLM_T_norm (𝓕 := 𝓕) hB T hBmeas φ]

/-- **The Itô integral is centered**, `𝔼[∫₀ᵀ φ dB] = 0`: the integral process is a
martingale started at `0`, and conditioning preserves the mean. -/
theorem integral_itoIntegralCLM_T (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    ∫ ω, itoIntegralCLMT (𝓕 := 𝓕) hB T hBmeas φ ω ∂μ = 0 := by
  have hmart := itoIntegralProcessGen_isMartingale hB T hBmeas φ (i := 0) (j := T) zero_le
  rw [itoProcessCLM_zero_time hB T hBmeas φ] at hmart
  rw [← itoProcessCLM_terminal_eq hB T hBmeas φ,
    ← integral_condExp ((𝓕).le 0), integral_congr_ae hmart]
  simp

/-- **L²-continuity.** `t ↦ (φ●B)_t` is continuous into `Lp ℝ 2 μ`. The simple-
process integrals `t ↦ (Vₙ●B)_t` (continuous by B1a's
`itoSimpleProcessLp_l2_continuous`) approximate it *uniformly in `t`* — the
contraction `‖(φ●B)_t − (Vₙ●B)_t‖ ≤ ‖φ − Vₙ‖` is `t`-free — so the limit is
continuous (`TendstoUniformly.continuous`). -/
theorem itoIntegralProcessGen_l2_continuous (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasureT (𝓕 := 𝓕) (μ := μ) T hBmeas)) :
    Continuous (fun t ↦ itoProcessCLM hB T t hBmeas φ) := by
  -- approximate `φ` by a sequence of simple-process embeddings (dense range).
  obtain ⟨g, hg_range, hg_lim⟩ := mem_closure_iff_seq_limit.mp
    ((simpleAssembly_T_denseRange (𝓕 := 𝓕) (μ := μ) T hBmeas).closure_range.ge (Set.mem_univ φ))
  choose V hV using hg_range
  -- each approximant's process is continuous in `t` (bridge to B1a's continuity).
  have hcont_n : ∀ n, Continuous (fun t ↦ itoProcessCLM hB T t hBmeas (g n)) := fun n ↦ by
    simp only [← hV n, itoProcessCLM_simpleAssembly_T]
    exact itoSimpleProcessLp_l2_continuous hB hBmeas (V n).val
  -- uniform convergence: `dist ≤ ‖φ − gₙ‖ → 0`, independent of `t`.
  have huniform : TendstoUniformly (fun n t ↦ itoProcessCLM hB T t hBmeas (g n))
      (fun t ↦ itoProcessCLM hB T t hBmeas φ) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hnorm_lim : Filter.Tendsto (fun n ↦ ‖φ - g n‖) Filter.atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := φ)).sub hg_lim
      simpa using this.norm
    filter_upwards [hnorm_lim.eventually (eventually_lt_nhds hε)] with n hn t
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_le_of_lt (itoProcessCLM_norm_le hB T t hBmeas (φ - g n)) hn
  exact huniform.continuous (Filter.Eventually.of_forall hcont_n).frequently

end CommonItoProcessGeneral
end LinearStochastic

end
end
end Papers.arxiv_2610_14975
