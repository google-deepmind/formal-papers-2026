/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

public section

/-! # Hilbert space transport for dynamical eigenfunctions -/

noncomputable section
open MeasureTheory Set Function
namespace Papers.pisot.Pisot.SpectralTransport

/-- The phase convention of the native real flow. -/
@[expose] def phase (ω t : ℝ) : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

theorem norm_phase (ω t : ℝ) : ‖phase ω t‖ = 1 := by
  rw [phase, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Nonzero simultaneous eigenfunctions, with a specified family of scalar characters. -/
@[expose] def eigenfunctions {K I : Type*} (T : I → X → X) (χ : K → I → ℂ) (μ : Measure X) :
    Set (Lp ℂ 2 μ) :=
  {f | f ≠ 0 ∧ ∃ k, ∀ t, ∀ᵐ x ∂μ, f (T t x) = χ k t * f x}

/-- The complex linear isometry on L² given by precomposition with a measure-preserving map. -/
abbrev pull {f : X → Y} (h : MeasurePreserving f μ ν) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ f h

theorem isClosed_range_pull {f : X → Y} (h : MeasurePreserving f μ ν) :
    IsClosed (range (pull h)) := (pull h).isometry.isClosedEmbedding.isClosed_range

theorem pull_eq_smul_iff {T : X → X} (h : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ) (z : ℂ) :
    pull h f = z • f ↔ ∀ᵐ x ∂μ, f (T x) = z * f x := by
  have h₁ := Lp.coeFn_compMeasurePreserving f h
  have h₂ := Lp.coeFn_smul z f
  constructor
  · intro he
    exact h₁.symm.trans ((congrArg (fun g : Lp ℂ 2 μ => (g : X → ℂ)) he) ▸ h₂)
  · intro he
    have hmid : ((f : X → ℂ) ∘ T) =ᵐ[μ] z • (f : X → ℂ) := he
    exact Lp.ext (h₁.trans (hmid.trans h₂.symm))

/-- Contravariant functoriality also holds for an a.e. commuting diagram. -/
theorem pull_intertwines {p : X → Y} {T : X → X} {S : Y → Y}
    (hp : MeasurePreserving p μ ν) (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) (he : (p ∘ T) =ᵐ[μ] (S ∘ p)) (f : Lp ℂ 2 ν) :
    pull hp (pull hS f) = pull hT (pull hp f) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (hS.comp hp)).trans
    ((he.symm.fun_comp f).trans (Lp.coeFn_compMeasurePreserving f (hp.comp hT)).symm)

theorem pull_surjective_of_inverse {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) (h : LeftInverse R T) : Surjective (pull hT) := by
  intro f
  refine ⟨pull hR f, ?_⟩
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : R ∘ T = id := funext h
  simp only [he, Lp.compMeasurePreserving_id_apply]

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The adjoint of an intertwining isometric embedding intertwines each
time operator when the operator on the embedded space is onto. -/
theorem adjoint_intertwines (W : F →ₗᵢ[ℂ] E) (U : E →ₗᵢ[ℂ] E) (V : F →ₗᵢ[ℂ] F)
    (hV : Surjective V) (h : ∀ x, W (V x) = U (W x)) (v : E) :
    W.toContinuousLinearMap.adjoint (U v) = V (W.toContinuousLinearMap.adjoint v) := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨x, rfl⟩ := hV y
  rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    h, U.inner_map_map, V.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  rfl

end Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous linear map with dense range sends a dense linear span
to a dense linear span whenever the images of its generators lie in that span. -/
theorem dense_span_of_map (A : E →L[ℂ] F) (hA : DenseRange A) {s : Set E} {r : Set F}
    (hs : Dense (Submodule.span ℂ s : Set E))
    (h : ∀ x ∈ s, A x ∈ Submodule.span ℂ r) : Dense (Submodule.span ℂ r : Set F) := by
  let S := Submodule.span ℂ r
  have hle : Submodule.span ℂ s ≤ S.comap A.toLinearMap := Submodule.span_le.mpr h
  have hpre : (Submodule.span ℂ s : Set E) ⊆ A ⁻¹' closure (S : Set F) :=
    fun x hx => subset_closure (hle hx)
  have hall (x : E) : A x ∈ closure (S : Set F) :=
    closure_minimal hpre (isClosed_closure.preimage A.continuous) (hs x)
  exact fun y => closure_minimal (range_subset_iff.mpr hall) isClosed_closure (hA y)

/-- Density of the simultaneous eigenspan descends through a
measure-preserving factor of invertible dynamics. -/
theorem dense_eigenfunctions_factor {K I : Type*} {T : I → X → X} {S : I → Y → Y}
    {p : X → Y} (χ : K → I → ℂ) (hp : MeasurePreserving p μ ν)
    (hT : ∀ t, MeasurePreserving (T t) μ μ) (hS : ∀ t, MeasurePreserving (S t) ν ν)
    (hinv : ∀ t, Surjective (pull (hS t)))
    (he : ∀ t, (p ∘ T t) =ᵐ[μ] (S t ∘ p))
    (hd : Dense (Submodule.span ℂ (eigenfunctions T χ μ) : Set (Lp ℂ 2 μ))) :
    Dense (Submodule.span ℂ (eigenfunctions S χ ν) : Set (Lp ℂ 2 ν)) := by
  let W := pull hp
  let A := W.toContinuousLinearMap.adjoint
  have hA : Surjective A := fun v => ⟨W v, DFunLike.congr_fun W.adjoint_comp_self v⟩
  apply dense_span_of_map A hA.denseRange hd
  rintro f ⟨_, k, hk⟩
  by_cases hz : A f = 0
  · rw [hz]
    exact Submodule.zero_mem _
  apply Submodule.subset_span
  refine ⟨hz, k, fun t => (pull_eq_smul_iff (hS t) _ _).mp ?_⟩
  have hcomm := adjoint_intertwines W (pull (hT t)) (pull (hS t)) (hinv t)
    (pull_intertwines hp (hT t) (hS t) (he t)) f
  change A (pull (hT t) f) = pull (hS t) (A f) at hcomm
  rw [← hcomm, (pull_eq_smul_iff (hT t) f _).mpr (hk t), map_smul]

/-- If a factor pullback is onto, it carries a dense eigenspan upstairs. -/
theorem dense_eigenfunctions_pullback {K I : Type*} {T : I → X → X} {S : I → Y → Y}
    {p : X → Y} (χ : K → I → ℂ) (hp : MeasurePreserving p μ ν)
    (hT : ∀ t, MeasurePreserving (T t) μ μ) (hS : ∀ t, MeasurePreserving (S t) ν ν)
    (he : ∀ t, (p ∘ T t) =ᵐ[μ] (S t ∘ p)) (ho : Surjective (pull hp))
    (hd : Dense (Submodule.span ℂ (eigenfunctions S χ ν) : Set (Lp ℂ 2 ν))) :
    Dense (Submodule.span ℂ (eigenfunctions T χ μ) : Set (Lp ℂ 2 μ)) := by
  apply dense_span_of_map (pull hp).toContinuousLinearMap ho.denseRange hd
  rintro f ⟨hf, k, hk⟩
  have hn : pull hp f ≠ 0 := fun h => hf ((pull hp).injective (h.trans (map_zero (pull hp)).symm))
  apply Submodule.subset_span
  refine ⟨hn, k, fun t => (pull_eq_smul_iff (hT t) _ _).mp ?_⟩
  change pull (hT t) (pull hp f) = χ k t • pull hp f
  rw [← pull_intertwines hp (hT t) (hS t) (he t), (pull_eq_smul_iff (hS t) f _).mpr (hk t),
    map_smul]

end Papers.pisot.Pisot.SpectralTransport
