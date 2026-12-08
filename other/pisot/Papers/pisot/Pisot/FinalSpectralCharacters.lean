/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.FinalSpectralTransport
public import Papers.pisot.Pisot.MefFactor
public import Mathlib.Analysis.Fourier.AddCircleMulti

public section

/-! # Finite-coordinate characters on the full history group -/

noncomputable section
open MeasureTheory Set Function
open scoped Matrix
namespace Papers.pisot.Pisot.SpectralTransport

variable {G J : Type*} [TopologicalSpace G] [CompactSpace G]

/-- Finite products of coordinate characters and their complex conjugates. -/
inductive FiniteMode (c : J → C(G, ℂ)) : C(G, ℂ) → Prop
  | one : FiniteMode c 1
  | coord (j : J) : FiniteMode c (c j)
  | mul {f g} : FiniteMode c f → FiniteMode c g → FiniteMode c (f * g)
  | conj {f} : FiniteMode c f → FiniteMode c (star f)

private def characterAlgebra (c : J → C(G, ℂ)) : StarSubalgebra ℂ C(G, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ {f | FiniteMode c f}
  star_mem' := by
    change Algebra.adjoin ℂ {f | FiniteMode c f} ≤ star (Algebra.adjoin ℂ {f | FiniteMode c f})
    apply Algebra.adjoin_le
    intro f hf
    exact Algebra.subset_adjoin (FiniteMode.conj hf)

/-- Uniform density of the restricted finite characters follows from complex
Stone–Weierstrass and point separation by the original coordinates. -/
theorem dense_finiteModes (c : J → C(G, ℂ))
    (hsep : ∀ x y : G, x ≠ y → ∃ j, c j x ≠ c j y) :
    Dense (Submodule.span ℂ {f | FiniteMode c f} : Set C(G, ℂ)) := by
  have hspan : (characterAlgebra c).toSubalgebra.toSubmodule =
      Submodule.span ℂ {f | FiniteMode c f} := by
    apply Algebra.adjoin_eq_span_of_subset
    intro f hf
    apply Submodule.subset_span
    exact Submonoid.closure_induction (fun _ h => h) (FiniteMode.one)
      (fun _ _ _ _ ha hb => FiniteMode.mul ha hb) hf
  have hs : (characterAlgebra c).SeparatesPoints := by
    intro x y hxy
    obtain ⟨j, hj⟩ := hsep x y hxy
    exact ⟨_, ⟨c j, Algebra.subset_adjoin (FiniteMode.coord j), rfl⟩, hj⟩
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← hspan]
  exact congrArg (fun A : StarSubalgebra ℂ C(G, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)

private theorem phase_add_frequency (a b t : ℝ) :
    phase (a + b) t = phase a t * phase b t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_neg_frequency (a t : ℝ) : star (phase a t) = phase (-a) t := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

omit [CompactSpace G] in
theorem finiteMode_frequency {c : J → C(G, ℂ)} {T : ℝ → G → G}
    (hc : ∀ j, ∃ ω, ∀ t x, c j (T t x) = phase ω t * c j x)
    {f : C(G, ℂ)} (hf : FiniteMode c f) :
    ∃ ω, ∀ t x, f (T t x) = phase ω t * f x := by
  induction hf with
  | one => exact ⟨0, fun t x => by simp [phase]⟩
  | coord j => exact hc j
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁
    obtain ⟨b, hb⟩ := ih₂
    exact ⟨a+b, fun t x => by
      simp only [ContinuousMap.mul_apply, ha, hb, phase_add_frequency]; ring⟩
  | conj _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨-a, fun t x => by
      simp only [ContinuousMap.star_apply, ha, star_mul', phase_neg_frequency]⟩

/-- Continuous functions are dense in L² for this compact metrizable
Borel measure, so the actual simultaneous flow eigenfunctions span densely. -/
theorem dense_flow_eigenfunctions_of_coordinates [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (T : ℝ → G → G) (hT : ∀ t, MeasurePreserving (T t) μ μ) (c : J → C(G, ℂ))
    (hsep : ∀ x y : G, x ≠ y → ∃ j, c j x ≠ c j y)
    (hc : ∀ j, ∃ ω, ∀ t x, c j (T t x) = phase ω t * c j x) :
    Dense (Submodule.span ℂ (eigenfunctions T phase μ) : Set (Lp ℂ 2 μ)) := by
  let C := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  apply dense_span_of_map C (ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num))
    (dense_finiteModes c hsep)
  intro f hf
  by_cases hz : C f = 0
  · rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨ω, hω⟩ := finiteMode_frequency hc hf
  apply Submodule.subset_span
  refine ⟨hz, ω, fun t => ?_⟩
  have hrep : (C f : G → ℂ) =ᵐ[μ] f := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f
  filter_upwards [hrep, hrep.comp_tendsto (hT t).quasiMeasurePreserving.tendsto_ae] with x hx ht
  exact ht.trans ((hω t x).trans (congrArg (phase ω t * ·) hx.symm))

end Papers.pisot.Pisot.SpectralTransport
namespace Papers.pisot.Pisot.Native.NativeTorusLift

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]
open Papers.pisot.Pisot.SpectralTransport

variable {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ} (d : NativeTorusLift σ β ℓ)

/-- The circle character of one letter at one ancestor level. -/
def historyCoordinate (j : ℕ × Letter) : C(d.historyGroup, ℂ) where
  toFun g := (AddCircle.toCircle (g.val j.1 j.2) : ℂ)
  continuous_toFun := continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
    ((continuous_apply j.2).comp ((continuous_apply j.1).comp continuous_subtype_val)))

theorem historyCoordinate_separates (x y : d.historyGroup) (hxy : x ≠ y) :
    ∃ j, d.historyCoordinate j x ≠ d.historyCoordinate j y := by
  by_contra! he
  apply hxy
  apply Subtype.ext
  funext n i
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (he (n,i)))

theorem historyCoordinate_frequency (j : ℕ × Letter) :
    ∃ ω, ∀ t g, d.historyCoordinate j (d.historyRotationFlow t g) =
      SpectralTransport.phase ω t * d.historyCoordinate j g := by
  refine ⟨2 * Real.pi / β^j.1 / (ℓ ⬝ᵥ d.frequency) * d.frequency j.2, fun t g => ?_⟩
  change (AddCircle.toCircle
    (((t / β^j.1 / (ℓ ⬝ᵥ d.frequency) * d.frequency j.2 : ℝ) : AddCircle (1 : ℝ)) +
      g.val j.1 j.2) : ℂ) = _ * _
  rw [AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  unfold Papers.pisot.Pisot.SpectralTransport.phase
  congr 1
  push_cast
  ring

/-- The normalized Haar L² space of the full compact history group has
dense eigenspan for the real physical rotation. -/
theorem dense_historyRotation_eigenfunctions [MeasurableSpace d.historyGroup]
    [BorelSpace d.historyGroup] :
    Dense (Submodule.span ℂ (eigenfunctions d.historyRotationFlow SpectralTransport.phase
      (d.historyHaar : Measure d.historyGroup)) :
      Set (Lp ℂ 2 (d.historyHaar : Measure d.historyGroup))) :=
  dense_flow_eigenfunctions_of_coordinates _ _ d.measurePreserving_historyRotation
    d.historyCoordinate d.historyCoordinate_separates d.historyCoordinate_frequency

end Papers.pisot.Pisot.Native.NativeTorusLift
