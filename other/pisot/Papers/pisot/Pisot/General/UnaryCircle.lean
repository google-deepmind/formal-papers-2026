/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.FinalSpectralTransport
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique

public section

noncomputable section
open MeasureTheory Function Set

namespace Papers.pisot.Pisot.General.Unary
open Papers.pisot.Pisot.SpectralTransport

/-- Translation of the circle with period `c` by the real time `t`. -/
@[expose] def circleMotion (c t : ℝ) (x : AddCircle c) : AddCircle c := (t : AddCircle c) + x

theorem circleMotion_preserves (c : ℝ) [Fact (0 < c)] (t : ℝ) :
    MeasurePreserving (circleMotion c t) AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  measurePreserving_add_left _ _

theorem unique_circle_probability (c : ℝ) [Fact (0 < c)] (ν : Measure (AddCircle c))
    [IsProbabilityMeasure ν] (h : ∀ t, MeasurePreserving (circleMotion c t) ν ν) :
    ν = AddCircle.haarAddCircle := by
  let : ν.IsAddLeftInvariant := ⟨fun g => by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective g
    exact (h t).map_eq⟩
  let : ν.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Each standard Fourier mode has angular frequency 2πn/c under real translation. -/
theorem dense_circle_eigenfunctions (c : ℝ) [Fact (0 < c)] :
    Dense (↑(Submodule.span ℂ (eigenfunctions (circleMotion c) phase AddCircle.haarAddCircle)) :
      Set (Lp ℂ 2 (@AddCircle.haarAddCircle c _))) := by
  have hd : Dense (↑(Submodule.span ℂ (Set.range (@fourierLp c _ 2 _))) :
      Set (Lp ℂ 2 (@AddCircle.haarAddCircle c _))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (span_fourierLp_closure_eq_top (by norm_num))
  apply hd.mono (Submodule.span_mono ?_)
  rintro _ ⟨n,rfl⟩
  refine ⟨orthonormal_fourier.linearIndependent.ne_zero n, 2 * Real.pi * n / c, ?_⟩
  intro t
  have hf := coeFn_fourierLp (T := c) 2 n
  filter_upwards [hf, hf.comp_tendsto (circleMotion_preserves c
      t).quasiMeasurePreserving.tendsto_ae]
    with x hx ht
  simp only [Function.comp_apply] at ht
  rw [ht,hx]
  have hmult : fourier n (circleMotion c t x) =
      fourier n (t : AddCircle c) * fourier n x := by
    simp only [circleMotion, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rw [hmult, fourier_coe_apply]
  congr 1
  unfold phase
  congr 1
  push_cast
  ring

end Papers.pisot.Pisot.General.Unary
