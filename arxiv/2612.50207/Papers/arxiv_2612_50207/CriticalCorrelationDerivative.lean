/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PerformanceCoordinate
public import Papers.arxiv_2612_50207.StationaryCurvature
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The slope of the critical squared correlation in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath Filter
open scoped Topology ContDiff

/-- The critical squared correlation is analytic jointly in the two penalties and
the positive scalar coordinate. -/
theorem scalarCriticalSquaredCorrelation_joint_analyticAt {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w) :
    AnalyticAt ℝ (fun a : (ℝ × ℝ) × ℝ ↦ scalarCriticalSquaredCorrelation g k a.1.1 a.1.2 a.2)
      (p, w) := by
  obtain ⟨hX, hzX, _⟩ := scalar_root_spec hg hx hw.le
  obtain ⟨hY, hzY, _⟩ := scalar_root_spec hk hy hw.le
  have hd := mul_pos (mul_pos hw (sub_pos.mpr (lt_min_iff.mp hzX).1))
    (sub_pos.mpr (lt_min_iff.mp hzY).1)
  apply ContDiffAt.analyticAt
  unfold scalarCriticalSquaredCorrelation
  apply ContDiffAt.div
  · fun_prop
  · unfold z
    fun_prop (disch := first | exact hX.ne' | exact hY.ne' | positivity)
  · exact hd.ne'

/-- The logarithmic slope in equation (performance-Rw), with the two marginal
derivatives expressed through their discriminants. The slope is strictly negative. -/
theorem log_scalarCriticalSquaredCorrelation_hasDerivAt {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w) :
    let dX := Real.sqrt ((1+g+p.1)^2-4*g+4*p.1*w)
    let dY := Real.sqrt ((1+k+p.2)^2-4*k+4*p.2*w)
    let slope := 1/(1+w) - 1/w + (-p.1/dX)/(1-z g p.1 w) + (-p.2/dY)/(1-z k p.2 w)
    HasDerivAt (fun v ↦ Real.log (scalarCriticalSquaredCorrelation g k p.1 p.2 v)) slope w ∧
      slope < 0 := by
  intro dX dY slope
  let X := z g p.1
  let Y := z k p.2
  have posX {a : ℝ} (ha : 0 < a) : 0 < 1-X a :=
    sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx ha.le).2.1).1
  have posY {a : ℝ} (ha : 0 < a) : 0 < 1-Y a :=
    sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy ha.le).2.1).1
  have hDX : 0 < dX := Real.sqrt_pos.mpr (scalar_root_spec hg hx hw.le).1
  have hDY : 0 < dY := Real.sqrt_pos.mpr (scalar_root_spec hk hy hw.le).1
  have hX : HasDerivAt X (-p.1/dX) w := z_derivative hx hg hw
  have hY : HasDerivAt Y (-p.2/dY) w := z_derivative hy hk hw
  have h₁ : 0 < 1+w := by linarith
  have h := (((((hasDerivAt_id w).const_add 1).log h₁.ne').const_add (Real.log (g*k))).fun_sub
    ((hasDerivAt_id w).log hw.ne')).fun_sub ((hX.const_sub 1).log (posX hw).ne')
  have h' := h.fun_sub ((hY.const_sub 1).log (posY hw).ne')
  constructor
  · apply (h'.congr_of_eventuallyEq ?_).congr_deriv
    · dsimp only [slope, X, Y, id]
      ring
    · filter_upwards [lt_mem_nhds hw] with a ha
      have hA : 0 < 1+a := by linarith
      change Real.log (g*k*(1+a)/(a*(1-X a)*(1-Y a))) = _
      rw [Real.log_div (mul_pos (mul_pos hg hk) hA).ne'
          (mul_pos (mul_pos ha (posX ha)) (posY ha)).ne',
        Real.log_mul (mul_pos hg hk).ne' hA.ne',
        Real.log_mul (mul_pos ha (posX ha)).ne' (posY ha).ne',
        Real.log_mul ha.ne' (posX ha).ne']
      dsimp only [id]
      ring
  · have h₀ : 1/(1+w) - 1/w < 0 :=
      sub_neg.mpr (one_div_lt_one_div_of_lt hw (by linarith))
    have a := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hx) hDX) (posX hw)
    have b := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hy) hDY) (posY hw)
    exact add_neg (add_neg h₀ a) b

/-- The signal equation is transverse at every positive coordinate, including the edge. -/
theorem scalarCriticalSquaredCorrelation_deriv_neg {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w) :
    deriv (scalarCriticalSquaredCorrelation g k p.1 p.2) w < 0 := by
  let f := scalarCriticalSquaredCorrelation g k p.1 p.2
  have hp : 0 < f w := by
    apply div_pos (mul_pos (mul_pos hg hk) (by linarith : 0 < 1+w))
    exact mul_pos (mul_pos hw (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.le).2.1).1))
      (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1)
  have hd : DifferentiableAt ℝ f w :=
    (scalarCriticalSquaredCorrelation_joint_analyticAt hg hk hx hy hw).differentiableAt.comp w
      (f := fun a : ℝ ↦ (p, a)) (by fun_prop)
  obtain ⟨hs, hneg⟩ := log_scalarCriticalSquaredCorrelation_hasDerivAt hg hk hx hy hw
  have hlog : deriv (fun a ↦ Real.log (f a)) w < 0 := hs.deriv.trans_lt hneg
  rw [deriv.log hd hp.ne'] at hlog
  exact lt_of_not_ge fun h ↦ hlog.not_ge (div_nonneg h hp.le)

end Papers.arxiv_2612_50207.SphericalDesign
