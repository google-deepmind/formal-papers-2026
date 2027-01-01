/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeDesignSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ} {F : E → ℝ}
  {Y : Ω → ℝ} {g : E →L[ℝ] ℝ}

/-- A finite family of outcome probabilities regular along every direction. -/
structure Law (P : Ω → E → ℝ) : Prop where
  /-- `Law.smooth` has type `∀ v, Smooth (observe v P)`. -/
  smooth : ∀ v, Smooth (observe v P)
  /-- `Law.total` has type `∀ x, ∑ y, P y x = 1`. -/
  total : ∀ x, ∑ y, P y x = 1

/-- Fields of `LawBound` for the companion construction: `info`. -/
structure LawBound (P : Ω → E → ℝ) (F : E → ℝ) : Prop extends Law P where
  /-- `LawBound.info` has type `∀ v, StopFilter.information (observe v P) ≤ F v`. -/
  info : ∀ v, StopFilter.information (observe v P) ≤ F v

/-- `risk` is given by `variance Y (observe 0 P)`. -/
def risk (P : Ω → E → ℝ) (Y : Ω → ℝ) := variance Y (observe 0 P)

/-- `Calibrated` is given by `∀ v, HasDerivAt (mean Y (observe v P)) (g v) 0`. -/
def Calibrated (P : Ω → E → ℝ) (Y : Ω → ℝ) (g : E →L[ℝ] ℝ) :=
  ∀ v, HasDerivAt (mean Y (observe v P)) (g v) 0

theorem Physical.lawBound {T : Layout E} (h : Physical T P) : LawBound P T.value := by
  refine ⟨⟨fun v => (h.upper v).1, fun x => ?_⟩, fun v => (h.upper v).2.2⟩
  simpa only [observe, line, one_smul] using (h.upper x).2.1 1

theorem Law.observed_total (h : Law P) (v : E) (t : ℝ) :
    ∑ i, observe v P i t = 1 := h.total (t • v)

theorem Law.stationary (h : Law P) (v : E) : ∑ y, deriv (line v (P y)) 0 = 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) fun y _ => ((h.smooth v).diff y).hasDerivAt
  rw [show (fun t => ∑ y, observe v P y t) = fun _ => 1 from funext (h.observed_total v)] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem risk_eq (P : Ω → E → ℝ) (Y : Ω → ℝ) (v : E) :
    risk P Y = variance Y (observe v P) := by
  simp only [risk, variance, mean, observe, line, zero_smul]

theorem Law.risk_nonnegative (h : Law P) (Y : Ω → ℝ) : 0 ≤ risk P Y :=
  sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ((h.smooth 0).nonneg i 0)

theorem LawBound.score (h : LawBound P F) (hy : Calibrated P Y g) (v : E) :
    g v ^ 2 ≤ risk P Y * F v := by
  have hb := (h.smooth v).calibration (h.observed_total v) Y
  rw [(hy v).deriv, ← risk_eq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (h.info v) (h.risk_nonnegative Y))

theorem LawBound.impossible (h : LawBound P F) {v : E} (hv : g v = 1)
    (hz : F v = 0) (Y : Ω → ℝ) : ¬ Calibrated P Y g := by
  intro hy
  have hb := h.score hy v
  rw [hv,hz] at hb
  norm_num at hb

theorem LawBound.lower (h : LawBound P F) (hy : Calibrated P Y g)
    {v : E} (hv : g v = 1) (hp : 0 < F v) : 1 / F v ≤ risk P Y := by
  apply (div_le_iff₀ hp).mpr
  simpa only [hv, one_pow] using h.score hy v

theorem Moments.calibrated (hm : Moments P Y g) (hp : Law P) : Calibrated P Y g :=
  fun v => ((hp.smooth v).mean_deriv Y).congr_deriv (hm.response v)

theorem Moments.rescale {p : ℝ} (hm : Moments P Y (√p • g)) (hl : Law P)
    (hp : 0 < p) :
    Calibrated P (fun y => Y y / √p) g ∧ risk P (fun y => Y y / √p) ≤ 1 / p := by
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have he (v : E) :
      mean (fun y => Y y / √p) (observe v P) = fun t => mean Y (observe v P) t / √p := by
    ext t
    simp only [mean, Finset.sum_div,div_mul_eq_mul_div]
  constructor
  · intro v
    rw [he]
    have hd := (hm.calibrated hl v).div_const (√p)
    exact hd.congr_deriv (by change √p * g v / √p = _; field_simp)
  · have hz : mean Y (observe 0 P) 0 = 0 := by
      simp only [mean, observe, line, zero_smul, hm.centered]
    simp only [risk, StopBridge.variance, he, hz, zero_div]
    simp only [sub_zero, div_pow, Real.sq_sqrt hp.le,div_mul_eq_mul_div,← Finset.sum_div,
      observe, line, zero_smul]
    exact div_le_div_of_nonneg_right hm.budget hp.le

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
