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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real matrix calculus in the transverse impact plane
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

/-- Real two by two matrices acting on the transverse plane. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
/-- Trace as a continuous real linear functional. -/
def trMap : Mat →L[ℝ] ℝ := (traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap
/-- Transpose as a continuous real linear map. -/
def trpMap : Mat →L[ℝ] Mat :=
  (transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
/-- Evaluate a matrix at row i and column j. -/
def component (i j : Fin 2) : Mat →L[ℝ] ℝ := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap

variable {t : ℝ} {J : ℝ → Mat} {B : Mat}

theorem tr_rate (h : HasDerivAt J B t) :
    HasDerivAt (fun u => trace (J u)) (trace B) t :=
  trMap.hasFDerivAt.comp_hasDerivAt t h

theorem trp_rate (h : HasDerivAt J B t) :
    HasDerivAt (fun u => (J u)ᵀ) Bᵀ t :=
  trpMap.hasFDerivAt.comp_hasDerivAt t h

theorem entry_rate (h : HasDerivAt J B t) (i j : Fin 2) :
    HasDerivAt (fun u => J u i j) (B i j) t :=
  (component i j).hasFDerivAt.comp_hasDerivAt t h

theorem inverse_rate (h : HasDerivAt J B t) (d : 0 < (J t).det) :
    HasDerivAt (fun u => (J u)⁻¹) (-((J t)⁻¹ * B * (J t)⁻¹)) t := by
  have hm := (Matrix.isUnit_iff_isUnit_det (J t)).mpr (isUnit_iff_ne_zero.mpr d.ne')
  have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) hm.unit
  have hr := hf.comp_hasDerivAt t h
  have he : (↑hm.unit⁻¹ : Mat) = (J t)⁻¹ := by
    rw [nonsing_inv_eq_ringInverse]
    exact (Ring.inverse_unit hm.unit).symm
  change HasDerivAt (Ring.inverse ∘ J)
    (-((↑hm.unit⁻¹ : Mat) * B * (↑hm.unit⁻¹ : Mat))) t at hr
  simpa only [Function.comp_def,he,nonsing_inv_eq_ringInverse] using! hr

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
