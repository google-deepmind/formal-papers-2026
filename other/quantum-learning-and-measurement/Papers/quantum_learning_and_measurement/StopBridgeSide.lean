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

public import Papers.quantum_learning_and_measurement.StopBridgeNoGain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Reference
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type} [Fintype Ω] (R : Reference (ℝ × E) Ω)

/-- A reference is insensitive to the target coordinate at the operating point. -/
def Blind := ∀ i, R.D i (1,0) = 0

/-- `target` is given by `ContinuousLinearMap.fst ℝ ℝ E`. -/
def target (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : (ℝ × E) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ E

theorem target_nonzero : target E ≠ 0 := by
  intro h
  have hh := ContinuousLinearMap.ext_iff.mp h (1,0)
  exact one_ne_zero (show (1 : ℝ) = 0 from hh)

theorem blind_info (hb : R.Blind) (u : E) : R.info (1,-u) = R.info (0,u) := by
  have he (i) : R.D i (1,-u) = -R.D i (0,u) := by
    rw [show ((1,-u) : ℝ × E) = (1,0) - (0,u) by simp, map_sub, hb i, zero_sub]
  simp only [info,form,he,neg_mul_neg]

/-- `criterion` is given by `F (1,-u) + R.info (0,u)`. -/
def criterion (F : ℝ × E → ℝ) (u : E) := F (1,-u) + R.info (0,u)

theorem criterion_eq (hb : R.Blind) (F : ℝ × E → ℝ) (u : E) :
    R.info (1,-u) + F (1,-u) = R.criterion F u := by
  rw [criterion,R.blind_info hb,add_comm]

theorem criterion_precision (hb : R.Blind) (F : ℝ × E → ℝ) {u : E}
    (hu : ∀ w, R.criterion F u ≤ R.criterion F w) :
    unitPrecision (target E) (fun v => R.info v + F v) = R.criterion F u := by
  refine Eq.trans (precision_at (v := (1,-u)) (show target E (1,-u) = 1 from rfl) ?_)
    (R.criterion_eq hb F u)
  rintro ⟨x,y⟩ hx
  change x = 1 at hx
  subst x
  have hm := hu (-y)
  rwa [← R.criterion_eq hb, ← R.criterion_eq hb,neg_neg] at hm

variable [FiniteDimensional ℝ E]
  {F : ℝ × E → ℝ} {K : Set ((ℝ × E) →L[ℝ] ℝ)} {D A : Procedures (ℝ × E)}

theorem criterion_minimum (hb : R.Blind) (h : Supports K F) :
    ∃ u, (∀ w, R.criterion F u ≤ R.criterion F w) ∧
      unitPrecision (target E) (fun v => R.info v + F v) = R.criterion F u := by
  obtain ⟨⟨x,y⟩,hx,hm⟩ := (R.supports.combine h).minimum (target E) target_nonzero
  change x = 1 at hx
  subst x
  have hh (w : E) : R.criterion F (-y) ≤ R.criterion F w := by
    rw [← R.criterion_eq hb, ← R.criterion_eq hb,neg_neg]
    exact hm (1,-w) rfl
  exact ⟨-y,hh,R.criterion_precision hb F hh⟩

theorem calibrated_precision (hb : R.Blind) (h : Benchmark D A K F) (ha : Includes A D) :
    ∃ u, (∀ w, R.criterion F u ≤ R.criterion F w) ∧
      ((R.criterion F u = 0 ∧ risks (R.Adaptive A) (target E) = ∅) ∨
       (0 < R.criterion F u ∧
        IsLeast (risks (R.Adaptive A) (target E)) (1 / R.criterion F u) ∧
        1 / R.criterion F u ∈ risks (Draw (R.Paired D)) (target E))) := by
  obtain ⟨⟨x,y⟩,hx,hm,he⟩ := R.calibration h ha (target E) target_nonzero
  change x = 1 at hx
  subst x
  refine ⟨-y,fun w => ?_,?_⟩
  · rw [← R.criterion_eq hb, ← R.criterion_eq hb, neg_neg]
    exact hm (1,-w) rfl
  · rw [← R.criterion_eq hb,neg_neg]
    exact he

end Reference
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
