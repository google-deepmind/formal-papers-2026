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

public import Papers.quantum_learning_and_measurement.StopBridgeSine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace SideExample
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `one` has type `Layout E` in the companion construction. -/
def one (a : E →L[ℝ] ℝ) : Layout E :=
  Layout.fixed 1 (by decide) (fun _ => PhaseGate.gate a) .done

theorem one_value [FiniteDimensional ℝ E] (a : E →L[ℝ] ℝ) (v : E) :
    (one a).value v = (a v)^2 := by
  simp [one,Layout.fixed_value,Layout.value,PhaseGate.width,sq_abs]

/-- `phase` is given by `s • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ`. -/
def phase (s : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  s • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

/-- `meter` is given by `Sine.reference (√c • ContinuousLinearMap.snd ℝ ℝ ℝ)`. -/
def meter (c : ℝ) : Reference (ℝ × ℝ) Bool :=
  Sine.reference (√c • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem blind (c : ℝ) : (meter c).Blind := Sine.blind (by simp)

theorem measured {c : ℝ} (hc : 0 ≤ c) (v : ℝ × ℝ) : (meter c).info v = c * v.2 ^ 2 := by
  rw [meter,Sine.info]
  change (√c * v.2) ^ 2 = _
  rw [mul_pow,Real.sq_sqrt hc]

theorem objective (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (v : ℝ × ℝ) :
    (meter c).info v + (one (phase s)).value v = c * v.2 ^ 2 + (s*v.1 + v.2)^2 := by
  rw [measured hc,one_value]
  rfl

theorem vertex (s : ℝ) {c : ℝ} (hc : 0 ≤ c) {v : ℝ × ℝ}
    (hv : Reference.target ℝ v = 1) :
    (meter c).info v + (one (phase s)).value v =
      s^2*c/(1+c) + (1+c)*(v.2 + s/(1+c))^2 := by
  change v.1 = 1 at hv
  rw [objective s hc,hv]
  have hd : 0 < 1 + c := by positivity
  field_simp
  ring

theorem bound (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (v : ℝ × ℝ) (hv : Reference.target ℝ v = 1) :
    s^2*c/(1+c) ≤ (meter c).info v + (one (phase s)).value v := by
  rw [vertex s hc hv]
  exact le_add_of_nonneg_right (by positivity)

theorem equal (s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (meter c).info (1,-(s/(1+c))) + (one (phase s)).value (1,-(s/(1+c))) =
      s^2*c/(1+c) := by
  rw [vertex s hc (show Reference.target ℝ (1,-(s/(1+c))) = 1 from rfl)]
  simp

theorem precision (s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    unitPrecision (Reference.target ℝ) (fun v => (meter c).info v + (one (phase s)).value v) =
      s^2*c/(1+c) := by
  refine Eq.trans (precision_at (v := (1,-(s/(1+c)))) rfl ?_) (equal s hc)
  exact fun v hv => (equal s hc).trans_le (bound s hc v hv)

theorem exact_risk (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (hp : 0 < s ^ 2 * c / (1 + c)) :
    IsLeast (risks ((meter c).Adaptive (one (phase s)).all) (Reference.target ℝ))
      (1 / (s^2*c/(1+c))) := by
  have h := (meter c).stopping (one (phase s))
  have he := equal s hc
  rw [← he]
  exact (h.optimal (show Reference.target ℝ (1,-(s/(1+c))) = 1 from rfl)
    (hp.trans_eq he.symm) (fun v hv => he.trans_le (bound s hc v hv))).1

theorem zero_case (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (hz : s ^ 2 * c / (1 + c) = 0) :
    risks ((meter c).Adaptive (one (phase s)).all) (Reference.target ℝ) = ∅ :=
  ((meter c).stopping (one (phase s))).impossible (v := (1,-(s/(1+c)))) rfl
    ((equal s hc).trans hz)

/-- `unrelated` is given by `s • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + (ContinuousLinearMap.fst ℝ
ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))`. -/
def unrelated (s : ℝ) : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
  s • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- `side` is given by `Sine.reference ((√c • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
(ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))`. -/
def side (c : ℝ) : Reference (ℝ × (ℝ × ℝ)) Bool :=
  Sine.reference ((√c • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem unrelated_zero (s c : ℝ) :
    risks ((side c).Adaptive (one (unrelated s)).all) (Reference.target (ℝ × ℝ)) = ∅ := by
  refine ((side c).stopping (one (unrelated s))).impossible (v := (1,-s,0)) rfl ?_
  rw [side,Sine.info,one_value]
  change (√c * 0)^2 + (s*1 + -s)^2 = 0
  ring

end SideExample
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
