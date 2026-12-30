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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewRatioBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}
open Prices Declared
variable {u : Prices.Tree} {a : Choices} {c : ℕ → Prices.Tree} {q : ℕ → ℝ}
  {p : Fin m → ℝ} {B : Multiset ℕ}

/-- `declaredCalls` is given by `(sInf (Records.costs V L R ε ξ) : ℕ)`. -/
def declaredCalls (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : ℝ :=
  (sInf (Records.costs V L R ε ξ) : ℕ)

/-- `stoppedCalls` is given by `(sInf (stopCosts V L R ε ξ) : ℕ)`. -/
def stoppedCalls (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : ℝ :=
  (sInf (stopCosts V L R ε ξ) : ℕ)

/-- `classicalCalls` is given by `(sInf (classicalStopCosts V L R ε ξ) : ℕ)`. -/
def classicalCalls (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ : ℝ) : ℝ :=
  (sInf (classicalStopCosts V L R ε ξ) : ℕ)

omit [Nonempty A] in
theorem declared_interval (hd : Records.Rates V L R ε ξ w) :
    declaredCalls V L R ε ξ ∈
    Set.Icc (lowerFactor ξ * w / ε^2) (upperFactor V ξ * w / ε^2) :=
  ⟨hd.lower.trans (Nat.cast_le.mpr hd.middle),(Nat.cast_le.mpr hd.finite).trans hd.upper⟩

omit [Nonempty A] in
theorem stopped_interval (hs : Rates V L R ε ξ w) :
    lowerFactor ξ * w / ε^2 ≤ classicalCalls V L R ε ξ ∧
      classicalCalls V L R ε ξ ≤ stoppedCalls V L R ε ξ ∧
      stoppedCalls V L R ε ξ ≤ ceilingFactor V ξ * w / ε^2 :=
  ⟨hs.lower,Nat.cast_le.mpr hs.middle,(Nat.cast_le.mpr hs.finite).trans hs.upper⟩

omit [Nonempty A] in
theorem cost_comparison {v : ℝ}
    (hd : Records.Rates V L R ε ξ w) (hs : Rates V L R ε ξ v)
    (hw : 0 < w) (hv : 0 < v) (he : 0 < ε) (hξ : ξ < 1 / 2) :
    0 < declaredCalls V L R ε ξ ∧
    lowerFactor ξ / upperFactor V ξ * (v / w) ≤
      classicalCalls V L R ε ξ / declaredCalls V L R ε ξ ∧
    classicalCalls V L R ε ξ / declaredCalls V L R ε ξ ≤
      stoppedCalls V L R ε ξ / declaredCalls V L R ε ξ ∧
    stoppedCalls V L R ε ξ / declaredCalls V L R ε ξ ≤
      ceilingFactor V ξ / lowerFactor ξ * (v / w) := by
  have hl := lower_positive hξ
  have hu := upper_positive V ξ
  have hc := ceiling_positive V ξ
  have d := declared_interval hd
  obtain ⟨hs₁,hs₂,hs₃⟩ := stopped_interval hs
  have hp : 0 < declaredCalls V L R ε ξ := lt_of_lt_of_le (by positivity) d.1
  have heq (x y : ℝ) (hy : 0 < y) :
      x/y*(v/w) = (x*v/ε^2)/(y*w/ε^2) := by field_simp
  refine ⟨hp,?_,div_le_div_of_nonneg_right hs₂ hp.le,?_⟩
  · rw [heq _ _ hu]
    exact (div_le_div_of_nonneg_left (by positivity) hp d.2).trans
      (div_le_div_of_nonneg_right hs₁ hp.le)
  rw [heq _ _ hl]
  exact (div_le_div_of_nonneg_right hs₃ hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) d.1)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
