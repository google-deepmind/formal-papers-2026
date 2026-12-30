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

public import Papers.quantum_learning_and_measurement.StopBridgeArcInterpolate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}
open Polynomial
variable {P : Polynomial ℂ}
variable {i j : ℕ} {ρ : ℝ}

variable {K : Y → Matrix I (Slots n D) ℂ}

theorem degree_inner (ht : JointTester H) (hK : ∀ y, H y = (K y)ᴴ * K y) (i : D) :
    AtMost (innerValue (row K 1) (fault K shift) i) n := by
  have h := (expansion_rows K).path (normalized_rows ht hK)
  exact AtMost.sum (path h i) (fun y => conj (row K 1 y))

theorem bound_inner (hK : ∀ y, H y = (K y)ᴴ * K y) (i : D) (z : ℂ) :
    ‖innerValue (row K 1) (fault K shift) i z‖ ≤
      affinity (law H 1) (law H (gate (shift i) z)) := by
  refine (affinity_inner _ _ _ _).trans ?_
  have hh := grouped (squareLaw (row K 1)) (altLaw (fault K shift) i z)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  simpa only [funext (law_row hK (1:Mat D)),funext (law_row hK (gate (shift i) z)),
    squareLaw,altLaw,fault] using hh

theorem joint (ht : JointTester H) (hs : covered H ε ρ) (hd : 2 ≤ Fintype.card D)
    (he : 0 ≤ ε) (he' : ε < 1) (hr : 0 ≤ ρ) :
    1 ≤ ρ * (2*π*exp 1/width ε)^n := by
  obtain ⟨K,hK⟩ := decompose ht
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  refine interpolate_one (degree_inner ht hK i)
    ((joint_record ht hK shift_balanced).inner_anchor i) he he' hr ?_
  exact fun z hz h => (bound_inner hK i z).trans (hs _ (shift_qualifies hd i hz h))

theorem budget (ht : JointTester H) (hs : covered H ε ρ) (hd : 2 ≤ Fintype.card D)
    (he : 1 / 2 < ε) (he' : ε < 1) (hr : 0 < ρ) :
    log (1/ρ) ≤ 30 * rate ε * n := by
  have hh := joint ht hs hd (by linarith) he' hr.le
  have h := log_nonneg hh
  have hp := width_pos he'
  rw [log_mul hr.ne' (by positivity),log_pow] at h
  rw [one_div,log_inv]
  have hc := (interpolation_le hp).trans (scale_bound he he')
  linarith only [h,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)]

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
