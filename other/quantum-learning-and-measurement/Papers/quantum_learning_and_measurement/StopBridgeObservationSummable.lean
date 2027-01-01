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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationWhite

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

variable {Z : Type} {F : Z → Mat (Slots n D)}

namespace Discrete
variable (hF : Discrete F)
include hF

theorem traces [Nonempty D] :
    HasSum (fun y => (F y).trace.re) ((Fintype.card D:ℝ)^n) := by
  let a := (Fintype.card D : ℝ)
  have ha : a ≠ 0 := by unfold a; positivity
  let G := tensor (M:=n) (fun _ => a⁻¹ • (1 : Mat (D × D)))
  have hs : (∑' y, (F y * G).trace) = 1 := hF.normalized _ (fun _ => depolarizing D)
  have hh : HasSum (fun y => (F y * G).trace) 1 := by
    by_cases h : Summable (fun y => (F y * G).trace)
    · exact hs ▸ h.hasSum
    exact (zero_ne_one ((tsum_eq_zero_of_not_summable h).symm.trans hs)).elim
  have hv := (hh.mapL Complex.reCLM).mul_left (a^n)
  rw [Complex.reCLM_apply,Complex.one_re,mul_one] at hv
  refine hv.congr_fun fun y => ?_
  have he : G = (a⁻¹)^n • (1:Mat (Slots n D)) := copies_mixed D n
  rw [he,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Complex.reCLM_apply,
    Complex.smul_re,smul_eq_mul,← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ ha),one_mul]

theorem summable [Nonempty D] : Summable F :=
  Summable.of_norm_bounded hF.traces.summable (fun y => trace_bound (hF.positive y))

theorem valid [Nonempty D] : Valid (∑' y, F y) := by
  refine ⟨Matrix.nonneg_iff_posSemidef.mp (tsum_nonneg fun y => (hF.positive y).nonneg),?_⟩
  intro C hc
  let L : Mat (Slots n D) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (IsLinearMap.mk'
    (fun G : Mat (Slots n D) => (G * tensor C).trace) (by
      constructor <;> intros <;> simp [Matrix.add_mul]))
  exact ((hF.summable.hasSum.mapL L).tsum_eq).symm.trans (hF.normalized C hc)

end Discrete
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
