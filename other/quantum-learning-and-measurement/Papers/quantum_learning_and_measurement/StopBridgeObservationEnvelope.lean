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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationTrace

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

/-- `Valid` is given by `M.PosSemidef ∧ ∀ C : Fin n → Mat (D × D), (∀ i, Channel (C i)) → (M *
tensor C).trace = 1`. -/
def Valid (M : Mat (Slots n D)) :=
  M.PosSemidef ∧ ∀ C : Fin n → Mat (D × D), (∀ i, Channel (C i)) →
    (M * tensor C).trace = 1

theorem singleton (hv : Valid M) : JointTester (fun _ : Unit => M) where
  positive _ := hv.1
  normalized C hc := by simpa using hv.2 C hc

theorem anchor (hv : Valid M) (hu : Uᴴ * U = 1) :
    probability n U M = 1 := by
  rw [probability_eq,rp]
  have h : (M * copies n (choiOp U)).trace = 1 :=
    hv.2 _ (fun _ => unitary_channel _ hu)
  rw [h,Complex.one_re]

theorem envelope (hv : Valid M) (ha : Balanced A r₀)
    (B : X → ℝ → ℝ) (hb : ∀ x t, ‖cross n (1 : Mat D) (gate (A x) (circle t)) M‖ ≤ B x t) :
    ∑ x, information (B x) ≤ ENNReal.ofReal ((r₀:ℝ)*n) := by
  have ht := singleton hv
  obtain ⟨R,hR⟩ := decompose ht
  have h₀ := joint_record ht hR ha
  rw [← h₀.fixed n (fun _ => rfl)]
  apply h₀.integrated
  intro x t
  refine Eq.trans_le ?_ (hb x t)
  have he : M = (R ())ᴴ * R () := hR ()
  rw [he,cross_eq]
  simp only [innerValue,Fintype.sum_prod_type,Fintype.sum_unique,fault,row,
    dotProduct,Pi.star_apply,Complex.star_def]

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
