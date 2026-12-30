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

public import Papers.quantum_learning_and_measurement.StopBridgeWordRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {K : Y → Matrix I (Slots n D) ℂ}

/-- `law` is given by `rp (H y) (copies n (choiOp V))`. -/
def law (H : Y → Mat (Slots n D)) (V : Mat D) (y : Y) :=
  rp (H y) (copies n (choiOp V))

/-- `row` is given by `(K u.1 *ᵥ productKet n V) u.2`. -/
def row (K : Y → Matrix I (Slots n D) ℂ) (V : Mat D) (u : Y × I) :=
  (K u.1 *ᵥ productKet n V) u.2

/-- `fault` is given by `row K (gate (A x) z) u`. -/
def fault (K : Y → Matrix I (Slots n D) ℂ) (A : X → D → ℕ) (x : X)
    (u : Y × I) (z : ℂ) := row K (gate (A x) z) u

theorem decompose (ht : JointTester H) :
    ∃ K : Y → Mat (Slots n D), ∀ y, H y = (K y)ᴴ * K y := by
  choose K hK using fun y => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ht.positive y).nonneg
  exact ⟨K,hK⟩

omit [DecidableEq D] [Fintype Y] in
theorem law_row (hK : ∀ y, H y = (K y)ᴴ * K y) (V : Mat D) (y : Y) :
    law H V y = ∑ i, ‖row K V (y,i)‖^2 := by
  rw [law,rp,hK,product_outer,trace_outer,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re,row]

theorem normalized (ht : JointTester H) (V : Mat D) (hv : Vᴴ * V = 1) :
    ∑ y, law H V y = 1 := by
  have he : ((∑ y, H y) * copies n (choiOp V)).trace = 1 :=
    ht.normalized _ (fun _ => unitary_channel _ hv)
  rw [Matrix.sum_mul, Matrix.trace_sum] at he
  simpa only [law,rp,Complex.re_sum,Complex.one_re] using congrArg Complex.re he

theorem normalized_rows (ht : JointTester H) (hK : ∀ y, H y = (K y)ᴴ * K y)
    (V : Mat D) (hv : Vᴴ * V = 1) :
    ∑ u, ‖row K V u‖^2 = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [law_row hK] using normalized ht V hv

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
