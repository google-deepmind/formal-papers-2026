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

public import Papers.quantum_learning_and_measurement.StopBridgeNoisePaths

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

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

variable {Q : Mat (D × D) → Y → ℝ}

/-- `pathAmplitude` is given by `∑ s, K y s * productKet (N y) V s`. -/
def pathAmplitude (K : ∀ y, Slots (N y) D → ℂ) (V : Mat D) (y : Y) :=
  ∑ s, K y s * productKet (N y) V s

/-- `pathLaw` in the companion construction. -/
def pathLaw (K : ∀ y, Slots (N y) D → ℂ) (C : Mat (D × D)) (y : Y) :=
  let J : Matrix Unit (Slots (N y) D) ℂ := fun _ s => K y s
  rp (Jᴴ * J) (copies (N y) C)

variable (K : ∀ y, Slots (N y) D → ℂ)

omit [DecidableEq D] [Fintype Y] in
theorem path_pure (V : Mat D) :
    pathLaw K (choiOp V) = squareLaw (pathAmplitude K V) := by
  funext y
  let J : Matrix Unit (Slots (N y) D) ℂ := fun _ s => K y s
  have he := law_row (K:=fun _ : Unit => J) (H:=fun _ => Jᴴ * J) (fun _ => rfl) V ()
  rw [Fintype.sum_unique] at he
  exact he

omit [Fintype Y] in
omit [DecidableEq D] in
theorem path_minor (V : Mat D) (hv : choiOp V ≤ C) (y : Y) :
    ‖pathAmplitude K V y‖^2 ≤ pathLaw K C y := by
  classical
  let J : Matrix Unit (Slots (N y) D) ℂ := fun _ s => K y s
  have hh := rp_nonneg (posSemidef_conjTranspose_mul_self J)
    (Matrix.le_iff.mp (copies_mono hv (N y)))
  rw [rp,Matrix.mul_sub,trace_sub,Complex.sub_re] at hh
  change squareLaw (pathAmplitude K V) y ≤ _
  rw [← path_pure]
  exact sub_nonneg.mp hh

theorem graph (ht : ∀ C, Channel C → ∑ y, pathLaw K C y = 1)
    (hr : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) : Process (pathAmplitude K) N (pathLaw K) T := by
  refine ⟨fun y => ⟨K y, fun _ => rfl⟩,fun C hC => ⟨?_,ht C hC⟩,
    fun V _ => path_pure K V,fun _ _ V hv => path_minor K V hv,hr⟩
  intro y
  have h0 : choiOp (0:Mat D) ≤ C := by
    rw [show choiOp (0:Mat D) = 0 by
      ext
      simp [choiOp,choiKet,vecMulVec_apply]]
    exact hC.1.nonneg
  exact (sq_nonneg _).trans (path_minor K _ h0 y)

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
