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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranchIsometry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dilation of a finite instrument followed by different continuation controls
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {l r b : ℝ} {ι : Type} [Fintype ι] {R U : ι → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
variable [CompleteSpace H]
  [CompleteSpace G]

namespace Dilation

variable (S : Bath H 1) (A : ι → H →L[ℂ] G) (w : ι → ℝ) (D : ι → Dilation G)
  (hw : ∀ i, 0 ≤ w i) (hA : ∑ i, w i • effect (A i) = (1 : Op H))

/-- `combine` in dilation of a finite instrument followed by different continuation controls. -/
def combine (b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hA : ∑ i, w i • effect (A i) = (1 : Op H)) : Dilation H where
  R := Stack (fun i => (D i).R)
  G := Stack (fun i => (D i).G)
  embed := retain A w D hw hA
  system := splice (retain A w D hw hA) S b (fun i => (D i).system)
  accept := branches (fun i => (D i).accept)
  small := branches_small (fun i => (D i).small)

include hw hA in
theorem combine_run (M : Bath E a) (hl : l ≤ b) (hr : b ≤ r) (v : Joint E H) :
    (combine S A w D b hw hA).run M l r v =
      ∑ i, w i * (D i).run M b r (send (A i) (outgoing M S l b v)) := by
  unfold run outgoing combine
  dsimp only
  rw [mass_split]
  refine sum_congr rfl fun i _ => ?_
  rw [splice_run M _ _ _ _ hl hr,retained_input,map_smul,map_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (hw i)]


end Dilation
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
