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

public import Papers.quantum_learning_and_measurement.LearnBridgeReadoutVector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A projective binary test on a finite diagonal system
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α] [DecidableEq α]

/-- Fields of `Setup` for A projective binary test on a finite diagonal system: `profile`,
`strength`, `nonneg`, `total`, `prepare`, `detect`, `prepared`, `detected`. -/
structure Setup (ι α : Type) [Fintype ι] [Fintype α] (G : ℝ) where
  /-- `Setup.profile` has type `α → Path ι`. -/
  profile : α → Path ι
  /-- `Setup.strength` has type `ι → ℝ`. -/
  strength : ι → ℝ
  /-- `Setup.nonneg` has type `∀ i, 0 ≤ strength i`. -/
  nonneg : ∀ i, 0 ≤ strength i
  /-- `Setup.total` has type `∑ i, strength i ≤ G`. -/
  total : ∑ i, strength i ≤ G
  /-- `Setup.prepare` has type `α → ℂ`. -/
  prepare : α → ℂ
  /-- `Setup.detect` has type `α → ℂ`. -/
  detect : α → ℂ
  /-- `Setup.prepared` has type `∑ i, ‖prepare i‖^2 = 1`. -/
  prepared : ∑ i, ‖prepare i‖^2 = 1
  /-- `Setup.detected` has type `∑ i, ‖detect i‖^2 = 1`. -/
  detected : ∑ i, ‖detect i‖^2 = 1

namespace Setup

variable (D : Setup ι α G) (P : Spectrum ι M)

/-- `receiver` in A projective binary test on a finite diagonal system. -/
def receiver : Receiver ι (Levels α) G where
  input := vector D.prepare
  initial := (vector_norm D.prepared).le
  observe := rankOne ℂ (vector D.detect) (vector D.detect)
  contraction := by rw [norm_rankOne,vector_norm D.detected,one_mul]
  field i t := diag fun a => (D.profile a).atLabel i t
  strong i := diag_strong (fun a => (D.profile a).atLabel i) (fun a => (D.profile a).strong i)
  hermitian i t := diag_symm _
  small i t := diag_small _ (fun a => (D.profile a).small i t)
  strength := D.strength
  nonneg := D.nonneg
  total := D.total

/-- `paths` in A projective binary test on a finite diagonal system. -/
def paths : D.receiver.Paths α where
  state a := D.prepare a • basis a
  path := D.profile
  input := expansion _
  eigen := by
    intro a i t
    change diag _ _ = _
    rw [map_smul,diag_basis,smul_comm]

/-- `weight` is given by `D.prepare a * conj (D.detect a)`. -/
def weight (a : α) := D.prepare a * conj (D.detect a)

theorem gram (a b : α) : D.paths.gram a b = conj (D.weight a) * D.weight b := by
  change inner ℂ (D.prepare a • basis a)
    (rankOne ℂ (vector D.detect) (vector D.detect) (D.prepare b • basis b)) = _
  rw [rankOne_apply,inner_smul_right,inner_smul_left,inner_smul_right,
    basis_left,basis_right,coordinate,coordinate]
  simp only [weight,map_mul,starRingEnd_self_apply]
  ring

/-- `vis` is given by `Complex.exp (-conj ((D.profile a).phase P D.strength) - (D.profile b).phase
P D.strength + inner ℂ ((D.profile a).shift P D.strength) ((D.profile b).shift P D.strength))`. -/
def vis (a b : α) :=
  Complex.exp (-conj ((D.profile a).phase P D.strength) - (D.profile b).phase P D.strength +
    inner ℂ ((D.profile a).shift P D.strength) ((D.profile b).shift P D.strength))

omit [DecidableEq α] in
theorem vis_eq (a b : α) : D.vis P a b =
    conj (Complex.exp (-(D.profile a).phase P D.strength)) *
    Complex.exp (-(D.profile b).phase P D.strength) *
    Complex.exp (inner ℂ ((D.profile a).shift P D.strength) ((D.profile b).shift P D.strength)) :=
        by
  rw [vis,sub_eq_add_neg,Complex.exp_add,Complex.exp_add,← Complex.exp_conj,map_neg]

theorem vis_exp (a b : α) :
    D.vis P a b = Complex.exp (D.receiver.exponent P (D.profile a) (D.profile b)) := by
  rw [Receiver.exponent_formula]
  rfl

omit [DecidableEq α] in
theorem vis_diag (a : α) : D.vis P a a = 1 := by
  classical
  rw [D.vis_exp,Receiver.exponent_diag,Complex.exp_zero]

theorem response :
    D.receiver.response P = ∑ a, ∑ b, conj (D.weight a) * D.weight b * D.vis P a b := by
  rw [D.paths.response]
  simp only [D.gram,D.vis_exp]
  rfl


end Setup
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
