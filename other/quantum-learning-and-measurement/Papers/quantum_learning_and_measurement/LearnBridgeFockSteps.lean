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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adjacent-sector maps and their commutation identities
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

/-- `up` is given by `(layer E n).create`. -/
def up (n : ℕ) : E →L[ℂ] Grade E n →L[ℂ] Grade E (n+1) :=
  (layer E n).create

/-- `down` is given by `(up n f).adjoint`. -/
def down (n : ℕ) (f : E) := (up n f).adjoint

theorem up_bound (f : E) (n : ℕ) : ‖up n f‖ ≤ √(n+1:ℝ)*‖f‖ :=
  (layer E n).create_bound f

theorem down_comm (f g : E) (n : ℕ) (v : Grade E (n + 2)) :
    down n f (down (n+1) g v) = down n g (down (n+1) f v) :=
  (layer E n).commute_annihilation f g v

theorem down_up (f g : E) (n : ℕ) (v : Grade E (n + 1)) :
    down (n+1) f (up (n+1) g v) =
      inner ℂ f g • v + up n g (down n f v) :=
  (layer E n).commute_mixed f g v

theorem down_ground (f g : E) (v : Grade E 0) :
    down 0 f (up 0 g v) = inner ℂ f g • v :=
  Sector.commute_ground f g v

/-- `entry` is given by `(ContinuousLinearMap.compL ℂ (Space E) (Grade E (n+1)) (Space E) (put
(n+1))).comp (((ContinuousLinearMap.compL ℂ (Space E) (Grade E n) (Grade E (n+1))).flip (put
n).adjoint).comp (up n))`. -/
def entry (n : ℕ) : E →L[ℂ] Op (Space E) :=
  (ContinuousLinearMap.compL ℂ (Space E) (Grade E (n+1)) (Space E) (put (n+1))).comp
    (((ContinuousLinearMap.compL ℂ (Space E) (Grade E n) (Grade E (n+1))).flip
      (put n).adjoint).comp (up n))

theorem entry_apply (f : E) (n : ℕ) (u : Space E) :
    entry n f u = put (n+1) (up n f (u n)) := by
  change put (n+1) (up n f ((put n).adjoint u)) = _
  rw [adjoint_put]

theorem adjoint_entry (f : E) (n : ℕ) (u : Space E) :
    (entry n f).adjoint u = put n (down n f (u (n+1))) := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,entry_apply,put_inner,
    ← inner_conj_symm _ (put n _),put_inner,inner_conj_symm,down,
    ContinuousLinearMap.adjoint_inner_right]


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
