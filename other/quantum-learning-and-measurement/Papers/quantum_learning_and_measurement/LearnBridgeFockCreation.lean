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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockSector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Creation as the compression of a tensor insertion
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

namespace Sector
variable (S : Sector E n)

/-- `compressed` is given by `S.span.orthogonalProjectionOnto (S.block x)`. -/
def compressed (x : E) := S.span.orthogonalProjectionOnto (S.block x)

theorem compressed_val (x : E) : (S.compressed x).val = S.block x := by
  exact congrArg Subtype.val (S.span.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨S.block x,S.block_mem x⟩)

theorem compressed_kernel (x y : E) :
    inner ℂ (S.compressed x) (S.compressed y) = (inner ℂ x y)^(n+1) := by
  rw [S.span.coe_inner,compressed_val,compressed_val,block,block,atom_inner,S.kernel,pow_succ']

theorem compressed_smooth (x f : E) :
    DifferentiableAt ℂ (fun t : ℂ => S.compressed (x + t • f)) 0 := by
  have h : DifferentiableAt ℂ (fun t : ℂ => x + t • f) 0 := by fun_prop
  have h₁ := (pairL (E := E) (H := S.Space)).differentiableAt.comp 0 h
  exact S.span.orthogonalProjectionOnto.differentiableAt.comp 0 (h₁.clm_apply (S.smooth x f))

/-- `higher` in creation as the compression of a tensor insertion. -/
def higher : Sector E (n+1) where
  Space := S.span
  power := S.compressed
  kernel := S.compressed_kernel
  detects u v h := S.block_detects u v (fun x => by
    rw [← S.compressed_val x,← S.span.coe_inner,← S.span.coe_inner]
    exact h x)
  smooth := S.compressed_smooth

/-- `create` is given by `(√(n+1:ℝ) : ℂ) • ((ContinuousLinearMap.compL ℂ S.Space (Joint E S.Space)
S.span S.span.orthogonalProjectionOnto).comp pairL)`. -/
def create : E →L[ℂ] S.Space →L[ℂ] S.higher.Space :=
  (√(n+1:ℝ) : ℂ) • ((ContinuousLinearMap.compL ℂ S.Space (Joint E S.Space) S.span
    S.span.orthogonalProjectionOnto).comp pairL)

theorem create_apply (f : E) (v : S.Space) :
    S.create f v = (√(n+1:ℝ) : ℂ) • S.span.orthogonalProjectionOnto (atom f v) := rfl

theorem create_bound (f : E) : ‖S.create f‖ ≤ √(n+1:ℝ) * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(√(n+1:ℝ) : ℂ) • S.span.orthogonalProjectionOnto (atom f v)‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (S.span.norm_orthogonalProjectionOnto_apply_le _)
    (Real.sqrt_nonneg _)).trans_eq (by rw [atom_norm,mul_assoc])

theorem create_inner (f x : E) (v : S.Space) :
    inner ℂ (S.higher.power x) (S.create f v) =
      (√(n+1:ℝ) : ℂ) * (inner ℂ x f * inner ℂ (S.power x) v) := by
  change inner ℂ (S.compressed x) ((√(n+1:ℝ) : ℂ) • S.span.orthogonalProjectionOnto (atom f v)) = _
  refine (inner_smul_right (S.compressed x) (S.span.orthogonalProjectionOnto (atom f v))
    (√(n+1:ℝ) : ℂ)).trans ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    compressed_val,block,atom_inner]


end Sector
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
