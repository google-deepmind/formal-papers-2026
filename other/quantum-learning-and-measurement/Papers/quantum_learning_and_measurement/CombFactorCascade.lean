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

public import Papers.quantum_learning_and_measurement.CombFactorRadial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Free isometries and sequential composition within a turn

The reference input to the second operation is the reference output of
the first. Each physical step can use its own finite exposure schedule.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {A B E : Type} [Fintype A] [Fintype B]

variable {C : Type} [Fintype C] [DecidableEq A] [DecidableEq B]

/-- `Update.free` is given by `⟨fun _ => M, M, fun _ => 0⟩`. -/
def Update.free (M : Matrix B A ℂ) : Update A B := ⟨fun _ => M, M, fun _ => 0⟩

/-- `Update.thenDo` in free isometries and sequential composition within a turn. -/
def Update.thenDo (u : Update A B) (v : Update B C) : Update A C where
  active z := v.active z * u.active z
  rest := v.rest * u.rest
  charge x := u.charge x + v.charge (act u.rest x)

omit [Fintype C] [DecidableEq A] [DecidableEq B] in
theorem act_mul (N : Matrix C B ℂ) (M : Matrix B A ℂ) (x : Ket A) :
    act (N * M) x = act N (act M x) := by
  simp only [act, ← Matrix.mulVec_mulVec, WithLp.ofLp_toLp]

omit [Fintype A] in
theorem Isometric.compose {N : Matrix C B ℂ} {M : Matrix B A ℂ}
    (hn : Isometric N) (hm : Isometric M) : Isometric (N * M) := by
  rw [Isometric, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Nᴴ, hn,
    Matrix.one_mul, hm]

omit [DecidableEq B] in
theorem Update.free_valid {M : Matrix B A ℂ} (h : Isometric M) :
    (Update.free M).Valid := by
  refine ⟨fun _ _ => Regular.const _, fun _ _ => tendsto_const_nhds, fun _ => h, h, ?_⟩
  intro x r y _
  have he : ∀ v : Ket A, ‖act M v‖^2 = ‖v‖^2 := fun v => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), act_isometric h, inner_self_eq_norm_sq]
  have hs : act M x - act M r = act M (x-r) := by
    rw [act, act, act, WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]
  simp only [Update.free, potential, hs, he, add_zero, le_refl]

theorem Update.Valid.thenDo {u : Update A B} {v : Update B C} (hu : u.Valid)
    (hv : v.Valid) : (u.thenDo v).Valid := by
  have h (i : C) (j : A) : Radial (fun z => (u.thenDo v).active z i j) ((u.thenDo v).rest i j) := by
    simp only [Update.thenDo, Matrix.mul_apply]
    exact Radial.sum univ (f := fun k z => v.active z i k * u.active z k j)
      (fun k => (Radial.mul ⟨hv.regular _ _, hv.radial _ _⟩ ⟨hu.regular _ _, hu.radial _ _⟩))
  refine ⟨fun i j => (h i j).regular, fun i j => (h i j).limit,
    fun x => (hv.isometry x).compose (hu.isometry x), hv.reference.compose hu.reference, ?_⟩
  intro x r y hy
  simp only [Update.thenDo, act_mul, ← add_assoc]
  exact (hv.estimate _ _ _ hy).trans (add_le_add_left (hu.estimate _ _ _ hy) _)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
