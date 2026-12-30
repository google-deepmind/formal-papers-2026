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

public import Papers.quantum_learning_and_measurement.StopBridgeRecover

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Phase.Operations

/-- `Density` is given by `X.PosSemidef ∧ X.trace = 1`. -/
def Density (X : Mat A) := X.PosSemidef ∧ X.trace = 1

omit [DecidableEq A] in
theorem Density.product {X : Mat A} (hx : Density X) (n : ℕ) : Density (copies n X) := by
  refine ⟨?_,by rw [copies_trace,hx.2,one_pow]⟩
  obtain ⟨P,hp⟩ := positive_factor hx.1
  have he : copies n Pᴴ = (copies n P)ᴴ := by
    ext i j
    simp [copies,tensor]
  rw [hp,← copies_multiply,he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem Density.norm {X : Mat A} (hx : Density X) : traceNorm X = 1 := by
  rw [traceNorm,CFC.abs_of_nonneg X (Matrix.nonneg_iff_posSemidef.mpr hx.1),hx.2,Complex.one_re]

theorem Density.bound {X Y : Mat A} (hx : Density X) (hy : Density Y) (n : ℕ) :
    traceNorm (copies n X - copies n Y) / 2 ≤ 1 := by
  have h : traceNorm (copies n X - copies n Y) ≤
      traceNorm (copies n X) + traceNorm (copies n Y) := channelTraceNorm_sub _ _
  rw [(hx.product n).norm,(hy.product n).norm] at h
  linarith only [h]

omit [DecidableEq B] [DecidableEq ι] in
theorem Density.partial {X : Mat (B × ι)} (hx : Density X) : Density (omitEnv X) := by
  classical
  rw [← omission]
  exact ⟨channelMap_positive _ hx.1,(channelMap_trace channelOmit_complete _).trans hx.2⟩

omit [DecidableEq B] [Fintype B] [DecidableEq ι] in
theorem omit_copies (n : ℕ) (X : Mat (B × ι)) :
    copies n (omitEnv X) =
      omitEnv (route (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => B) (fun _ => ι)).symm
        (copies n X)) := by
  ext i j
  simp only [copies,tensor,route,Matrix.submatrix_apply,omitEnv_apply,Matrix.of_apply,
    Equiv.arrowProdEquivProdArrow_symm_apply]
  exact Fintype.prod_sum (fun k t => X (i k,t) (j k,t))

theorem discard_contract (n : ℕ) (X Y : Mat (B × ι)) :
    traceNorm (copies n (omitEnv X) - copies n (omitEnv Y)) ≤
      traceNorm (copies n X - copies n Y) := by
  rw [omit_copies,omit_copies,← omission,← omission]
  exact ((stable_channel channelOmit_complete).2 _ _).trans ((route_stable _).2 _ _)

theorem copies_single (X Y : Mat A) :
    ‖X - Y‖ ≤ traceNorm (copies 1 X - copies 1 Y) := by
  let e : A ≃ Tape 1 A := (Equiv.funUnique (Fin 1) A).symm
  have he (Z : Mat A) : route e (copies 1 Z) = Z := by
    ext i j
    simp only [route,Matrix.submatrix_apply,copies,tensor,Matrix.of_apply,Fintype.prod_unique]
    rfl
  have hb := (route_stable e).2 (copies 1 X) (copies 1 Y)
  rw [he,he] at hb
  exact (opnorm_le_trace _).trans hb

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
