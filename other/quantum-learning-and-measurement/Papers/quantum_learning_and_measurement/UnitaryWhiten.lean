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

public import Papers.quantum_learning_and_measurement.UnitaryFrame

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rank reduction without inverting a singular covariance matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


variable {p r h m d : ℕ} {n : Type} [Fintype n] {A : Option (Fin p) → Matrix n n ℂ}
    {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
    {ρ : Matrix n n ℂ} {L : Matrix (Fin h) (Option (Fin p)) ℂ}

theorem frame_remainder {O : Matrix (Fin h) (Fin r) ℝ} (ho : Oᵀ * O = 1) :
    (1 - O*Oᵀ).PosSemidef := by
  let H := 1 - O * Oᵀ
  have hs : Hᵀ = H := by simp [H]
  have hi : H*H = H := by
    unfold H
    rw [sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,
      Matrix.mul_assoc O Oᵀ,← Matrix.mul_assoc Oᵀ O Oᵀ,ho,Matrix.one_mul]
    abel
  have hp := Matrix.posSemidef_conjTranspose_mul_self H
  have he : Hᴴ = H := by simpa using hs
  rwa [he,hi] at hp

/-- A whitening map with exactly rank many rows. Restoring the estimates
with B preserves every response, losing no information to null modes. -/
theorem canonical_reduction {C : Matrix (Fin h) (Fin h) ℝ}
    {Y : Matrix (Fin h) (Fin p) ℝ} (hv : Cᵀ * C = V) (hg : V * Y = G)
    (hr : G.rank = r) :
    ∃ (R : Matrix (Fin r) (Fin h) ℝ) (B : Matrix (Fin h) (Fin r) ℝ),
      R * V * Rᵀ = 1 ∧ B = V * Rᵀ ∧ B * (R * G) = G ∧ (V - B * Bᵀ).PosSemidef := by
  let T := C * Y
  have ht : Cᵀ * T = G := by unfold T; rw [← Matrix.mul_assoc,hv,hg]
  have ht' : Tᵀ * T = Yᵀ * G := by
    rw [show Tᵀ = Yᵀ * Cᵀ by simp [T],Matrix.mul_assoc,ht]
  have hrt : T.rank = r := by
    rw [← hr]
    apply le_antisymm
    · rw [← Matrix.rank_transpose_mul_self,ht']
      exact Matrix.rank_mul_le_right _ _
    rw [← ht]
    exact Matrix.rank_mul_le_right _ _
  obtain ⟨Z,ho,hi⟩ := orthogonal_frame T hrt
  let O := T * Z
  let R := (Y * Z)ᵀ
  have hx : R * Cᵀ = Oᵀ := by simp [R,O,T,Matrix.mul_assoc]
  have hx' : C * Rᵀ = O := by simp [R,O,T,Matrix.mul_assoc]
  refine ⟨R,Cᵀ * O,?_,?_,?_,?_⟩
  · rw [← hv,← Matrix.mul_assoc,hx,Matrix.mul_assoc,hx']
    exact ho
  · rw [← hv,Matrix.mul_assoc,hx']
  · rw [← ht,← Matrix.mul_assoc R,hx,Matrix.mul_assoc Cᵀ O,
        ← Matrix.mul_assoc O Oᵀ,show O * Oᵀ * T = T from hi]
  · have hh := (frame_remainder ho).conjTranspose_mul_mul_same C
    simpa [O,← hv,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc] using hh

theorem reduction {C : Matrix (Fin h) (Fin h) ℝ}
    {Y : Matrix (Fin h) (Fin p) ℝ} (hv : Cᵀ * C = V) (hg : V * Y = G)
    (hr : G.rank = r) :
    ∃ (R : Matrix (Fin r) (Fin h) ℝ) (B : Matrix (Fin h) (Fin r) ℝ),
      R * V * Rᵀ = 1 ∧ B * (R * G) = G ∧ (V - B * Bᵀ).PosSemidef := by
  obtain ⟨R,B,ht,_,hi,hb⟩ := canonical_reduction hv hg hr
  exact ⟨R,B,ht,hi,hb⟩

theorem Feasible.reduction (hf : Feasible m A G V ρ L) (hr : G.rank = r) :
    ∃ (R : Matrix (Fin r) (Fin h) ℝ) (B : Matrix (Fin h) (Fin r) ℝ),
      R * V * Rᵀ = 1 ∧ B * (R * G) = G ∧ (V - B * Bᵀ).PosSemidef := by
  obtain ⟨Y,hy⟩ := hf.within
  have hv : 0 ≤ V := Matrix.nonneg_iff_posSemidef.mpr hf.cov_positive
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have he : (CFC.sqrt V)ᵀ = CFC.sqrt V := by simpa using hh
  apply Phase.UnitaryMemory.reduction (C := CFC.sqrt V) _ hy hr
  rw [he,CFC.sqrt_mul_sqrt_self _ hv]

theorem Feasible.canonical (hf : Feasible m A G V ρ L) (hr : G.rank = r) :
    ∃ (R : Matrix (Fin r) (Fin h) ℝ),
      R * V * Rᵀ = 1 ∧ V * Rᵀ * (R * G) = G := by
  obtain ⟨Y,hy⟩ := hf.within
  have hv : 0 ≤ V := Matrix.nonneg_iff_posSemidef.mpr hf.cov_positive
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have he : (CFC.sqrt V)ᵀ = CFC.sqrt V := by simpa using hh
  have hs : (CFC.sqrt V)ᵀ * CFC.sqrt V = V := by rw [he,CFC.sqrt_mul_sqrt_self _ hv]
  obtain ⟨R,B,hrb,hb,hg,_⟩ := canonical_reduction hs hy hr
  exact ⟨R,hrb,hb ▸ hg⟩

end Phase.UnitaryMemory




end

end Papers.quantum_learning_and_measurement
