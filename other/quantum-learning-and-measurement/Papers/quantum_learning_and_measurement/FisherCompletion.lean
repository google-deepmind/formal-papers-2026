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

public import Papers.quantum_learning_and_measurement.FisherProgram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attained dual completion for the one-copy program

The real linear space of program blocks contains the identity. Positive
trace extension therefore gives a matrix certificate at the measurement
supremum itself. The fixed second diagonal is X and the symmetric part of
the off-diagonal recovers the given derivative.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} {X D F K L Y A Z B : Mat n}
  {T : Mat (n ⊕ n)} {j : ℝ}

/-- Feasibility subspace before normalization and positivity. -/
def firstSpace (V : Submodule ℝ (Mat n)) : Submodule ℝ (Mat (n ⊕ n)) where
  carrier := {T | T.toBlocks₁₁ ∈ flatTests V ∧ T.toBlocks₁₂ = T.toBlocks₂₁}
  zero_mem' := ⟨(flatTests V).zero_mem,rfl⟩
  add_mem' := by
    intro S T hS hT
    exact ⟨(flatTests V).add_mem hS.1 hT.1, congrArg₂ (· + ·) hS.2 hT.2⟩
  smul_mem' := by
    intro c T hT
    exact ⟨(flatTests V).smul_mem c hT.1,congrArg (c • ·) hT.2⟩

lemma firstSpace_iff : fromBlocks F K L Y ∈ firstSpace V ↔ F ∈ flatTests V ∧ K = L := Iff.rfl

lemma firstSpace_one (hv : traceless V) : (1 : Mat (n ⊕ n)) ∈ firstSpace V := by
  rw [← fromBlocks_one, firstSpace_iff]
  exact ⟨flatTests_one hv,rfl⟩

lemma firstSpace_adj (ht : T ∈ firstSpace V) : Tᴴ ∈ firstSpace V := by
  obtain ⟨F,K,L,Y,rfl⟩ := choose_blocks T
  obtain ⟨hf,rfl⟩ := firstSpace_iff.mp ht
  rw [fromBlocks_conjTranspose, firstSpace_iff]
  exact ⟨flatTests_adj hf,rfl⟩

/-- `firstCost` is given by `fromBlocks (j • (1 : Mat n)) (-D) (-D) X`. -/
def firstCost (X D : Mat n) (j : ℝ) : Mat (n ⊕ n) :=
  fromBlocks (j • (1 : Mat n)) (-D) (-D) X

omit [Fintype n] in
lemma firstCost_hermitian (hx : X.IsHermitian) (hd : D.IsHermitian) :
    (firstCost X D j).IsHermitian := by
  rw [Matrix.IsHermitian, firstCost, fromBlocks_conjTranspose, conjTranspose_smul,
    star_trivial, conjTranspose_one, conjTranspose_neg, hd.eq, hx.eq]

omit [DecidableEq n] in
lemma rp_left_neg (A B : Mat n) : rp (-A) B = -rp A B := by
  simp [rp]

lemma firstCost_eval (F K Y X D : Mat n) (j : ℝ) :
    rp (firstCost X D j) (fromBlocks F K K Y) =
      F.trace.re * j - firstObjective X D K Y := by
  rw [firstCost, rp_blocks, rp_comm _ F, rp_smul, rp_one, rp_left_neg, firstObjective]
  ring

lemma completion_value
    (h : ∀ T ∈ firstSpace V, rp (fromBlocks A Z L B) T = rp (firstCost X D j) T)
    (hf : tester V F) : rp F A = j := by
  have ht : fromBlocks F (0 : Mat n) (0 : Mat n) (0 : Mat n) ∈ firstSpace V :=
    ⟨flat_of_tester hf,rfl⟩
  have he := h _ ht
  rw [rp_blocks, firstCost_eval, firstObjective, hf.trace, Complex.one_re, rp_comm A F] at he
  simpa using he

lemma completion_bottom
    (h : ∀ T ∈ firstSpace V, rp (fromBlocks A Z L B) T = rp (firstCost X D j) T) :
    B = X := by
  apply rp_ext
  intro Y
  have ht : fromBlocks (0 : Mat n) (0 : Mat n) (0 : Mat n) Y ∈ firstSpace V :=
    ⟨(flatTests V).zero_mem,rfl⟩
  have he := h _ ht
  rw [firstCost, rp_blocks, rp_blocks] at he
  simpa using he

lemma completion_symmetric
    (h : ∀ T ∈ firstSpace V, rp (fromBlocks A Z L B) T = rp (firstCost X D j) T) :
    Z + L = (-2 : ℝ) • D := by
  apply rp_ext
  intro K
  have ht : fromBlocks (0 : Mat n) K K (0 : Mat n) ∈ firstSpace V :=
    ⟨(flatTests V).zero_mem,rfl⟩
  have he := h _ ht
  rw [rp_blocks, firstCost, rp_blocks, rp_left_neg, rp_zero, rp_zero, rp_zero, rp_zero] at he
  rw [rp_comm, rp_add, rp_comm ((-2 : ℝ) • D) K, rp_smul, rp_comm K Z, rp_comm K L, rp_comm K D]
  linarith only [he]

variable [Nonempty n] [Fintype k] {U : Matrix n k ℂ}

theorem firstCost_positive (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (ht : T ∈ firstSpace V) (hp : T.PosSemidef) :
    0 ≤ rp (firstCost X D (jOne V X D)) T := by
  obtain ⟨F,K,L,Y,rfl⟩ := choose_blocks T
  obtain ⟨hf,rfl⟩ := firstSpace_iff.mp ht
  rw [firstCost_eval]
  exact sub_nonneg.mpr (scaled_program_bound hv hX had hf hp)

/-- An attained certificate, even if no tester attains the information supremum. -/
theorem first_completion (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    ∃ A Z : Mat n, (fromBlocks A Z Zᴴ X).PosSemidef ∧ Z + Zᴴ = (-2 : ℝ) • D ∧
      ∀ F, tester V F → rp F A = jOne V X D := by
  let C := firstCost X D (jOne V X D)
  have hc : C.IsHermitian := by
    obtain ⟨W,hD⟩ := had
    exact firstCost_hermitian (hX.symm ▸ (posSemidef_self_mul_conjTranspose U).isHermitian)
      (hD.symm ▸ gram_derivative_hermitian U W)
  have hpos : ∀ T ∈ firstSpace V, (T + Tᴴ).PosSemidef → 0 ≤ rp C T := by
    intro T ht hp
    have h := firstCost_positive hv hX had ((firstSpace V).add_mem ht (firstSpace_adj ht)) hp
    change 0 ≤ rp C (T + Tᴴ) at h
    rw [rp_add, rp_conj hc] at h
    linarith only [h]
  obtain ⟨R,hR,he⟩ := positive_trace_representation (firstSpace V)
    (firstSpace_one hv) (pairMap C) hpos
  change ∀ T ∈ firstSpace V, rp R T = rp (firstCost X D (jOne V X D)) T at he
  obtain ⟨A,Z,L,B,rfl⟩ := choose_blocks R
  have hL := psd_corner_adj hR
  have hB := completion_bottom he
  subst L B
  exact ⟨A,Z,hR,completion_symmetric he,fun _ hf => completion_value he hf⟩


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
