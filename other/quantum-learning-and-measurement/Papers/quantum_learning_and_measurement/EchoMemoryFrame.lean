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

public import Papers.quantum_learning_and_measurement.EchoMemoryRigidity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rank of the frame containing one input copy for each parameter and the nominal path
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a b ι : Type}

/-- The horizontal concatenation indexed by the nominal path and the active directions. -/
def pack (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) : Matrix b (Option ι × a) ℂ :=
  of fun x p => Option.elim p.1 P W x p.2

/-- `adjoinOne` is given by `of fun i j => match i,j with | none,none => 1 | some x,some y => G x
y | _,_ => 0`. -/
def adjoinOne (G : Mat ι) : Mat (Option ι) := of fun i j =>
  match i,j with
  | none,none => 1
  | some x,some y => G x y
  | _,_ => 0

variable [Fintype ι]

lemma adjoinOne_mul (G H : Mat ι) : adjoinOne G * adjoinOne H = adjoinOne (G*H) := by
  ext (i|i) (j|j) <;> simp [Matrix.mul_apply,Fintype.sum_option,adjoinOne]

omit [Fintype ι] in
lemma adjoinOne_one [DecidableEq ι] : adjoinOne (1 : Mat ι) = 1 := by
  ext (i|i) (j|j) <;> simp [adjoinOne,Matrix.one_apply]

variable [Fintype a] [Fintype b] [DecidableEq a]
  {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}

/-- Fields of `Frame` for rank of the frame containing one input copy for each parameter and the
nominal path: `isometry`, `centered`, `energy`, `full`. -/
structure Frame (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) : Prop where
  /-- `Frame.isometry` has type `Pᴴ * P = 1`. -/
  isometry : Pᴴ * P = 1
  /-- `Frame.centered` has type `∀ i, hs (W i) P = 0`. -/
  centered : ∀ i, hs (W i) P = 0
  /-- `Frame.energy` has type `frameEnergy W = (Fintype.card ι:ℂ) * Fintype.card a`. -/
  energy : frameEnergy W = (Fintype.card ι:ℂ) * Fintype.card a
  /-- `Frame.full` has type `(pack P W).rank = Fintype.card a * (Fintype.card ι + 1)`. -/
  full : (pack P W).rank = Fintype.card a * (Fintype.card ι + 1)

omit [Fintype ι] [Fintype a] in
lemma pack_gram (hp : Pᴴ * P = 1) (hz : ∀ i, (W i)ᴴ * P = 0)
    (hg : ∀ i j, (W i)ᴴ * W j = G i j • (1 : Mat a)) :
    (pack P W)ᴴ * pack P W = adjoinOne G ⊗ₖ (1 : Mat a) := by
  have hz' (i : ι) : Pᴴ * W i = 0 := by
    have h := congrArg Matrix.conjTranspose (hz i)
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using h
  ext ⟨i,x⟩ ⟨j,y⟩
  cases i <;> cases j
  · change (Pᴴ * P) x y = (1 : ℂ) * (1 : Mat a) x y
    rw [hp,one_mul]
  · change (Pᴴ * W _) x y = (0 : ℂ) * (1 : Mat a) x y
    rw [hz',Matrix.zero_apply,zero_mul]
  · change ((W _)ᴴ * P) x y = (0 : ℂ) * (1 : Mat a) x y
    rw [hz,Matrix.zero_apply,zero_mul]
  · rename_i i j
    change ((W i)ᴴ * W j) x y = G i j * (1 : Mat a) x y
    rw [hg,Matrix.smul_apply,smul_eq_mul]

/-- Positive definiteness of the directional Gram suffices. No conditioning
or distinct-eigenvalue hypothesis is required for the exact obstruction. -/
theorem Frame.of_gram (hp : Pᴴ * P = 1) (hz : ∀ i, (W i)ᴴ * P = 0)
    (hg : ∀ i j, (W i)ᴴ * W j = G i j • (1 : Mat a))
    (hpos : G.PosDef) (ht : G.trace = Fintype.card ι) : Frame P W := by
  classical
  refine ⟨hp,fun i => by rw [hs,hz,trace_zero],?_,?_⟩
  · simp only [frameEnergy,hs,hg,trace_smul,smul_eq_mul,trace_one,← Finset.sum_mul]
    rw [show ∑ i, G i i = (Fintype.card ι:ℂ) from ht]
  have he := pack_gram hp hz hg
  have hi : (pack P W)ᴴ * pack P W * (adjoinOne G⁻¹ ⊗ₖ (1 : Mat a)) = 1 := by
    rw [he,← mul_kronecker_mul,adjoinOne_mul,Matrix.mul_nonsing_inv G
      ((Matrix.isUnit_iff_isUnit_det G).mp hpos.isUnit),adjoinOne_one,Matrix.one_mul,
          one_kronecker_one]
  have h := Matrix.rank_mul_le_left ((pack P W)ᴴ * pack P W) (adjoinOne G⁻¹ ⊗ₖ (1 : Mat a))
  rw [hi,Matrix.rank_one,Matrix.rank_conjTranspose_mul_self] at h
  have h' := le_antisymm (Matrix.rank_le_card_width (pack P W)) h
  rwa [Fintype.card_prod,Fintype.card_option,mul_comm] at h'

lemma Frame.mass [Nonempty a] (h : Frame P W) : hs P P ≠ 0 := by
  rw [hs,h.isometry,trace_one]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
