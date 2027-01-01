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

public import Papers.quantum_learning_and_measurement.StopBridgeUniformLabel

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

variable {K : Matrix B (Slots m D × A) ℂ} {U : Mat D}
  {L : Matrix (D × R) A ℂ} {J : Matrix (B × Fin m) (D × R) ℂ}

/-- `prepared` is given by `(X ⊗ₖ (1 : Mat R)) * L`. -/
def prepared (L : Matrix (D × R) A ℂ) (X : Mat D) := (X ⊗ₖ (1 : Mat R)) * L

/-- Fields of `Dilation` for the companion construction: `minimal`, `readout`, `identity`. -/
structure Dilation (K : Matrix B (Slots m D × A) ℂ) (U : Mat D)
    (L : Matrix (D × R) A ℂ) (J : Matrix (B × Fin m) (D × R) ℂ) : Prop where
  /-- `Dilation.minimal` has type `Minimal L`. -/
  minimal : Minimal L
  /-- `Dilation.readout` has type `Jᴴ * J = 1`. -/
  readout : Jᴴ * J = 1
  /-- `Dilation.identity` in the companion construction. -/
  identity : ∀ X : Mat D,
    J * prepared L X = superpose (fun i => channelBranch K U i * channelEmbed X)

theorem Dilation.nominal (h : Dilation K U L J) :
    J * prepared L U = label B m * channelOutput K U := by
  rw [h.identity,label_mul]
  simp only [channelBranch_nominal]

omit [DecidableEq B] in
theorem Dilation.encoder (h : Dilation K U L J) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) : Lᴴ * L = 1 := by
  classical
  have hb := congrArg (fun M : Matrix (B × Fin m) A ℂ => Mᴴ*M) h.nominal
  have hg {H : Type} [Fintype H] {I : Type} [Fintype I] [DecidableEq I]
      (X : Matrix H I ℂ) (Y : Matrix I A ℂ) (hx : Xᴴ * X = 1) :
      (X * Y)ᴴ * (X * Y) = Yᴴ * Y := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Yᴴ,hx,Matrix.mul_one]
  have hv : ((U ⊗ₖ (1 : Mat R))ᴴ * (U ⊗ₖ (1 : Mat R))) = 1 := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,hu,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hg _ _ h.readout,hg _ _ (label_isometry hm),ht.output hu,prepared,hg _ _ hv] at hb
  exact hb

/-- `selection` is given by `(label B m)ᴴ * J`. -/
def selection (J : Matrix (B × Fin m) (D × R) ℂ) := (label B m)ᴴ * J

theorem Dilation.projects (h : Dilation K U L J) (X : Mat D) :
    selection J * prepared L X = channelMean K U * channelEmbed X := by
  rw [selection,Matrix.mul_assoc,h.identity,average_projection,channelMean,matrixMean,
    matrixMean,Matrix.smul_mul,Matrix.sum_mul]

theorem Dilation.defect (h : Dilation K U L J) (hm : 0 < m) :
    (1 - (selection J)ᴴ * selection J).PosSemidef ∧
      (1 - (selection J)ᴴ * selection J) * prepared L U = 0 := by
  refine ⟨compress_isometries (label_isometry hm) h.readout,?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h.projects,channelMean_nominal hm,
    selection,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← h.nominal,← Matrix.mul_assoc,h.readout,Matrix.one_mul,sub_self]

omit [DecidableEq B] in
theorem average_dilation (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) :
    ∃ (r : ℕ) (L : Matrix (D × Fin r) A ℂ) (J : Matrix (B × Fin m) (D × Fin r) ℂ),
      r ≤ Fintype.card D * Fintype.card A ∧ Lᴴ * L = 1 ∧ Dilation K U L J := by
  classical
  obtain ⟨G,hg,he⟩ := ht.gram hm hu
  let H := superpose (channelBranch K U)
  have hh : Hᴴ * H = carry D G := (superpose_gram _).trans he
  obtain ⟨L,J,hL,hJ,hi⟩ := thin_probe hg hh
  have ha : Dilation K U L J := by
    refine ⟨hL,hJ,fun X => ?_⟩
    exact (hi X).trans (superpose_mul _ _)
  exact ⟨G.rank,L,J,(Matrix.rank_le_card_width _).trans_eq (Fintype.card_prod _ _),
    ha.encoder hm ht hu,ha⟩

omit [DecidableEq B] in
theorem Dilation.literal (h : Dilation K U L J) (X : Mat D) :
    J * prepared L X =
      superpose (fun i => probes K (Function.update (fun _ => U) i X)) := by
  rw [h.identity]
  simp only [probes_insertion]

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
