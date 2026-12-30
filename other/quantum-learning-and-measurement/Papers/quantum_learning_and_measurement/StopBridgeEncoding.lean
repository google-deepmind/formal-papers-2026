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

public import Papers.quantum_learning_and_measurement.StopBridgeProbeRank
public import Papers.quantum_learning_and_measurement.StopBridgeReplica

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

/-- `roundTrip` is given by `Iᴴ * (((X*Uᴴ) ⊗ₖ (1:Mat r))*I)`. -/
def roundTrip (I : Matrix (n × r) d ℂ) (U X : Mat n) : Mat d :=
  Iᴴ * (((X*Uᴴ) ⊗ₖ (1:Mat r))*I)

/-- Fields of `Encoding` for the companion construction: `state`, `embed`, `readout`, `launch`,
`isometry`, `defect`, `nominal`, `inserts`. -/
structure Encoding (A : Axis p → Mat n) (Y : Images p a h) (d : Type) [Fintype d]
    [DecidableEq d] (q : Type) [Fintype q] [DecidableEq q] where
  /-- `Encoding.state` has type `Matrix d a ℂ`. -/
  state : Matrix d a ℂ
  /-- `Encoding.embed` has type `Matrix (n × q) d ℂ`. -/
  embed : Matrix (n × q) d ℂ
  /-- `Encoding.readout` has type `Matrix h d ℂ`. -/
  readout : Matrix h d ℂ
  /-- `Encoding.launch` has type `stateᴴ * state = 1`. -/
  launch : stateᴴ * state = 1
  /-- `Encoding.isometry` has type `embedᴴ * embed = 1`. -/
  isometry : embedᴴ * embed = 1
  /-- `Encoding.defect` has type `(1-readoutᴴ*readout).PosSemidef`. -/
  defect : (1-readoutᴴ*readout).PosSemidef
  /-- `Encoding.nominal` has type `readout * state = Y none`. -/
  nominal : readout * state = Y none
  /-- `Encoding.inserts` has type `∀ i, readout * roundTrip embed (A none) (A i) * state = Y i`.
  -/
  inserts : ∀ i, readout * roundTrip embed (A none) (A i) * state = Y i

omit [DecidableEq h] [Fintype d] in
theorem readout_contract {C : Matrix h k ℂ} {I : Matrix k d ℂ}
    (hc : (1 - Cᴴ * C).PosSemidef) (hi : Iᴴ * I = 1) :
    (1-(C*I)ᴴ*(C*I)).PosSemidef := by
  have hh := test_contraction (X:=I) hc
  rwa [hi] at hh

theorem restore_input (A : Axis p → Mat n) (hu : (A none)ᴴ * A none = 1)
    (L : Matrix (n × n × a) a ℂ) (i : Axis p) :
    ((A i * (A none)ᴴ) ⊗ₖ (1 : Mat (n × a))) * samples L A none = samples L A i := by
  simp only [samples,channelProbe]
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_assoc,hu,Matrix.mul_one,
    Matrix.one_mul]

omit [DecidableEq h] in
theorem encode_from_contraction {Y : Images p a h}
    (hu : (A none)ᴴ * A none = 1) (hy : (Y none)ᴴ * Y none = 1)
    {L : Matrix (n × n × a) a ℂ} {C : Matrix h (n × n × a) ℂ}
    (hl : Lᴴ * L = 1) (hc : (1 - Cᴴ * C).PosSemidef)
    (he : ∀ i, C * samples L A i = Y i) (hr : C.rank = (bundle Y).rank) :
    Nonempty (Encoding A Y (Fin (bundle Y).rank) (n × a)) := by
  obtain ⟨I,hi,hm⟩ := span_embedding Cᴴ ((Matrix.rank_conjTranspose _).trans hr)
  have hv := congrArg Matrix.conjTranspose hm
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose,← Matrix.mul_assoc] at hv
  have hu' : (samples L A none)ᴴ * samples L A none = 1 :=
    (channelProbe_gram L hu).trans hl
  have hz : (C * samples L A none)ᴴ * (C * samples L A none) =
      (samples L A none)ᴴ * samples L A none := by rw [he,hy,hu']
  have ht := retain hc hz hv
  refine ⟨⟨Iᴴ * samples L A none,I,C*I,?_,hi,readout_contract hc hi,?_,?_⟩⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,ht,hu']
  · rw [Matrix.mul_assoc,ht,he]
  intro i
  rw [roundTrip,← Matrix.mul_assoc (C*I) Iᴴ,hv,Matrix.mul_assoc,Matrix.mul_assoc,ht,
      restore_input _ hu,he]

theorem Program.encoding (hp : Program m A N D Φ Y) (hu : (A none)ᴴ * A none = 1)
    (hn : Nᴴ * N = 1) : Nonempty (Encoding A Y (Fin (bundle Y).rank) (n × a)) ∧
    (bundle Y).rank ≤ Fintype.card a * finrank ℂ (directions A) ∧
    Fintype.card a * finrank ℂ (directions A) ≤
      Fintype.card a * min (p+1) (Fintype.card n^2) := by
  obtain ⟨L,hl,rfl⟩ := hp.ucp.dilate
  obtain ⟨C,hc,he,hr⟩ := ranked_factor _ _ ((gram_test _ _ _).mp hp.gram)
  rw [bundle_mul] at he
  have hh := congrFun (bundle_injective he)
  exact ⟨encode_from_contraction hu (by rw [hp.nominal,hn]) hl hc hh hr,
    bundle_rank_bound hh⟩

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
