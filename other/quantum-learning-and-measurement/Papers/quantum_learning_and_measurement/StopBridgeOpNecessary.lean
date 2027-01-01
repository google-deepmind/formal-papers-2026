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

public import Papers.quantum_learning_and_measurement.StopBridgeOpDerivative
public import Papers.quantum_learning_and_measurement.StopBridgeMinimal
public import Papers.quantum_learning_and_measurement.StopBridgeRebound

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

/-- `returned` is given by `cross (channelOutput K V) (channelOutput K V)`. -/
def returned (K : Matrix (b × h) (Slots m n × a) ℂ) (V : Mat n) : Operation a b :=
  cross (channelOutput K V) (channelOutput K V)

/-- Fields of `Performs` for the companion construction: `test`, `nominal`, `changes`. -/
structure Performs (K : Matrix (b × h) (Slots m n × a) ℂ) (f : (Fin p → ℝ) → Mat n)
    (N : Matrix (b × e) a ℂ) (D : Fin p → Operation a b) : Prop where
  /-- `Performs.test` has type `ChannelTest K`. -/
  test : ChannelTest K
  /-- `Performs.nominal` has type `returned K (f 0) = cross N N`. -/
  nominal : returned K (f 0) = cross N N
  /-- `Performs.changes` has type `∀ i X, HasDerivAt (fun x : ℝ => returned K (f (Pi.single i
  x)) X) (D i X) 0`. -/
  changes : ∀ i X, HasDerivAt (fun x : ℝ => returned K (f (Pi.single i x)) X) (D i X) 0

/-- `Realizes` is given by `∃ (h : Type) (_ : Fintype h) (K : Matrix (b × h) (Slots m n × a) ℂ),
Performs K f N D`. -/
def Realizes (m : ℕ) (f : (Fin p → ℝ) → Mat n)
    (N : Matrix (b × e) a ℂ) (D : Fin p → Operation a b) : Prop :=
  ∃ (h : Type) (_ : Fintype h) (K : Matrix (b × h) (Slots m n × a) ℂ), Performs K f N D

omit [DecidableEq h] [Fintype s] [DecidableEq s] in
theorem test_contraction {X : Matrix k s ℂ} {C : Matrix h k ℂ}
    (hc : (1 - Cᴴ * C).PosSemidef) :
    (Xᴴ*X - (C*X)ᴴ*(C*X)).PosSemidef := by
  have hh := hc.conjTranspose_mul_mul_same X
  simpa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc] using hh

omit [Fintype k] in
omit [DecidableEq h] in
theorem project_contraction {C : Matrix h k ℂ} {R : Matrix h s ℂ}
    (hc : (1 - Cᴴ * C).PosSemidef) (hr : Rᴴ * R = 1) :
    (1-(Rᴴ*C)ᴴ*(Rᴴ*C)).PosSemidef := by
  classical
  have hp := Matrix.posSemidef_conjTranspose_mul_self (lost R)
  rw [lost_gram hr] at hp
  have hh := hc.add (test_contraction (X:=C) (C:=Rᴴ)
    (by simpa using hp : (1 - (Rᴴ)ᴴ*Rᴴ).PosSemidef))
  rwa [sub_add_sub_cancel] at hh

omit [DecidableEq h] in
theorem Performs.necessary (ht : Performs K f N D) (hf : Sensor f A)
    (hm : 0 < m) (hn : Minimal N) : Admissible m A N D := by
  classical
  classical
  have hu := hf.unitary 0
  rw [hf.nominal] at hu
  obtain ⟨L,C,hc⟩ := channel_echo_exists hm ht.test hu
  have ht' := ht.nominal
  rw [hf.nominal] at ht'
  obtain ⟨S,hs,he⟩ := minimal_alignment hn ht'
  let R := (1:Mat b) ⊗ₖ S
  let Y : Images p a (b × e) := fun i => (Rᴴ*C) * samples L A i
  have hr : Rᴴ = (1:Mat b) ⊗ₖ Sᴴ := by rw [show R = _ from rfl,conjTranspose_kronecker,
    conjTranspose_one]
  refine ⟨compress L,Y,compress_ucp hc.encoder,?_,?_,?_⟩
  · change (Rᴴ*C) * channelProbe L (A none) = N
    rw [Matrix.mul_assoc,hc.nominal,← he,hr,project_nominal hs]
  · intro i
    ext X : 1
    have hd := change_derivative (transfer_derivative K hm hf i) X
    rw [Pi.single_zero,hf.nominal,← he,changeMap,project_left S N,project_right S N] at hd
    have hw : Y (some i) = ((1:Mat b) ⊗ₖ Sᴴ)*(channelMean K (A none)*channelEmbed (A (some i))) :=
        by
      unfold Y samples
      rw [hr,Matrix.mul_assoc,hc.identity]
    rw [changeMap,hw]
    exact (ht.changes i X).unique hd
  · rw [gram_test]
    have hh := test_contraction (X:=bundle (samples L A))
      (project_contraction hc.defect (env_isometry hs b))
    rw [bundle_mul] at hh
    exact hh

theorem necessity (hf : Sensor f A) (hm : 0 < m) (hn : Minimal N)
    (ht : Realizes m f N D) : Admissible m A N D := by
  classical
  obtain ⟨_,_,_,ht⟩ := ht
  exact ht.necessary hf hm hn

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
