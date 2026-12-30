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

public import Papers.quantum_learning_and_measurement.UnitaryPureWire
public import Papers.quantum_learning_and_measurement.UnitaryPureGate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Turning the purified circuit into a matrix on all Choi slots

The linear transfer acts on the entire product space. Its norm identity
is proved on independent channel inputs. Its action on repeated unitary
inputs is exactly the circuit interleaving the nominal inverse.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n q h k : Type} {m p : ℕ}

/-- `purePreparation` is given by `Matrix.of fun x _ => B x.1 x.2`. -/
def purePreparation (B : Matrix n q ℂ) : Matrix (n × q) (Slots 0 n) ℂ :=
  Matrix.of fun x _ => B x.1 x.2

variable [Fintype n] [DecidableEq n] [Fintype q]

omit [Fintype q] [DecidableEq n] in
lemma purePreparation_product (B : Matrix n q ℂ) (T : Mat n) :
    purePreparation B *ᵥ productKet 0 T = (pureVec B).ofLp := by
  funext x
  simp [Matrix.mulVec, dotProduct, productKet, purePreparation, pureVec]

/-- The squared norm of the transfer tests as one on each independent
choice of trace-preserving channels. -/
def PureNormalized [Fintype h] (W : Matrix h (Slots m n) ℂ) : Prop :=
  ∀ C : Fin m → Mat (n × n), (∀ b, Channel (C b)) → (Wᴴ * W * tensor C).trace = 1

theorem purePreparation_normalized {B : Matrix n q ℂ} (hb : ‖pureVec B‖ = 1) :
    PureNormalized (purePreparation B) := by
  intro C _
  have hp : ∑ x : n × q, star (B x.1 x.2) * B x.1 x.2 = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (pureVec B)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hb,
      RCLike.ofReal_one, one_pow] at h
    exact h
  simpa [Matrix.trace, Matrix.mul_apply, purePreparation, tensor] using hp

theorem PureNormalized.wire {W : Matrix (n × q) (Slots m n) ℂ}
    (hn : PureNormalized W) : PureNormalized (pureWire W) := by
  intro C hc
  rw [pureWire_normalization W C (hc 0)]
  exact hn _ (fun i => hc i.succ)

theorem PureNormalized.compose [Fintype h] [Fintype k] [DecidableEq h]
    {W : Matrix h (Slots m n) ℂ} {S : Matrix k h ℂ}
    (hn : PureNormalized W) (hs : Sᴴ * S = 1) : PureNormalized (S * W) := by
  intro C hc
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, hs, Matrix.mul_one]
  exact hn C hc

variable [DecidableEq q]

lemma inverse_tensor_isometry {U : Mat n} (hu : Uᴴ * U = 1) :
    (Uᴴ ⊗ₖ (1 : Mat q))ᴴ * (Uᴴ ⊗ₖ (1 : Mat q)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
    ← mul_kronecker_mul, mul_eq_one_comm.mp hu, Matrix.one_mul, one_kronecker_one]

omit [DecidableEq q] in
theorem pure_transfer {f : (Fin p → ℝ) → Mat n} (hu : (f 0)ᴴ * f 0 = 1)
    {B : Matrix n q ℂ} (hb : ‖pureVec B‖ = 1) (hm : 0 < m) :
    ∃ W : Matrix (n × q) (Slots m n) ℂ, PureNormalized W ∧
      ∀ θ, W *ᵥ productKet m (f θ) = (pureProbe m f B θ).ofLp := by
  classical
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨pureWire (purePreparation B),(purePreparation_normalized hb).wire,fun θ => ?_⟩
    rw [pureProbe_one, pureWire_product, purePreparation_product]
    rfl
  | succ m hm ih =>
    obtain ⟨W,hn,hw⟩ := ih
    let S := (f 0)ᴴ ⊗ₖ (1 : Mat q)
    have hs : Sᴴ * S = 1 := inverse_tensor_isometry hu
    refine ⟨pureWire (S * W),(hn.compose hs).wire,fun θ => ?_⟩
    rw [pureProbe_succ hm, pureWire_product, ← Matrix.mulVec_mulVec, hw]
    rfl


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
