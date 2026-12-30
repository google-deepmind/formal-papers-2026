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

public import Papers.quantum_learning_and_measurement.EchoMemoryBalance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bridge from ordinary pre- and post-query instruments

An arbitrary fresh auxiliary register can remain available during a call.
The second instrument may depend on the full classical outcome of the first.
Each Kraus matrix receives its own label.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a b n r ω : Type} [Fintype n] [Fintype r] [DecidableEq r]
  {η : ω → Type}

/-- One query on the sensor component, with a fresh bypass confined to that call. -/
def instrument (L : ω → Matrix (n × r) a ℂ)
    (R : ∀ x, η x → Matrix b (n × r) ℂ) : Action n a b (Σ x, η x) :=
  fun p => {
    toFun := fun Q => R p.1 p.2 * ((Q ⊗ₖ (1 : Mat r)) * L p.1)
    map_add' := by
      intro X Y
      rw [add_kronecker,Matrix.add_mul,Matrix.mul_add]
    map_smul' := by
      intro c X
      rw [smul_kronecker,Matrix.smul_mul,Matrix.mul_smul]
      rfl
  }

variable [DecidableEq n]

lemma fresh_slot_balance {ι : Type} [Fintype ι] {Z : ι → Mat n} {c : ℂ}
    (h : ∑ i, (Z i)ᴴ * Z i = c • (1 : Mat n)) :
    ∑ i, (Z i ⊗ₖ (1 : Mat r))ᴴ * (Z i ⊗ₖ (1 : Mat r)) = c • (1 : Mat (n × r)) := by
  have he : (∑ i, ((Z i)ᴴ * Z i) ⊗ₖ (1 : Mat r)) =
      (∑ i, (Z i)ᴴ * Z i) ⊗ₖ (1 : Mat r) := by
    ext x y
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  rw [he,h,smul_kronecker,one_kronecker_one]

variable [Fintype a] [DecidableEq a] [Fintype b] [Fintype ω] [∀ x, Fintype (η x)]

omit [Fintype a] in
theorem instrument_stage [Finite a] {L : ω → Matrix (n × r) a ℂ}
    {R : ∀ x, η x → Matrix b (n × r) ℂ}
    (hl : (∑ x, (L x)ᴴ * L x) = 1)
    (hr : ∀ x, (∑ h, (R x h)ᴴ * R x h) = 1) : Stage (instrument L R) := by
  let _ := Fintype.ofFinite a
  intro ι inst Z c hz
  let A (i : ι) := Z i ⊗ₖ (1 : Mat r)
  have ha : ∑ i, (A i)ᴴ * A i = c • (1 : Mat (n × r)) := fresh_slot_balance hz
  have h (i : ι) := sum_paths (fun x => A i * L x) R
    (c := 1) (fun x => by rw [one_smul]; exact hr x)
  simp only [one_smul] at h
  simp only [instrument,LinearMap.coe_mk,AddHom.coe_mk]
  change (∑ i, ∑ p : Σ x, η x,
    (R p.1 p.2 * (A i * L p.1))ᴴ * (R p.1 p.2 * (A i * L p.1))) = _
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Eq.trans _ (congrArg (fun Y => c • Y) hl)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => sum_through (L x) A ha


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
