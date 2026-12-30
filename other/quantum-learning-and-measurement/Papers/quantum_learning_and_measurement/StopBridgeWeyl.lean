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

public import Papers.quantum_learning_and_measurement.StopBridgeClock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

/-- Fields of `Orbit` for the companion construction: `involution`, `unitary`, `dagger`, `hollow`,
`orthogonal`. -/
structure Orbit (W : ι → Mat n) (τ : ι → ι) : Prop where
  /-- `Orbit.involution` has type `Function.Involutive τ`. -/
  involution : Function.Involutive τ
  /-- `Orbit.unitary` has type `∀ i, (W i)ᴴ * W i = 1`. -/
  unitary : ∀ i, (W i)ᴴ * W i = 1
  /-- `Orbit.dagger` has type `∀ i, (W i)ᴴ = W (τ i)`. -/
  dagger : ∀ i, (W i)ᴴ = W (τ i)
  /-- `Orbit.hollow` has type `∀ i x, W i x x = 0`. -/
  hollow : ∀ i x, W i x x = 0
  /-- `Orbit.orthogonal` has type `∀ i j, hs (W i) (W j) = if i = j then (Fintype.card n : ℂ)
  else 0`. -/
  orthogonal : ∀ i j, hs (W i) (W j) = if i = j then (Fintype.card n : ℂ) else 0

namespace Weyl
variable [NeZero s]
local notation "χ" => ZMod.stdAddChar

/-- Abbreviation for `{i : ZMod s // i ≠ 0} × ZMod s`. -/
abbrev Label (s : ℕ) := {i : ZMod s // i ≠ 0} × ZMod s

theorem count : Fintype.card (Label s) = s * (s-1) := by
  rw [Fintype.card_prod,Fintype.card_subtype_compl (fun x : ZMod s => x = 0),
    Fintype.card_subtype_eq,ZMod.card,mul_comm]

/-- `partner` is given by `(⟨-i.1.val,neg_ne_zero.mpr i.1.property⟩,-i.2)`. -/
def partner (i : Label s) : Label s := (⟨-i.1.val,neg_ne_zero.mpr i.1.property⟩,-i.2)

/-- `half` has type `ℂ` in the companion construction. -/
def half (x : ZMod s) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (χ x) (show 0 < 2 by decide))

theorem half_square (x : ZMod s) : half x * half x = χ x := by
  rw [← sq,half]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (χ x) (show 0 < 2 by decide))

theorem half_norm (x : ZMod s) : star (half x) * half x = 1 := by
  have ht : ‖half x‖ ^ 2 = 1 := by
    rw [← norm_pow,sq,half_square,ZMod.stdAddChar_apply,Circle.norm_coe]
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht,Complex.ofReal_one]

/-- `W` is given by `half (i.1.val * i.2) • pulse i.1.val i.2`. -/
def W (i : Label s) := half (i.1.val * i.2) • pulse i.1.val i.2

theorem orbit : Orbit (W (s:=s)) partner := by
  constructor
  · intro i
    simp [partner]
  · intro i
    rw [W,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,half_norm,
      one_smul,pulse_isometry]
  · intro i
    simp only [W,partner,conjTranspose_smul,pulse_adjoint,neg_mul_neg,smul_smul]
    rw [← half_square (i.1.val*i.2),← mul_assoc,half_norm,one_mul]
  · intro i x
    simp [W,pulse,i.1.property]
  intro i j
  rw [W,W,hs_smul_left,hs_smul_right,pulse_hs,ZMod.card]
  have he : (i.1.val = j.1.val ∧ i.2 = j.2) ↔ i = j := by
    rw [Prod.ext_iff,Subtype.ext_iff]
  simp only [he]
  split
  · rename_i h
    subst j
    rw [← mul_assoc,← Complex.star_def,half_norm,one_mul]
  simp

end Weyl
end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
