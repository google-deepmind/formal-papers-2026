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

public import Papers.quantum_learning_and_measurement.CombFactorTesters

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The independent maximally entangled tester and depolarizing response

We construct the preparation isometries and prove the normalization
F₀ = I / ∏ dim A. We also construct the constant deterministic response
J* = I / ∏ dim B, including all its causal prefixes.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix ComplexOrder

variable {A G R : Type}

theorem traceOut_one (A G : Type) [Fintype A] [DecidableEq A] [DecidableEq G] :
    traceOut (1 : Matrix (A × G) (A × G) ℂ) =
      (Fintype.card A : ℂ) • (1 : Matrix G G ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [traceOut, Matrix.one_apply, h]

theorem traceOut_smul [Fintype A] (c : ℂ) (X : Matrix (A × G) (A × G) ℂ) :
    traceOut (c • X) = c • traceOut X := by
  ext i j
  simp [traceOut, Finset.mul_sum]

theorem carry_smul (A : Type) [DecidableEq A] (c : ℂ) (X : Matrix G R ℂ) :
    carry A (c • X) = c • carry A X := kronecker_smul c _ _

theorem ungroup_gram [Fintype A] [Fintype R] (X : Matrix R (A × G) ℂ) :
    (ungroup X)ᴴ * ungroup X = traceOut (Xᴴ * X) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- Prepare the new input and a matching retained register in the
maximally entangled state, leaving earlier tester memory unchanged. -/
def bell (A G : Type) [Fintype A] [DecidableEq A] [DecidableEq G] :
    Matrix (A × A × G) G ℂ :=
  ungroup (((Real.sqrt (Fintype.card A) : ℂ)⁻¹) • (1 : Matrix (A × G) (A × G) ℂ))

theorem bell_gram (A G : Type) [Fintype A] [DecidableEq A] [DecidableEq G] [Fintype G] :
    (regroup (bell A G))ᴴ * regroup (bell A G) =
      (Fintype.card A : ℂ)⁻¹ • (1 : Matrix (A × G) (A × G) ℂ) := by
  rw [bell, regroup_ungroup, conjTranspose_smul, conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    ← sq, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem bell_isometric (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
    (ha : Fintype.card A ≠ 0) : Isometric (bell A G) := by
  have h := congrArg (traceOut (B := A)) (bell_gram A G)
  rw [← ungroup_gram, ungroup_regroup, traceOut_smul, traceOut_one, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha), one_smul] at h
  exact h

theorem bell_wires_gram (A : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
    (X : Matrix G R ℂ) :
    (regroup (bell A G * X))ᴴ * regroup (bell A G * X) =
    (Fintype.card A : ℂ)⁻¹ • carry A (Xᴴ * X) := by
  rw [← regroup_mul_carry, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (regroup (bell A G))ᴴ, bell_gram, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, carry_adjoint, carry_mul]

/-- `inputDim` is given by `(P.map (fun p => Fintype.card p.input)).prod`. -/
def inputDim (P : List Port) : ℕ := (P.map (fun p => Fintype.card p.input)).prod

/-- `outputDim` is given by `(P.map (fun p => Fintype.card p.output)).prod`. -/
def outputDim (P : List Port) : ℕ := (P.map (fun p => Fintype.card p.output)).prod

/-- Independent Bell preparations implement the completely mixed
normalization, with a purification in a register of history dimension. -/
theorem exists_bell_tester (P : List Port) (hp : inputDim P ≠ 0) :
    ∃ t : Tester P (history P), t.F = (inputDim P : ℂ)⁻¹ • (1 : Sq P ℂ) := by
  induction P with
  | nil => exact ⟨Tester.start, by simp [Tester.F, Tester.wires, inputDim]⟩
  | cons p P ih =>
    have hd : inputDim (p :: P) = Fintype.card p.input * inputDim P := rfl
    rw [hd] at hp
    obtain ⟨ha, hP⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨t, ht⟩ := ih hP
    refine ⟨Tester.add p (pairReg p.input (history P)) t
      (bell p.input (history P)) (bell_isometric _ _ ha), ?_⟩
    rw [Tester.F, Tester.wires, carry_adjoint, carry_mul, bell_wires_gram, ← Tester.F,
      ht, carry_smul, carry_smul, carry_smul, carry_one, carry_one, smul_smul, hd,
      Nat.cast_mul, mul_inv]

/-- All prefixes of the constant fully depolarizing response. -/
def depolarizing : (P : List Port) → Response P
  | [] => .start
  | p :: P => .add p (depolarizing P)
      (fun _ => (outputDim (p :: P) : ℂ)⁻¹ • (1 : Sq (p :: P) ℂ))

theorem depolarizing_top (P : List Port) (z : ℂ) :
    (depolarizing P).top z = (outputDim P : ℂ)⁻¹ • (1 : Sq P ℂ) := by
  cases P with
  | nil => simp [depolarizing, Response.top, outputDim]
  | cons => rfl

theorem depolarizing_causal (P : List Port) (hp : outputDim P ≠ 0) :
    (depolarizing P).Causal := by
  induction P with
  | nil => trivial
  | cons p P ih =>
    have hd : outputDim (p :: P) = Fintype.card p.output * outputDim P := rfl
    rw [hd] at hp
    obtain ⟨hb, hP⟩ := mul_ne_zero_iff.mp hp
    rw [depolarizing, Response.Causal]
    refine ⟨ih hP, ?_⟩
    intro z _
    rw [traceOut_smul, traceOut_one, smul_smul, depolarizing_top, carry_smul,
      carry_one, hd, Nat.cast_mul, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb), mul_one]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
