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

public import Papers.quantum_learning_and_measurement.UnitaryCoords
public import Papers.quantum_learning_and_measurement.UnitaryPureVectors
public import Papers.quantum_learning_and_measurement.UnitaryNecessity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Projecting a sensor call onto the target directions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open scoped Kronecker
open QuantumLearning.CombFactor

variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {m p r h : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
  {ρ : Mat n} {G : Matrix (Fin r) (Fin p) ℝ} {L : Matrix (Fin r) (Option (Fin p)) ℂ}
  {W : Matrix (n × q) (Option (Fin r)) ℂ}

/-- One call between a fixed isometric preparation and a projection on
the nominal orthogonal coordinates. Missing probability is a stop outcome. -/
def gate (W : Matrix (n × q) (Option (Fin r)) ℂ) (U X : Mat n) :
    Mat (Option (Fin r)) := Wᴴ * (((X * Uᴴ) ⊗ₖ (1 : Mat q)) * W)

theorem gate_unit (hw : Wᴴ * W = 1) {U : Mat n} (hu : Uᴴ * U = 1) :
    gate W U U = 1 := by
  have hh : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  rw [gate,hh,Matrix.one_kronecker_one,Matrix.one_mul,hw]

theorem iso_short {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {J : Matrix a b ℂ} (hj : Jᴴ * J = 1) : (1 - J * Jᴴ).PosSemidef := by
  let T := 1 - J * Jᴴ
  have h : Tᴴ = T := by simp [T]
  have he : T * T = T := by
    unfold T
    rw [sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,
      Matrix.mul_assoc J Jᴴ,← Matrix.mul_assoc Jᴴ J Jᴴ,hj,Matrix.one_mul]
    abel
  have hp := Matrix.posSemidef_conjTranspose_mul_self T
  rwa [h,he] at hp

theorem gate_short (hw : Wᴴ * W = 1) {U X : Mat n} (hu : Uᴴ * U = 1) (hx : Xᴴ * X = 1) :
    (1 - (gate W U X)ᴴ * gate W U X).PosSemidef := by
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  let D := (X * Uᴴ) ⊗ₖ (1 : Mat q)
  have hd : Dᴴ * D = 1 := by
    unfold D
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,hx,one_mul,hu',one_mul,Matrix.one_kronecker_one]
  let C := D * W
  have hc : Cᴴ * C = 1 := by
    unfold C
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,hd,Matrix.one_mul,hw]
  have hh := (iso_short hw).conjTranspose_mul_mul_same C
  change (1 - (Wᴴ * C)ᴴ * (Wᴴ * C)).PosSemidef
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simpa [Matrix.mul_sub,Matrix.sub_mul,hc,Matrix.mul_assoc] using hh


/-- `gateEntry` in projecting a sensor call onto the target directions. -/
def gateEntry (W : Matrix (n × q) (Option (Fin r)) ℂ) (U : Mat n) (a b : Option (Fin r)) :
    Mat n →ₗ[ℝ] ℂ where
  toFun X := gate W U X a b
  map_add' X Y := by simp [gate,Matrix.add_mul,Matrix.mul_add,Matrix.add_kronecker]
  map_smul' c X := by simp [gate,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_kronecker]

theorem gate_diff (hf : Sensor f A) (W : Matrix (n × q) (Option (Fin r)) ℂ)
    (a b : Option (Fin r)) (i : Fin p) :
    HasDerivAt (fun t : ℝ => gate W (f 0) (f (Pi.single i t)) a b)
      (gate W (f 0) (A (some i)) a b) 0 :=
  (gateEntry W (f 0) a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hf.diff i)

theorem gate_column {B : Matrix n q ℂ} {U : Mat n} (hu : Uᴴ * U = 1)
    (hw : W.col none = (pureKet B U).ofLp) (X : Mat n) :
    (gate W U X).col none = Wᴴ *ᵥ (pureKet B X).ofLp := by
  have hcol {a b c : Type} [Fintype b] (J : Matrix a b ℂ) (K : Matrix b c ℂ) (i : c) :
      (J * K).col i = J *ᵥ K.col i := rfl
  rw [gate,hcol,hcol,hw,pureKet_act,pureKet_act]
  have hh : ((X * Uᴴ) ⊗ₖ (1 : Mat q)) * (U ⊗ₖ (1 : Mat q)) = X ⊗ₖ (1 : Mat q) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_assoc,hu,mul_one,mul_one]
  change Wᴴ *ᵥ (((X * Uᴴ) ⊗ₖ (1 : Mat q)) *ᵥ
    ((U ⊗ₖ (1 : Mat q)) *ᵥ (pureVec B).ofLp)) =
    Wᴴ *ᵥ ((X ⊗ₖ (1 : Mat q)) *ᵥ (pureVec B).ofLp)
  apply congrArg (Wᴴ *ᵥ ·)
  rw [mulVec_mulVec,hh]


theorem vacuum_bound {T : Mat (Option (Fin r))} (ht : (1 - Tᴴ * T).PosSemidef) :
    (T none none).re ≤ 1 := by
  have h := ht.add (Matrix.posSemidef_conjTranspose_mul_self (1-T))
  have he : 1 - Tᴴ * T + (1-T)ᴴ * (1-T) = 1 + 1 - T - Tᴴ := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,mul_sub,one_mul,
      one_mul,mul_one]
    abel
  rw [he] at h
  have hi := (h.diag_nonneg (i:=none)).1
  simp at hi
  linarith

theorem gate_phase (hf : Sensor f A) (hw : Wᴴ * W = 1) (i : Fin p) :
    (gate W (f 0) (A (some i)) none none).re = 0 := by
  have h := gate_diff hf W none none i
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  apply IsLocalMax.hasDerivAt_eq_zero _ h'
  apply Filter.Eventually.of_forall
  intro t
  simp only [Function.comp_apply,Complex.reCLM_apply,Pi.single_zero,gate_unit hw (hf.unitary 0),
    Matrix.one_apply_eq,Complex.one_re]
  exact vacuum_bound (gate_short hw (hf.unitary _) (hf.unitary _))

end Phase.UnitaryMemory




end

end Papers.quantum_learning_and_measurement
