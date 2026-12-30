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

public import Papers.quantum_learning_and_measurement.UnitaryPureSpace
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The fixed order circuit

Between consecutive uses of the unknown sensor the circuit applies the
adjoint of its nominal unitary. The private register is left untouched.
Differentiating the actual noncommutative product gives the factor m
in every parameter direction.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n q : Type} [Fintype n] [DecidableEq n] {m p : ℕ}
  {A : Option (Fin p) → Mat n} {f : (Fin p → ℝ) → Mat n}

/-- The gate for a positive budget m. -/
def pureGate (m : ℕ) (U T : Mat n) := (T * Uᴴ) ^ (m - 1) * T

lemma pureGate_one (U T : Mat n) : pureGate 1 U T = T := by
  simp [pureGate]

lemma pureGate_succ (hm : 0 < m) (U T : Mat n) :
    pureGate (m + 1) U T = T * Uᴴ * pureGate m U T := by
  rw [pureGate, pureGate, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hm,
    Nat.add_sub_cancel]

theorem pureGate_unitary {U T : Mat n} (hu : Uᴴ * U = 1) (ht : Tᴴ * T = 1) :
    (pureGate m U T)ᴴ * pureGate m U T = 1 := by
  have h : T * Uᴴ ∈ unitaryGroup n ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc U, ht, mul_one]
    exact mul_eq_one_comm.mp hu
  exact Isometric.compose (N := (T * Uᴴ) ^ (m - 1)) (M := T)
    (mem_unitaryGroup_iff'.mp (pow_mem h _)) ht

lemma pureGate_nominal {U : Mat n} (hu : Uᴴ * U = 1) : pureGate m U U = U := by
  rw [pureGate, mul_eq_one_comm.mp hu, one_pow, one_mul]

theorem Sensor.pureGate_diff (hs : Sensor f A) (hm : 0 < m) (i : Fin p) :
    HasDerivAt (fun t : ℝ => pureGate m (f 0) (f (Pi.single i t)))
      (m • A (some i)) 0 := by
  have h := (((hs.diff i).mul_const (f 0)ᴴ).fun_pow' (m - 1)).fun_mul (hs.diff i)
  simp only [Pi.single_zero, mul_eq_one_comm.mp (hs.unitary 0), one_pow, one_mul,
    mul_one, Matrix.smul_mul, Matrix.mul_assoc, hs.unitary, Finset.sum_const,
    Finset.card_range, ← succ_nsmul, Nat.sub_add_cancel hm] at h
  exact h

/-- `pureProbe` is given by `pureKet B (pureGate m (f 0) (f θ))`. -/
def pureProbe (m : ℕ) (f : (Fin p → ℝ) → Mat n) (B : Matrix n q ℂ)
    (θ : Fin p → ℝ) := pureKet B (pureGate m (f 0) (f θ))

lemma Sensor.pureProbe_zero (hs : Sensor f A) (B : Matrix n q ℂ) :
    pureProbe m f B 0 = pureKet B (A none) := by
  rw [pureProbe, pureGate_nominal (hs.unitary 0), hs.nominal]

variable [Fintype q]

theorem Sensor.pureProbe_unit {ρ : Mat n} {B : Matrix n q ℂ} (hs : Sensor f A)
    (hb : B * Bᴴ = ρ) (ht : ρ.trace = 1) (θ : Fin p → ℝ) :
    ‖pureProbe m f B θ‖ = 1 :=
  pureKet_unit hb ht (pureGate_unitary (hs.unitary 0) (hs.unitary θ))

/-- `pureKetMap` in the fixed order circuit. -/
def pureKetMap (B : Matrix n q ℂ) : Mat n →ₗ[ℝ] Ket (n × q) where
  toFun := pureKet B
  map_add' S T := by
    unfold pureKet
    rw [Matrix.add_mul]
    rfl
  map_smul' c S := by
    unfold pureKet
    rw [Matrix.smul_mul]
    rfl

omit [Fintype q] in
theorem Sensor.pureProbe_diff [Finite q] (hs : Sensor f A) (hm : 0 < m) (B : Matrix n q ℂ) (i : Fin
    p) :
    let _ := Fintype.ofFinite q
    HasDerivAt (fun t : ℝ => pureProbe m f B (Pi.single i t))
      ((m : ℂ) • pureKet B (A (some i))) 0 := by
  let _ := Fintype.ofFinite q
  have h := (pureKetMap B).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (hs.pureGate_diff hm i)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ] at h
  exact h

variable [DecidableEq q]

omit [DecidableEq n] in
lemma pureKet_mul (B : Matrix n q ℂ) (S T : Mat n) :
    pureKet B (S * T) = act (S ⊗ₖ (1 : Mat q)) (pureKet B T) := by
  rw [pureKet, Matrix.mul_assoc]
  exact pureKet_act (T * B) S

theorem pureProbe_one (B : Matrix n q ℂ) (θ : Fin p → ℝ) :
    pureProbe 1 f B θ = act (f θ ⊗ₖ (1 : Mat q)) (pureVec B) := by
  rw [pureProbe, pureGate_one, pureKet_act]

theorem pureProbe_succ (hm : 0 < m) (B : Matrix n q ℂ) (θ : Fin p → ℝ) :
    pureProbe (m + 1) f B θ = act (f θ ⊗ₖ (1 : Mat q))
      (act ((f 0)ᴴ ⊗ₖ (1 : Mat q)) (pureProbe m f B θ)) := by
  rw [pureProbe, pureGate_succ hm, Matrix.mul_assoc, pureKet_mul, pureKet_mul]
  rfl


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
