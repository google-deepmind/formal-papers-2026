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

public import Papers.quantum_learning_and_measurement.StopBridgeDrive
public import Papers.quantum_learning_and_measurement.EchoMemorySensor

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
namespace Encoding
variable (c : Encoding A Y d r)

open EchoMemory (matrix_action matrix_product power_derivative)

/-- `success` is given by `c.readout * (c.drive V ^ m * c.state)`. -/
def success (m : ℕ) (V : Mat n) := c.readout * (c.drive V ^ m * c.state)

omit [DecidableEq e] [DecidableEq b] [Fintype a] in
theorem success_nominal (hf : Sensor f A) (m : ℕ) : c.success m (f 0) = Y none := by
  rw [success,hf.nominal,c.drive_nominal hf.nominal_unitary,one_pow,Matrix.one_mul,c.nominal]

omit [DecidableEq e] [DecidableEq b] [Fintype a] in
theorem drive_diff (hf : Sensor f A) (i : Fin p) :
    HasDerivAt (fun t : ℝ => c.drive (f (Pi.single i t))) (c.drive (A (some i))) 0 := by
  let M : Mat n →ₗ[ℂ] Mat d := {
    toFun := c.drive
    map_add' := fun X Z => by
      simp only [drive,roundTrip,Matrix.add_mul,add_kronecker,Matrix.mul_add]
    map_smul' := fun z X => by
      simp only [drive,roundTrip,Matrix.smul_mul,smul_kronecker,Matrix.mul_smul,
        RingHom.id_apply] }
  exact matrix_action M (hf.diff i)

omit [DecidableEq e] [DecidableEq b] in
omit [Fintype a] in
theorem success_diff [Finite a] (hf : Sensor f A) (i : Fin p) (m : ℕ) :
    HasDerivAt (fun t : ℝ => c.success m (f (Pi.single i t))) ((m:ℂ) • Y (some i)) 0 := by
  let _ := Fintype.ofFinite a
  have h0 : c.drive (f (Pi.single i 0)) = 1 := by
    rw [Pi.single_zero,hf.nominal,c.drive_nominal hf.nominal_unitary]
  have hd := power_derivative (V:=fun t => c.drive (f (Pi.single i t))) h0 (c.drive_diff hf i) m
  let R : Mat d →ₗ[ℂ] Matrix (b × e) a ℂ := {
    toFun := fun X => c.readout * (X*c.state)
    map_add' := fun X Z => by rw [Matrix.add_mul,Matrix.mul_add]
    map_smul' := fun z X => by rw [Matrix.smul_mul,Matrix.mul_smul]; rfl }
  have hh := matrix_action R hd
  have he : R (c.drive (A (some i))) = Y (some i) := by
    change c.readout * (roundTrip c.embed (A none) (A (some i)) * c.state) = _
    rw [← Matrix.mul_assoc,c.inserts]
  rw [map_smul,he] at hh
  exact hh

omit [DecidableEq e] [DecidableEq b] in
theorem success_derivative (hf : Sensor f A) (i : Fin p) (m : ℕ) (X : Mat a) :
    HasDerivAt (fun t : ℝ => cross (c.success m (f (Pi.single i t)))
        (c.success m (f (Pi.single i t))) X)
      (changeMap m (Y (some i)) (Y none) X) 0 := by
  have hh := change_derivative (c.success_diff hf i m) X
  rwa [Pi.single_zero,c.success_nominal hf] at hh

end Encoding
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
