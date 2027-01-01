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

public import Papers.quantum_learning_and_measurement.OrderOrdinary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The unrestricted tester is normalized on every independent product
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



variable {Ω : Type} [Fintype Ω]

/-- `NormalOnChannels` is given by `∀ X Y Z : Device, Fits X → Fits Y → Fits Z → (T * tensor3 X Y
Z).trace = 1`. -/
def NormalOnChannels (T : Mat Triple) := ∀ X Y Z : Device, Fits X → Fits Y → Fits Z →
  (T * tensor3 X Y Z).trace = 1

/-- `FullTest` is given by `(∀ i, (H i).PosSemidef) ∧ NormalOnChannels (∑ i, H i)`. -/
def FullTest (H : Ω → Mat Triple) := (∀ i, (H i).PosSemidef) ∧ NormalOnChannels (∑ i, H i)

theorem restriction {T : Mat Triple} (n : NormalOnChannels T) (x y z : ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    (T * ordinary (state3 x y z)).trace = 1 := by
  rw [← product_choi]
  exact n _ _ _ (physical_qubit hx) (physical_qubit hy) (physical_qubit hz)

theorem full_domain {H : Ω → Mat Triple} (t : FullTest H) :
    Realizes (fun i => cut (H i)) jointRaw := compressed_three _ t.1 (restriction t.2)

/-- `appendPorts` is given by `(place a i.1, place b i.2)`. -/
def appendPorts (i : DoublePin) (a b : Bit) : Triple := (place a i.1, place b i.2)

/-- `joinPins` in the unrestricted tester is normalized on every independent product. -/
def joinPins : (DoublePin × Bit × Bit) ≃ Triple where
  toFun i := appendPorts i.1 i.2.1 i.2.2
  invFun j := ((pairBits j.1,pairBits j.2),low j.1,low j.2)
  left_inv := by
    rintro ⟨⟨i,j⟩,a,b⟩
    simp [appendPorts,(unpack _ _).1,(unpack _ _).2]
  right_inv := by rintro ⟨i,j⟩; simp [appendPorts,pack]

theorem expandPins (f : Triple → ℂ) :
    (∑ i, f i) = ∑ u : DoublePin, ∑ b, ∑ a, f (appendPorts u a b) := by
  rw [← joinPins.sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ => by rw [Fintype.sum_prod_type,Finset.sum_comm]; rfl

theorem triple_components (X Y Z : Device) (i j : DoublePin) (a b c d : Bit) :
    tensor3 X Y Z (appendPorts i a b) (appendPorts j c d) =
      tensor2 X Y i j * Z (a,b) (c,d) := by
  simp only [appendPorts, tensor2, tensor3, Matrix.of_apply,ports,(leading _ _).1,(leading _ _).2,
    (unpack _ _).1,topBit,botBit]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
