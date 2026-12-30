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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledEnclose

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing the certified radii of a block using the Simpson weights
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `sumRadii` is given by `(es.map fun e => e.rad.total).sum`. -/
def sumRadii (es : List Cell) := (es.map fun e => e.rad.total).sum

/-- `accepted` has type `Bool` in summing the certified radii of a block using the Simpson
weights. -/
def accepted (r : Row) (es : List Cell) : Bool :=
  decide (es.length = r.n) &&
  es.all (witnessed r) &&
  decide (r.lo*highScale + denominator*(6*es.length*pad) ≤ denominator*sumRadii es) &&
  decide (denominator*(sumRadii es+6*es.length*pad) ≤ r.hi*lowScale)

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}

theorem sample_length {e : Cell} (hw : Window storeFit.center storedRadius w)
    (h : witnessed r e = true) :
    (e.rad.total:ℝ) ≤ panelSpeed w e.data + 6*pad ∧
      panelSpeed w e.data ≤ e.rad.total + 6*(pad:ℝ) ∧ Minimum w r e.data := by
  simp only [witnessed,Bool.and_eq_true] at h
  obtain ⟨a,b,c⟩ := bounded_length hw h.1.1
  obtain ⟨d,f,g⟩ := bounded_length hw h.1.2
  obtain ⟨i,j,k⟩ := bounded_length hw h.2
  refine ⟨?_,?_,c,g,k⟩ <;> unfold panelSpeed Radii.total <;> push_cast <;>
    linarith only [a,b,d,f,i,j]

theorem sum_length {es : List Cell} (hw : Window storeFit.center storedRadius w)
    (h : es.all (witnessed r) = true) :
    (sumRadii es:ℝ) ≤ blockSpeed w (es.map Cell.data) + 6*es.length*pad ∧
    blockSpeed w (es.map Cell.data) ≤ sumRadii es + 6*(es.length:ℝ)*pad := by
  induction es with
  | nil => simp [sumRadii,blockSpeed]
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b,_⟩ := sample_length hw h.1
    obtain ⟨c,d⟩ := ih h.2
    have ht : sumRadii (e::es) = e.rad.total + sumRadii es := rfl
    have hb : blockSpeed w ((e::es).map Cell.data) =
        panelSpeed w e.data + blockSpeed w (es.map Cell.data) := rfl
    rw [ht,hb,List.length_cons,Nat.cast_add_one,Nat.cast_add]
    constructor <;> linarith only [a,b,c,d]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
