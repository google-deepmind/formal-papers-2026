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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiPanel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The sign of the slope change in an entire block
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- Fields of `Limits` for the sign of the slope change in an entire block: `l`, `u`. -/
structure Limits where
  /-- `Limits.l` has type `ℤ`. -/
  l : ℤ
  /-- `Limits.u` has type `ℤ`. -/
  u : ℤ

/-- `checkOne` is given by `fs.all Frame.ok && decide (0 < z.l) && decide (bottom fs = z.l) &&
decide (ceiling fs = z.u)`. -/
def checkOne (z : Limits) (fs : List Frame) : Bool :=
  fs.all Frame.ok && decide (0 < z.l) &&
  decide (bottom fs = z.l) && decide (ceiling fs = z.u)

/-- `lo` is given by `r.left * (z.l*unit)`. -/
def lo (r : Row) (z : Limits) := r.left * (z.l*unit)
/-- `hi` is given by `r.right * (z.u*unit)`. -/
def hi (r : Row) (z : Limits) := r.right * (z.u*unit)

/-- `gain` is given by `original w ps * (visibility ps.length * drift w ps)`. -/
def gain (w : Fit) (ps : List Sample) :=
  original w ps * (visibility ps.length * drift w ps)

variable {w : Fit} {r : Row} {fs : List Frame} {v : ℝ} {z : Limits}

theorem scale_gain (w : Fit) (ps : List Sample) :
    gain w ps = weight w ps * drift w ps * reference := by
  unfold gain weight original
  have hr := reference_pos.ne'
  field_simp

theorem block_gain (hw : Window storeFit.center storedRadius w) (hc : checkOne z fs = true)
    (h : Envelope w r (old (series v fs))) :
    lo r z * reference^2 ≤ gain w (series v fs) ∧ gain w (series v fs) ≤ hi r z * reference^2 := by
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ha,hp⟩,hx⟩,hy⟩ := hc
  obtain ⟨hl,hu⟩ := block_read hw ha v
  rw [hx] at hl
  rw [hy] at hu
  have hr := reference_pos
  have hh : 0 ≤ (z.l:ℝ) * unit * reference := by unfold unit; positivity
  obtain ⟨hg,hc,hd⟩ := weight_bounds h
  have ha' := mul_le_mul hc hl hh hg
  have hb' := mul_le_mul hd hu (hh.trans hl) (hg.trans hd)
  rw [scale_gain,lo,hi]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right ha' hr.le,
    mul_le_mul_of_nonneg_right hb' hr.le]

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
