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

public import Papers.quantum_learning_and_measurement.ReceiverData

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centering the quadrupole on the supplied finite field
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `Panel.x` is given by `p.a.x + 4*p.b.x + p.c.x`. -/
def Panel.x (p : Panel) := p.a.x + 4*p.b.x + p.c.x
/-- `Panel.y` is given by `p.a.y + 4*p.b.y + p.c.y`. -/
def Panel.y (p : Panel) := p.a.y + 4*p.b.y + p.c.y
/-- `Panel.rx` is given by `200*p.x - centerSum.x`. -/
def Panel.rx (p : Panel) := 200*p.x - centerSum.x
/-- `Panel.ry` is given by `200*p.y - centerSum.y`. -/
def Panel.ry (p : Panel) := 200*p.y - centerSum.y
/-- `Panel.energy` is given by `p.rx^2 + p.ry^2`. -/
def Panel.energy (p : Panel) := p.rx^2 + p.ry^2
/-- `Panel.weight` is given by `p.rx*p.x + p.ry*p.y`. -/
def Panel.weight (p : Panel) := p.rx*p.x + p.ry*p.y

/-- `Panel.small` is given by `decide (0 < p.energy) && decide (9801*p.energy ≤ 199*(spread :
ℤ))`. -/
def Panel.small (p : Panel) : Bool :=
  decide (0 < p.energy) && decide (9801*p.energy ≤ 199*(spread : ℤ))


theorem centeredX : (template.map Panel.rx).sum = 0 := by decide +kernel
theorem centeredY : (template.map Panel.ry).sum = 0 := by decide +kernel
theorem variance : (template.map Panel.energy).sum = (spread : ℤ) := by decide +kernel
theorem responseSum : 200*(template.map Panel.weight).sum = (spread : ℤ) := by decide +kernel
theorem feasible : template.all Panel.small = true := by decide +kernel
theorem spread_pos : 0 < spread := by decide +kernel
theorem comparison :
    26*upper*200^2*199*201^200 < spread*9801*200^200*25 := by decide +kernel

/-- `exposures` has type `Fin 200 → Panel` in centering the quadrupole on the supplied finite
field. -/
def exposures : Fin 200 → Panel := fun i => template.get ⟨i.val, by rw [template_size]; exact
    i.isLt⟩

theorem exposures_eq : List.ofFn exposures = template := by
  have h (l : List Panel) (n : ℕ) (e : l.length = n) :
      List.ofFn (fun i : Fin n => l.get ⟨i.val, by rw [e]; exact i.isLt⟩) = l := by
    subst n
    exact List.ofFn_get l
  exact h template 200 template_size

theorem sum_exposures (f : Panel → ℤ) :
    (∑ i, f (exposures i)) = (template.map f).sum := by
  rw [← exposures_eq, List.map_ofFn, List.sum_ofFn]
  rfl

theorem exposure_small (i : Fin 200) :
    0 < (exposures i).energy ∧ 9801*(exposures i).energy ≤ 199*(spread : ℤ) := by
  have h := feasible
  rw [← exposures_eq, List.all_eq_true] at h
  simpa only [Panel.small, Bool.and_eq_true, decide_eq_true_eq] using
    h (exposures i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
