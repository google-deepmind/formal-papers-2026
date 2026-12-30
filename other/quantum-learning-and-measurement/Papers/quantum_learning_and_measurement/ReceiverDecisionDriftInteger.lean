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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionThreshold

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer arithmetic for tidal samples and their dual vectors
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


open scoped ComplexConjugate

/-- `zero` is given by `⟨0,0⟩`. -/
def zero : Point := ⟨0,0⟩
/-- `realPoint` is given by `⟨i,0⟩`. -/
def realPoint (i : ℤ) : Point := ⟨i,0⟩
/-- `plus` is given by `⟨p.x+q.x,p.y+q.y⟩`. -/
def plus (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y⟩
/-- `minus` is given by `⟨p.x-q.x,p.y-q.y⟩`. -/
def minus (p q : Point) : Point := ⟨p.x-q.x,p.y-q.y⟩
/-- `times` is given by `⟨p.x*q.x-p.y*q.y,p.x*q.y+p.y*q.x⟩`. -/
def times (p q : Point) : Point := ⟨p.x*q.x-p.y*q.y,p.x*q.y+p.y*q.x⟩
/-- `scale` is given by `⟨w*p.x,w*p.y⟩`. -/
def scale (w : ℕ) (p : Point) : Point := ⟨w*p.x,w*p.y⟩
/-- `starP` is given by `⟨p.x,-p.y⟩`. -/
def starP (p : Point) : Point := ⟨p.x,-p.y⟩

@[simp] theorem coord_zero : coord zero = 0 := by apply Complex.ext <;> simp [coord,zero]
@[simp] theorem coord_real (i : ℤ) : coord (realPoint i) = i := by apply Complex.ext <;> simp
    [coord,realPoint]
@[simp] theorem coord_plus (p q : Point) : coord (plus p q) = coord p + coord q := by
  apply Complex.ext <;> simp [coord,plus]
@[simp] theorem coord_minus (p q : Point) : coord (minus p q) = coord p - coord q := by
  apply Complex.ext <;> simp [coord,minus]
@[simp] theorem coord_times (p q : Point) : coord (times p q) = coord p * coord q := by
  apply Complex.ext <;> simp [coord,times]
@[simp] theorem coord_scale (w : ℕ) (p : Point) : coord (scale w p) = w * coord p := by
  apply Complex.ext <;> simp [coord,scale]
@[simp] theorem coord_star (p : Point) : coord (starP p) = conj (coord p) := by
  apply Complex.ext <;> simp [coord,starP]

theorem power_norm (p : Point) : ‖coord p‖ = Real.sqrt p.power := by
  simpa only [sub_zero,Complex.zero_re,Complex.zero_im,length_zero,Point.amplitude]
    using point_length p 0

theorem shorter (p : Point) (r : ℕ) (h : p.power ≤ r ^ 2) : ‖coord p‖ ≤ (r : ℝ) := by
  rw [power_norm,Real.sqrt_le_iff]
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast h⟩

theorem longer (p : Point) (r : ℕ) (h : r ^ 2 ≤ p.power) : (r : ℝ) ≤ ‖coord p‖ := by
  rw [power_norm]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast h)

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
