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

public import Papers.quantum_learning_and_measurement.DustTally

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cubic impulse at any point in a panel, with the previous velocity included
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `cubic` is given by `p + 6*a*t + (-9*a+12*b-3*c)*t^2 + (4*a-8*b+4*c)*t^3`. -/
def cubic (p a b c : ℤ) (t : ℝ) : ℝ :=
  p + 6*a*t + (-9*a+12*b-3*c)*t^2 + (4*a-8*b+4*c)*t^3

/-- `accumulated` is given by `⟨cubic z.x p.a.x p.b.x p.c.x t,cubic z.y p.a.y p.b.y p.c.y t⟩`. -/
def accumulated (z : Point) (p : Panel) (t : ℝ) : ℂ :=
  ⟨cubic z.x p.a.x p.b.x p.c.x t,cubic z.y p.a.y p.b.y p.c.y t⟩

theorem cubic_rate (p a b c : ℤ) (s : ℝ) : HasDerivAt (cubic p a b c)
    (6*((1-s)*(1-2*s)*a+4*s*(1-s)*b+s*(2*s-1)*c)) s := by
  have h := hasDerivAt_id' s
  have hc := ((((h.const_mul (6*a:ℝ)).const_add (p:ℝ)).fun_add
      ((h.pow 2).const_mul (-9*a+12*b-3*c:ℝ))).fun_add
      ((h.pow 3).const_mul (4*a-8*b+4*c:ℝ)))
  convert hc using 1
  · rfl
  · norm_num
    ring

theorem accumulated_rate (z : Point) (p : Panel) (t : ℝ) :
    HasDerivAt (accumulated z p) ((6:ℝ) • arc p t) t := by
  have h := (cubic_rate z.x p.a.x p.b.x p.c.x t).ofReal_comp.fun_add
    ((cubic_rate z.y p.a.y p.b.y p.c.y t).ofReal_comp.mul_const Complex.I)
  convert h using 1
  · funext u
    exact Complex.mk_eq_add_mul_I _ _
  · simp only [arc,pair,Complex.real_smul]
    push_cast
    ring

theorem start (z : Point) (p : Panel) : accumulated z p 0 = pair z := by
  simp [accumulated,Complex.mk_eq_add_mul_I,cubic,pair]

theorem end_point (z : Point) (p : Panel) : accumulated z p 1 = pair (advancePoint z p) := by
  simp only [accumulated,Complex.mk_eq_add_mul_I,cubic,pair,advancePoint]
  push_cast
  ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
