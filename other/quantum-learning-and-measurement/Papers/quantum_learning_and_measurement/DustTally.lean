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

public import Papers.quantum_learning_and_measurement.DustFocusing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An integer recursion for the integral of the squared impulse
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `cost` is given by `(840*n-420)*p^2 + (420*n-280)*(2*p*a) + (280*n-210)*(a^2+2*p*b) +
(210*n-168)*(2*a*b+2*p*c) + (168*n-140)*(b^2+2*a*c) + (140*n-120)*(2*b*c) + (120*n-105)*c^2`. -/
def cost (n p a b c : ℤ) : ℤ :=
  (840*n-420)*p^2 +
  (420*n-280)*(2*p*a) +
  (280*n-210)*(a^2+2*p*b) +
  (210*n-168)*(2*a*b+2*p*c) +
  (168*n-140)*(b^2+2*a*c) +
  (140*n-120)*(2*b*c) +
  (120*n-105)*c^2

/-- `axisCost` is given by `cost n p (6*a) (-9*a+12*b-3*c) (4*a-8*b+4*c)`. -/
def axisCost (n p a b c : ℤ) : ℤ := cost n p (6*a) (-9*a+12*b-3*c) (4*a-8*b+4*c)

/-- `charge` is given by `axisCost n z.x p.a.x p.b.x p.c.x + axisCost n z.y p.a.y p.b.y p.c.y`. -/
def charge (n : ℕ) (z : Point) (p : Panel) : ℤ :=
  axisCost n z.x p.a.x p.b.x p.c.x + axisCost n z.y p.a.y p.b.y p.c.y

/-- `advancePoint` is given by `⟨z.x+p.a.x+4*p.b.x+p.c.x,z.y+p.a.y+4*p.b.y+p.c.y⟩`. -/
def advancePoint (z : Point) (p : Panel) : Point :=
  ⟨z.x+p.a.x+4*p.b.x+p.c.x,z.y+p.a.y+4*p.b.y+p.c.y⟩

/-- `tally` in an integer recursion for the integral of the squared impulse. -/
def tally : List Panel → Point → ℤ
  | [], _ => 0
  | p::ps,z => charge (ps.length+1) z p + tally ps (advancePoint z p)

/-- `energyInteger` is given by
`297168167368505101035737740652737017834762312879705324000000000000`. -/
def energyInteger : ℤ := 297168167368505101035737740652737017834762312879705324000000000000

theorem exact_tally : tally template ⟨0,0⟩ = energyInteger := by decide +kernel

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
