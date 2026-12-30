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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftCheck

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simpson weights at three spacings on the same 100,000 second record
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- Fields of `Reading` for simpson weights at three spacings on the same 100,000 second record:
`e`, `f`, `r`. -/
structure Reading where
  /-- `Reading.e` has type `Point`. -/
  e : Point
  /-- `Reading.f` has type `Point`. -/
  f : Point
  /-- `Reading.r` has type `ℕ`. -/
  r : ℕ

/-- `sample` has type `Sample` in simpson weights at three spacings on the same 100,000 second
record. -/
def sample (step : ℕ) (v : Reading × ℕ) : Sample :=
  let i := v.2
  let w := if i == 0 || i == 400 then 1 else if i / step % 2 == 1 then 4 else 2
  ⟨w, (i:ℤ)-200, v.1.e, v.1.f, v.1.r⟩

/-- `grid` is given by `(xs.zipIdx.filter fun v => v.2 % step == 0).map (sample step)`. -/
def grid (step : ℕ) (xs : List Reading) : List Sample :=
  (xs.zipIdx.filter fun v => v.2 % step == 0).map (sample step)

/-- `pairP` is given by `(a.x,a.y)`. -/
def pairP (a : Point) : ℤ × ℤ := (a.x,a.y)
/-- `knots` is given by `ps.flatMap fun p => [pairP p.a,pairP p.b,pairP p.c]`. -/
def knots (ps : List Panel) : List (ℤ × ℤ) :=
  ps.flatMap fun p => [pairP p.a,pairP p.b,pairP p.c]

/-- `expanded` in simpson weights at three spacings on the same 100,000 second record. -/
def expanded : List Reading → List (ℤ × ℤ)
  | x::y::z::xs => pairP x.e :: pairP y.e :: pairP z.e :: expanded (z::xs)
  | _ => []

theorem known_cost (xs : List Sample) (z : Four ℂ) : cost knownOnly xs z = base xs := by
  simp [cost,base,residual,eval,basis,knownOnly]

theorem known_bracket {xs : List Sample} (h : 0 < base xs) :
    Bracket knownOnly xs places places := by
  have hp : frac places = 1 := by norm_num [frac,places]
  refine ⟨h,fun z => ?_,image allZero,?_⟩ <;> simp [hp,known_cost]

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
