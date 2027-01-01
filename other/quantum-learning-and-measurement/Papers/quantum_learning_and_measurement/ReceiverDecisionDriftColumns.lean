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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftInteger

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pair of free coefficients for each included time dependence
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


open scoped ComplexConjugate

/-- Fields of `Four` for A pair of free coefficients for each included time dependence: `c`, `l`,
`q`, `f`. -/
structure Four (A : Type) where
  /-- `Four.c` has type `A`. -/
  c : A
  /-- `Four.l` has type `A`. -/
  l : A
  /-- `Four.q` has type `A`. -/
  q : A
  /-- `Four.f` has type `A`. -/
  f : A

/-- `allZero` is given by `⟨zero,zero,zero,zero⟩`. -/
def allZero : Four Point := ⟨zero,zero,zero,zero⟩
/-- `image` is given by `⟨coord p.c,coord p.l,coord p.q,coord p.f⟩`. -/
def image (p : Four Point) : Four ℂ := ⟨coord p.c,coord p.l,coord p.q,coord p.f⟩
/-- `add` is given by `⟨plus p.c r.c, plus p.l r.l, plus p.q r.q, plus p.f r.f⟩`. -/
def add (p r : Four Point) : Four Point :=
  ⟨plus p.c r.c, plus p.l r.l, plus p.q r.q, plus p.f r.f⟩
/-- `mult` is given by `⟨times p b.c, times p b.l, times p b.q, times p b.f⟩`. -/
def mult (p : Point) (b : Four Point) : Four Point :=
  ⟨times p b.c, times p b.l, times p b.q, times p b.f⟩
/-- `eval` is given by `coord p.c * z.c + coord p.l * z.l + coord p.q * z.q + coord p.f * z.f`. -/
def eval (p : Four Point) (z : Four ℂ) : ℂ :=
  coord p.c * z.c + coord p.l * z.l + coord p.q * z.q + coord p.f * z.f
/-- `calcI` is given by `plus (plus (plus (times p.c r.c) (times p.l r.l)) (times p.q r.q)) (times
p.f r.f)`. -/
def calcI (p r : Four Point) : Point :=
  plus (plus (plus (times p.c r.c) (times p.l r.l)) (times p.q r.q)) (times p.f r.f)
/-- `trial` is given by `⟨coord r.c/d,coord r.l/d,coord r.q/d,coord r.f/d⟩`. -/
def trial (r : Four Point) (d : ℕ) : Four ℂ :=
  ⟨coord r.c/d,coord r.l/d,coord r.q/d,coord r.f/d⟩

theorem eval_zero (z : Four ℂ) : eval allZero z = 0 := by
  simp [eval,allZero]

theorem eval_add (p r : Four Point) (z : Four ℂ) :
    eval (add p r) z = eval p z + eval r z := by
  simp only [add,eval,coord_plus]
  ring

theorem eval_mul (s : Point) (p : Four Point) (z : Four ℂ) :
    eval (mult s p) z = coord s * eval p z := by
  simp only [mult,eval,coord_times]
  ring

theorem eval_trial (p r : Four Point) (d : ℕ) (hd : 0 < d) :
    coord (calcI p r) = d * eval p (trial r d) := by
  have hu : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [eval,trial,calcI,coord_times,coord_plus]
  field_simp

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
