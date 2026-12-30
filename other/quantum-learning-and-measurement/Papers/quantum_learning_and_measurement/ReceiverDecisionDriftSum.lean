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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftSample

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Accumulate signed moments of the dual directions and absolute fit errors
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


open scoped ComplexConjugate

/-- Fields of `Stats` for accumulate signed moments of the dual directions and absolute fit
errors: `ok`, `lo`, `hi`, `baseLo`, `baseHi`, `moments`. -/
structure Stats where
  /-- `Stats.ok` has type `Bool`. -/
  ok : Bool
  /-- `Stats.lo` has type `ℤ`. -/
  lo : ℤ
  /-- `Stats.hi` has type `ℕ`. -/
  hi : ℕ
  /-- `Stats.baseLo` has type `ℕ`. -/
  baseLo : ℕ
  /-- `Stats.baseHi` has type `ℕ`. -/
  baseHi : ℕ
  /-- `Stats.moments` has type `Four Point`. -/
  moments : Four Point

/-- `empty` is given by `⟨b,0,0,0,0,allZero⟩`. -/
def empty (b : Bool) : Stats := ⟨b,0,0,0,0,allZero⟩

/-- `tally` has type `Stats` in accumulate signed moments of the dual directions and absolute fit
errors. -/
def tally (p : FitData) (a : Sample) (g : Test) (s : Stats) : Stats :=
  ⟨passes p a g && s.ok,
   (times (scale a.w (starP g.y)) a.e).x + s.lo,
   a.w * g.up + s.hi,
   a.w * a.r + s.baseLo,
   a.w * (a.r+1) + s.baseHi,
   add (mult (scale a.w (starP g.y)) (basis p.m a)) s.moments⟩

/-- `run` in accumulate signed moments of the dual directions and absolute fit errors. -/
def run (p : FitData) : List Sample → List Test → Stats
  | [], [] => empty true
  | a :: xs, g :: gs => tally p a g (run p xs gs)
  | _, _ => empty false

/-- `cost` is given by `(xs.map fun a => (a.w:ℝ)*‖residual m a z‖).sum`. -/
def cost (m : Mask) (xs : List Sample) (z : Four ℂ) :=
  (xs.map fun a => (a.w:ℝ)*‖residual m a z‖).sum

/-- `base` is given by `(xs.map fun a => (a.w:ℝ)*‖coord a.e‖).sum`. -/
def base (xs : List Sample) := (xs.map fun a => (a.w:ℝ)*‖coord a.e‖).sum

theorem step (p : FitData) (a : Sample) (g : Test) (s : Stats) (z : Four ℂ) :
    ((tally p a g s).lo:ℝ) - (eval (tally p a g s).moments z).re =
    (a.w:ℝ) * (conj (coord g.y) * residual p.m a z).re +
    ((s.lo:ℝ) - (eval s.moments z).re) := by
  let t := scale a.w (starP g.y)
  have k : ((times t a.e).x : ℝ) = (coord t * coord a.e).re := by
    rw [← coord_times]
    rfl
  change (((times t a.e).x + s.lo : ℤ):ℝ) - (eval
    (add (mult t (basis p.m a)) s.moments) z).re = _
  rw [Int.cast_add,k,eval_add,eval_mul,Complex.add_re]
  simp only [t,coord_scale,coord_star,residual,mul_sub,← mul_assoc,
    Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im]
  ring

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
