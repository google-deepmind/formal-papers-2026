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

public import Papers.quantum_learning_and_measurement.ReceiverNonzero
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Directional derivatives of the physical choices of axes
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `moveFit` is given by `(w.1 - d.plus*t, w.2 - d.cross*t)`. -/
def moveFit (w : Fit) (d : Direction) (t : ℝ) : Fit :=
  (w.1 - d.plus*t, w.2 - d.cross*t)

theorem move_zero (w : Fit) (d : Direction) : moveFit w d 0 = w := by simp [moveFit]

theorem continuous_move (w : Fit) (d : Direction) : Continuous (moveFit w d) :=
  (continuous_const.sub (continuous_const.mul continuous_id)).prodMk
    (continuous_const.sub (continuous_const.mul continuous_id))

variable {w : Fit} {d : Direction}

theorem Point.variation {p : Point} (hp : 0 < p.length w) (hd : d.signal = 0) :
    HasDerivAt (fun t => p.length (moveFit w d t)) ((p.along w).rate p d) 0 := by
  have hx : HasDerivAt (fun t => p.dx (moveFit w d t)) d.plus 0 := by
    simpa only [moveFit,Point.dx,neg_neg,mul_one] using
      ((((hasDerivAt_id' (0 : ℝ)).const_mul d.plus).const_sub w.1).const_sub (p.x:ℝ))
  have hy : HasDerivAt (fun t => p.dy (moveFit w d t)) d.cross 0 := by
    simpa only [moveFit,Point.dy,neg_neg,mul_one] using
      ((((hasDerivAt_id' (0 : ℝ)).const_mul d.cross).const_sub w.2).const_sub (p.y:ℝ))
  have hn : p.dx (moveFit w d 0)^2 + p.dy (moveFit w d 0)^2 ≠ 0 := by
    rw [move_zero,← p.length_sq]; positivity
  have hv := ((hx.fun_pow 2).fun_add (hy.fun_pow 2)).sqrt hn
  simp only [move_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hv
  change HasDerivAt (fun t => p.length (moveFit w d t))
    ((2*p.dx w*d.plus+2*p.dy w*d.cross)/(2*p.length w)) 0 at hv
  have he : ((p.along w).rate p d) =
      (2*p.dx w*d.plus+2*p.dy w*d.cross)/(2*p.length w) := by
    simp only [Axis.rate,Point.along,hd,zero_mul,zero_add]
    field_simp
  rw [he]
  exact hv

/-- `responseAt` is given by `(directions w p).rate p d`. -/
def responseAt (w : Fit) (d : Direction) (p : Panel) :=
  (directions w p).rate p d

theorem panel_variation {p : Panel} (hp : Separated w p) (hd : d.signal = 0) :
    HasDerivAt (fun t => panelSpeed (moveFit w d t) p) (responseAt w d p) 0 :=
  ((Point.variation hp.1 hd).fun_add ((Point.variation hp.2.1 hd).const_mul (4:ℝ))).fun_add
    (Point.variation hp.2.2 hd)

/-- `alignedRate` is given by `(ps.map (responseAt w d)).sum`. -/
def alignedRate (w : Fit) (d : Direction) (ps : List Panel) :=
  (ps.map (responseAt w d)).sum

theorem block_variation {ps : List Panel} (hp : ∀ p ∈ ps, Separated w p)
    (hd : d.signal = 0) :
    HasDerivAt (fun t => blockSpeed (moveFit w d t) ps) (alignedRate w d ps) 0 := by
  induction ps with
  | nil =>
    simp only [blockSpeed,alignedRate,List.map_nil,List.sum_nil]
    exact hasDerivAt_const _ _
  | cons p ps ih =>
    simp only [blockSpeed,alignedRate,List.map_cons,List.sum_cons]
    exact (panel_variation (hp p List.mem_cons_self) hd).fun_add
      (ih (fun q h => hp q (List.mem_cons_of_mem p h)))

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
