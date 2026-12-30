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

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniqueness of the optimal sample orientations up to sign
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `Axis.reverse` has type `Axis` in uniqueness of the optimal sample orientations up to sign. -/
def Axis.reverse (z : Axis) : Axis where
  x := -z.x
  y := -z.y
  valid := by simpa only [neg_sq] using z.valid

/-- `Orientation.reverse` is given by `⟨o.a.reverse,o.b.reverse,o.c.reverse⟩`. -/
def Orientation.reverse (o : Orientation) : Orientation :=
  ⟨o.a.reverse,o.b.reverse,o.c.reverse⟩

theorem Orientation.reverse_rate (o : Orientation) (p : Panel) (d : Direction) :
    o.reverse.rate p d = -o.rate p d := by
  simp only [Orientation.reverse,Orientation.rate,Axis.reverse,Axis.rate]
  ring

theorem Axis.unique_along {w : Fit} {p : Point} (z : Axis) (hp : 0 < p.length w)
    (he : z.rate p (probe w) = p.length w) : z = p.along w := by
  rw [Axis.rate_probe] at he
  have ha := mul_le_mul_of_nonneg_right z.valid (sq_nonneg (p.length w))
  have hb := congrArg (fun x => x*p.length w) he
  have hs : (z.x*p.length w-p.dx w)^2 + (z.y*p.length w-p.dy w)^2 ≤ 0 := by
    nlinarith only [ha,hb,p.length_sq w]
  have hx : z.x = p.dx w / p.length w := by
    apply (eq_div_iff hp.ne').mpr
    nlinarith only [hs,sq_nonneg (z.y*p.length w-p.dy w)]
  have hy : z.y = p.dy w / p.length w := by
    apply (eq_div_iff hp.ne').mpr
    nlinarith only [hs,sq_nonneg (z.x*p.length w-p.dx w)]
  cases z
  simp only [Point.along,Axis.mk.injEq]
  exact ⟨hx,hy⟩

theorem Orientation.unique_along {w : Fit} {p : Panel} (o : Orientation)
    (hp : Separated w p) (he : o.rate p (probe w) = panelSpeed w p) :
    o = directions w p := by
  have ha := (le_abs_self _).trans (o.a.maximum p.a w)
  have hb := (le_abs_self _).trans (o.b.maximum p.b w)
  have hc := (le_abs_self _).trans (o.c.maximum p.c w)
  unfold Orientation.rate panelSpeed at he
  have h1 := o.a.unique_along hp.1 (by linarith only [he,ha,hb,hc])
  have h2 := o.b.unique_along hp.2.1 (by linarith only [he,ha,hb,hc])
  have h3 := o.c.unique_along hp.2.2 (by linarith only [he,ha,hb,hc])
  cases o
  simp only [directions,Orientation.mk.injEq]
  exact ⟨h1,h2,h3⟩

theorem Orientation.unique_axis {w : Fit} {p : Panel} (o : Orientation)
    (hp : Separated w p) (he : |o.rate p (probe w)| = panelSpeed w p) :
    o = directions w p ∨ o.reverse = directions w p := by
  rcases le_total 0 (o.rate p (probe w)) with h|h
  · rw [abs_of_nonneg h] at he
    exact .inl (o.unique_along hp he)
  · rw [abs_of_nonpos h] at he
    exact .inr (o.reverse.unique_along hp ((o.reverse_rate _ _).trans he))

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
