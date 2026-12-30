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

public import Papers.quantum_learning_and_measurement.ReceiverFit
public import Papers.quantum_learning_and_measurement.ReceiverTimed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Directional information of an arbitrary schedule
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `panelSpeed` is given by `p.a.length w + 4*p.b.length w + p.c.length w`. -/
def panelSpeed (w : Fit) (p : Panel) :=
  p.a.length w + 4*p.b.length w + p.c.length w

/-- `blockSpeed` is given by `(ps.map (panelSpeed w)).sum`. -/
def blockSpeed (w : Fit) (ps : List Panel) := (ps.map (panelSpeed w)).sum

/-- `planValue` is given by `(g.map fun b => (visibility b.length * blockSpeed w b)^2).sum`. -/
def planValue (w : Fit) (g : List (List Panel)) :=
  (g.map fun b => (visibility b.length * blockSpeed w b)^2).sum

/-- `directions` is given by `⟨p.a.along w,p.b.along w,p.c.along w⟩`. -/
def directions (w : Fit) (p : Panel) : Orientation := ⟨p.a.along w,p.b.along w,p.c.along w⟩

theorem along_rate (w : Fit) (p : Panel) : (directions w p).rate p (probe w) = panelSpeed w p := by
  simp only [directions,Orientation.rate,Point.aligned,panelSpeed]

theorem panel_sup (o : Orientation) (w : Fit) (p : Panel) :
    |o.rate p (probe w)| ≤ panelSpeed w p := by
  have ha := abs_le.mp (o.a.maximum p.a w)
  have hb := abs_le.mp (o.b.maximum p.b w)
  have hc := abs_le.mp (o.c.maximum p.c w)
  unfold Orientation.rate panelSpeed
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem settings_sup {ps : List Panel} {y : Direction → ℝ} (h : Settings ps y) (w : Fit) :
    |y (probe w)| ≤ blockSpeed w ps := by
  induction h with
  | nil => simp [blockSpeed]
  | @cons p ps y z _ ih =>
    rw [blockSpeed,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (panel_sup z w p) ih)

theorem exact_response (w : Fit) (ps : List Panel) :
    Response (probe w) ps (blockSpeed w ps) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [blockSpeed,List.map_cons,List.sum_cons,← along_rate]
    exact .cons (directions w p) ih

theorem plan_nonneg (w : Fit) (g : List (List Panel)) : 0 ≤ planValue w g := by
  induction g with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [planValue,List.map_cons,List.sum_cons]
    exact add_nonneg (sq_nonneg _) ih

theorem Timed.directional {g : List (List Panel)} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Timed (99 / 100) g f s) (w : Fit) : Certified (planValue w g) (f (probe w)) s := by
  induction h with
  | done a => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ l r => exact l.mix r (plan_nonneg _ _) h0 h1
  | @read p ps y _ _ _ _ _ hs _ _ l r =>
    apply (l.sign r (plan_nonneg _ _)).weaken
    have hb := pow_le_pow_left₀ (abs_nonneg _) (settings_sup hs w) 2
    rw [sq_abs] at hb
    have he : planValue w (p::ps) =
        (visibility p.length * blockSpeed w p)^2 + planValue w ps := rfl
    rw [he,add_comm,visibility,mul_pow,mul_pow]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) _

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
