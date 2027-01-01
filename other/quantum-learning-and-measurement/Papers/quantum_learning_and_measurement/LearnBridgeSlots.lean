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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinLab

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform approximation of a list of isolated spin windows
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- Fields of `Slot` for uniform approximation of a list of isolated spin windows: `left`,
`right`, `ordered`, `axis`, `side`, `envelope`, `legal`. -/
structure Slot where
  /-- `Slot.left` has type `ℝ`. -/
  left : ℝ
  /-- `Slot.right` has type `ℝ`. -/
  right : ℝ
  /-- `Slot.ordered` has type `left ≤ right`. -/
  ordered : left ≤ right
  /-- `Slot.axis` has type `Fin 3`. -/
  axis : Fin 3
  /-- `Slot.side` has type `Bool`. -/
  side : Bool
  /-- `Slot.envelope` has type `ℝ → ℝ`. -/
  envelope : ℝ → ℝ
  /-- `Slot.legal` has type `Envelope envelope`. -/
  legal : Envelope envelope

/-- `ideal` in uniform approximation of a list of isolated spin windows. -/
def ideal (M : Bath E a) (x : ℝ) : List Slot → Op E
  | [] => 1
  | w::ws => signed w.side
      (channel (focus M w.axis (modulate x w.envelope)) w.left w.right)
      (channel (focus M w.axis (modulate (-x) w.envelope)) w.left w.right)
      (ideal M x ws)

theorem ideal_norm (M : Bath E a) (hx : |x| ≤ 1) (ws : List Slot) :
    ‖ideal M x ws‖ ≤ 1 := by
  induction ws with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons w ws ih =>
    have hh (z) (hz : |z| ≤ 1) :=
      channel_norm (focus_generator M w.axis (envelope_modulate hz w.legal))
        (focus_skew _ _ _) w.ordered
    exact (signed_bound w.side (hh _ hx) (hh (-x) (by rwa [abs_neg])) _).trans ih

/-- Fits in uniform approximation of a list of isolated spin windows. -/
inductive Fits (a x : ℝ) : {l r : ℝ} → Lab l r → List Slot → ℝ → Prop
  | finish {l r δ : ℝ} (hlr : l ≤ r) (hd : 0 ≤ δ) : Fits a x (Lab.finish hlr) [] δ
  | skip {l b r δ ε : ℝ} {p : Path l b} {L : Lab b r} {ws : List Slot}
      (hp : Tracks a 0 quiet p δ) (ht : Fits a x L ws ε) :
      Fits a x (Lab.skip p L) ws (δ+ε)
  | mark {w : Slot} {r δ ε : ℝ} {p q : Path w.left w.right} {L : Lab w.right r} {ws : List Slot}
      (hp : Tracks a w.axis (modulate x w.envelope) p δ)
      (hq : Tracks a w.axis (modulate (-x) w.envelope) q δ)
      (ht : Fits a x L ws ε) :
      Fits a x (Lab.mark w.side p q L) (w::ws) (δ+ε)

theorem Fits.bound {L : Lab l r} {ws : List Slot} {δ : ℝ} (h : Fits a x L ws δ)
    (hx : |x| ≤ 1) (M : Bath E a) : ‖L.score M - ideal M x ws‖ ≤ δ := by
  induction h with
  | finish _ hd => simpa [Lab.score, ideal] using hd
  | @skip l b r δ ε p L ws hp _ ih =>
    rw [Lab.score]
    have he := discard_diff (p.bound M) (ideal_norm M hx ws)
      (hp.bound quiet_envelope M) ih
    rwa [quiet_discard M p.ordered] at he
  | @mark w r δ ε p q L ws hp hq _ ih =>
    exact signed_diff w.side (p.bound M) (q.bound M) (ideal_norm M hx ws)
      (hp.bound (envelope_modulate hx w.legal) M)
      (hq.bound (envelope_modulate (by rwa [abs_neg]) w.legal) M) ih


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
