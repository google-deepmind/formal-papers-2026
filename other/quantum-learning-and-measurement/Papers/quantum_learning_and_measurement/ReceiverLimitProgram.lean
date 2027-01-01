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

public import Papers.quantum_learning_and_measurement.ReceiverLimitChange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A legal final sign with an exactly computed slope on the perturbed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

/-- `trial` is given by `whole (ps.map Pulse.entry) d / axisScale + d.signal * (allowance δ *
(sumMass ps:ℝ) / axisScale^2)`. -/
def trial (ps : List Pulse) (δ : ℝ) (d : Direction) :=
  whole (ps.map Pulse.entry) d / axisScale +
    d.signal * (allowance δ * (sumMass ps:ℝ) / axisScale^2)

theorem implement (h : p.small = true) (δ : ℝ) :
    ∃ z, ∀ d, rate (0,0) z (p.actual δ) d =
      p.entry.value d / axisScale + d.signal*(allowance δ * (p.mass:ℝ) / axisScale^2) := by
  simp only [Pulse.small,Bool.and_eq_true] at h
  let z : Orientation := ⟨orient p.a h.1.1,orient p.b h.1.2,orient p.c h.2⟩
  refine ⟨z,fun d => ?_⟩
  have hs : shift (0,0) d = d := by simp [shift]
  rw [split_rate,hs]
  have hn : z.rate (p.actual δ).old d = p.entry.value d / axisScale := by
    simp only [z,Orientation.rate,orient,Point.orient_rate,Pulse.actual,Pulse.base,
      Entry.value,Entry.dot,Entry.x,Entry.y,Pulse.entry,Point.coefficient]
    push_cast
    ring
  rw [hn]
  simp only [z,delta,Pulse.actual,projected_power,Pulse.mass]
  push_cast
  ring

theorem trial_program (δ : ℝ) (h : ps.all Pulse.small = true) :
    Program arbitrary (0,0) (field δ ps) (trial ps δ) := by
  induction ps with
  | nil =>
    have he : trial [] δ = fun _ => 0 := by funext d; simp [trial,whole,sumMass]
    rw [he]
    exact .nil
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨z,hz⟩ := implement h.1 δ
    have he : trial (p::ps) δ = fun d => rate (0,0) z (p.actual δ) d + trial ps δ d := by
      funext d
      rw [hz]
      have ht : whole ((p::ps).map Pulse.entry) d = p.entry.value d + whole (ps.map Pulse.entry) d
          := by
        simp only [whole,Entry.value,List.map_cons,List.sum_cons]
        push_cast
        ring
      unfold trial
      rw [ht]
      simp only [sumMass,List.map_cons,List.sum_cons,Int.cast_add]
      ring
    rw [he]
    exact .cons z trivial (ih h.2)

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
