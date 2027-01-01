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

public import Papers.quantum_learning_and_measurement.ReceiverLimitAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adding the signed projections without losing the shared endpoints
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem pulse_charge (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (h : p.valid = true) :
    delta (directions w p.base) (p.actual δ) ≤ allowance δ * ((p.cost:ℝ)/100000) := by
  simp only [Pulse.valid,Bool.and_eq_true] at h
  have ha := signed_charge hw hd h.1.1
  have hb := signed_charge hw hd h.1.2
  have hc := signed_charge hw hd h.2
  simp only [directions,delta,Pulse.base,Pulse.actual,Pulse.cost]
  push_cast
  linarith only [ha,hb,hc]

theorem charge_all (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (h : ps.all Pulse.valid = true) :
    drift w (field δ ps) ≤ allowance δ * ((sumCost ps:ℝ)/100000) := by
  induction ps with
  | nil => simp [drift,field,sumCost]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have he : drift w (field δ (p::ps)) =
        delta (directions w p.base) (p.actual δ) + drift w (field δ ps) := rfl
    have hs : sumCost (p::ps) = p.cost + sumCost ps := rfl
    rw [he,hs,Int.cast_add]
    exact (add_le_add (pulse_charge hw hd h.1) (ih h.2)).trans_eq (by ring)

theorem valid_small (h : ps.all Pulse.valid = true) : ps.all Pulse.small = true := by
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have hh := h p hp
  simp only [Pulse.valid,Tick.valid,Bool.and_eq_true] at hh
  simp only [Pulse.small,Bool.and_eq_true]
  exact ⟨⟨hh.1.1.1,hh.1.2.1⟩,hh.2.1⟩

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
