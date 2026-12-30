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

public import Papers.quantum_learning_and_measurement.ReceiverMiddle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Endpoint certificates and a cumulative allowance for interior panels
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Fields of `Boundary` for endpoint certificates and a cumulative allowance for interior panels:
`first`, `last`. -/
structure Boundary where
  /-- `Boundary.first` has type `Ticket`. -/
  first : Ticket
  /-- `Boundary.last` has type `Ticket`. -/
  last : Ticket

/-- `credit` is given by `v.getD k 0`. -/
def credit (v : List ℕ) (k : ℕ) := v.getD k 0

/-- `Boundary.ok` has type `Bool` in endpoint certificates and a cumulative allowance for interior
panels. -/
def Boundary.ok (ds v : List ℕ) (M k : ℕ) (g : Boundary) : Bool :=
  g.first.valid (ds.take k) &&
  g.last.valid (ds.drop k) &&
  decide (g.first.ceiling ≤ credit v k) &&
  decide (credit v k + g.last.ceiling ≤ M) &&
  decide (k+1 ≥ ds.length ∨ 5 * credit v k + 92 * (ds.getD k 0)^2 ≤ 5 * credit v (k+1))

/-- `EndBounds` is given by `PriceBound (ds.take k) (credit v k) ∧ PriceBound (ds.drop k) ((M:ℝ) -
credit v k) ∧ (credit v k ≤ M) ∧ (k+1 < ds.length → (credit v k:ℝ) + 92/5 * (ds.getD k 0:ℝ)^2 ≤
credit v (k+1))`. -/
def EndBounds (ds v : List ℕ) (M k : ℕ) : Prop :=
  PriceBound (ds.take k) (credit v k) ∧
  PriceBound (ds.drop k) ((M:ℝ) - credit v k) ∧
  (credit v k ≤ M) ∧
  (k+1 < ds.length →
    (credit v k:ℝ) + 92/5 * (ds.getD k 0:ℝ)^2 ≤ credit v (k+1))

theorem Boundary.sound {ds v : List ℕ} {M k : ℕ} {g : Boundary}
    (h : g.ok ds v M k = true) : EndBounds ds v M k := by
  simp only [Boundary.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hf,hl⟩,hh⟩,he⟩,hu⟩ := h
  refine ⟨PriceBound.mono (Ticket.bound hf) (by exact_mod_cast hh),
    PriceBound.mono (Ticket.bound hl) ?_, (Nat.le_add_right _ _).trans he, ?_⟩
  · apply le_sub_iff_add_le.mpr
    rw [add_comm]
    exact_mod_cast he
  · intro hk
    have hs : 5 * (credit v k:ℝ) + 92 * (ds.getD k 0:ℝ)^2 ≤ 5 * (credit v (k+1):ℝ) := by
      exact_mod_cast (hu.resolve_left hk.not_ge)
    linarith only [hs]

/-- `segment` in endpoint certificates and a cumulative allowance for interior panels. -/
def segment (ds v : List ℕ) (M : ℕ) : ℕ → List Boundary → Bool
  | _, [] => true
  | k, g::gs => g.ok ds v M k && segment ds v M (k+1) gs

theorem segment_sound {ds v : List ℕ} {M i k : ℕ} {gs : List Boundary}
    (h : segment ds v M i gs = true) (h0 : i ≤ k) (h1 : k < i + gs.length) :
    EndBounds ds v M k := by
  induction gs generalizing i with
  | nil => simp at h1; omega
  | cons g gs ih =>
    rw [segment,Bool.and_eq_true] at h
    rcases h0.eq_or_lt with rfl|h0
    · exact Boundary.sound h.1
    rw [List.length_cons] at h1
    exact ih h.2 h0 (by omega)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
