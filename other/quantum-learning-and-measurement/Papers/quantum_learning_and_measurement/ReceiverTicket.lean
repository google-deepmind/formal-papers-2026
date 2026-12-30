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

public import Papers.quantum_learning_and_measurement.ReceiverEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Checking a proposed list of positive weights
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `checks` in checking a proposed list of positive weights. -/
def checks (t j : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | x::xs, w::ws => quote t j x w && checks t j xs ws
  | _, _ => false

theorem weights_ok {t j : ℕ} {n : ℕ} (d w : Fin n → ℕ)
    (h : checks t j (List.ofFn d) (List.ofFn w) = true) :
    ∀ i, quote t j (d i) (w i) = true := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,checks,Bool.and_eq_true] at h
    exact Fin.cases h.1 (ih _ _ h.2)

/-- Fields of `Ticket` for checking a proposed list of positive weights: `t`, `j`, `ceiling`,
`weights`. -/
structure Ticket where
  /-- `Ticket.t` has type `ℕ`. -/
  t : ℕ
  /-- `Ticket.j` has type `ℕ`. -/
  j : ℕ
  /-- `Ticket.ceiling` has type `ℕ`. -/
  ceiling : ℕ
  /-- `Ticket.weights` has type `List ℕ`. -/
  weights : List ℕ

/-- `Ticket.valid` has type `Bool` in checking a proposed list of positive weights. -/
def Ticket.valid (a : Ticket) (ds : List ℕ) : Bool :=
  decide (0 < a.t) &&
  decide (a.weights.length = ds.length) &&
  decide (a.weights.sum = a.t) &&
  checks a.t a.j ds a.weights &&
  decide (a.j * (a.weights.map (charge a.t)).prod ≤ a.ceiling * (10000*a.t)^ds.length)

theorem of_length {α : Type} {n : ℕ} {xs : List α} (h : xs.length = n) :
    ∃ w : Fin n → α, List.ofFn w = xs := by
  subst n
  exact ⟨xs.get,List.ofFn_get xs⟩

theorem Ticket.bound {a : Ticket} {ds : List ℕ} (h : a.valid ds = true) :
    PriceBound ds (a.ceiling:ℝ) := by
  intro n d hd b hb
  subst ds
  simp only [Ticket.valid,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn] at h
  obtain ⟨⟨⟨⟨ht,hl⟩,hs⟩,hc⟩,hp⟩ := h
  obtain ⟨w,hw⟩ := of_length hl
  rw [← hw,List.map_ofFn,List.prod_ofFn] at hp
  rw [← hw,List.sum_ofFn] at hs
  rw [← hw] at hc
  exact quoted_bound ht hs (weights_ok d w hc) hp b hb

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
