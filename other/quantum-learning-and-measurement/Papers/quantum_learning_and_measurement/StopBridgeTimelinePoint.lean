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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineBill

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open Prices

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m k : ℕ} {F : Set (List ℕ)} {a : ℕ → Gate E} {v : E}
  {V : List ℕ → ℝ} {l : List ℕ}

/-- The same Bellman payoffs, with the duration law restricted at this node. -/
def pointOffers (a : ℕ → Gate E) (k m : ℕ) (v : E) (D : Finset ℕ) (R : ℕ → ℝ) :=
  payoff a k m v D R '' {q | Weights D q ∧ ∃ i ∈ D, q = point i}

/-- Only extendible histories need a value. Every continuation also uses point masses. -/
structure PointBellman (a : ℕ → Gate E) (m : ℕ) (F : Set (List ℕ)) (v : E)
    (V : List ℕ → ℝ) : Prop where
  /-- `PointBellman.terminal` has type `∀ l ∈ F, V l = 0`. -/
  terminal : ∀ l ∈ F, V l = 0
  /-- `PointBellman.step` in the companion construction. -/
  step : ∀ l, (after F l).Nonempty → l ∉ F →
    IsGreatest (pointOffers a l.sum (remaining m l) v
      (possible (remaining m l) (after F l)) (fun i => V (l ++ [i]))) (V l)

variable [FiniteDimensional ℝ E]

theorem point_charges (h : Family m F) {R : ℕ → ℝ}
    (hr : ∀ i ∈ possible m F, R i = preset (fixed a) (k + i) (m - i) (suffixes F i) v) :
    pointOffers a k m v (possible m F) R = charge (fixed a) k m F v '' possible m F := by
  have he (i : ℕ) (hi : i ∈ possible m F) :
      payoff a k m v (possible m F) R (point i) = charge (fixed a) k m F v i := by
    have hm := (h.child (i:=i) ((mem h).mp hi)).2.1
    rw [point_value hi hm,hr i hi,charge]
    simp only [fixed_width]
  ext x
  constructor
  · rintro ⟨q,⟨_,i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,(he i hi).symm⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨point i,⟨point_weight hi,i,hi,rfl⟩,he i hi⟩

/-- `prescribed` is given by `preset (fixed a) l.sum (remaining m l) (after F l) v`. -/
def prescribed (a : ℕ → Gate E) (m : ℕ) (F : Set (List ℕ)) (v : E) (l : List ℕ) :=
  preset (fixed a) l.sum (remaining m l) (after F l) v

theorem prescribed_step (h : Family m F) (hl : (after F l).Nonempty) (hu : l ∉ F)
    (hv : ∀ i ∈ possible (remaining m l) (after F l),
      V (l ++ [i]) = prescribed a m F v (l ++ [i])) :
    IsGreatest (pointOffers a l.sum (remaining m l) v
      (possible (remaining m l) (after F l)) (fun i => V (l ++ [i])))
      (prescribed a m F v l) := by
  have hh := rest h hl
  have hm : 0 < remaining m l := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at hh
    have hn : [] ∈ after F l := by rw [hh.empty]; simp
    exact hu (by simpa only [after,Set.mem_ofPred_eq,List.append_nil] using hn)
  rw [point_charges hh]
  · exact first hh hm
  intro i hi
  have he : after F (l ++ [i]) = suffixes (after F l) i := by
    ext r
    simp [after,suffixes]
  rw [hv i hi,prescribed,he,remaining,remaining,List.sum_append,List.sum_singleton,Nat.sub_add_eq]

theorem prescribed_bellman (a : ℕ → Gate E) (v : E) (h : Family m F) :
    PointBellman a m F v (prescribed a m F v) := by
  constructor
  · intro l hl
    have hh := rest h (l:=l) ⟨[],by simpa only [after,Set.mem_ofPred_eq,List.append_nil]⟩
    have he : remaining m l = 0 := by rw [remaining,h.total _ hl,Nat.sub_self]
    rw [he] at hh
    rw [prescribed,he,completed hh]
  exact fun _ hl hu => prescribed_step h hl hu fun _ _ => rfl

theorem PointBellman.eq_prescribed (hv : PointBellman a m F v V) (h : Family m F)
    (hl : (after F l).Nonempty) : V l = prescribed a m F v l := by
  induction hn : remaining m l using Nat.strong_induction_on generalizing l with
  | ind n ih =>
  by_cases hu : l ∈ F
  · exact (hv.terminal l hu).trans ((prescribed_bellman a v h).terminal l hu).symm
  refine (hv.step l hl hu).unique (prescribed_step h hl hu ?_)
  intro i hi
  obtain ⟨r,hr⟩ := (eligible h hl).mp hi
  have hc : (after F (l ++ [i])).Nonempty :=
    ⟨r,by simpa only [after,Set.mem_ofPred_eq,List.append_assoc,List.singleton_append] using hr⟩
  have hp := ((rest h hl).child (i:=i) ((mem (rest h hl)).mp hi)).1
  have hb := prefix_budget h hc
  rw [List.sum_append,List.sum_singleton] at hb
  have hd : remaining m (l ++ [i]) < n := by
    rw [← hn,remaining,remaining,List.sum_append,List.sum_singleton]
    omega
  exact ih _ hd hc rfl

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
