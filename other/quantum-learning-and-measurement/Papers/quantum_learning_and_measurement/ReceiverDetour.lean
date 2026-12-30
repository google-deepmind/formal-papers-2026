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

public import Papers.quantum_learning_and_measurement.ReceiverRoute

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Checking the first departure and all possible continuations
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem turn_edge {a t : Node} {g : Landmark} {u v : List Cell} {fit : Point}
    (hn : u ≠ []) (hv : valid fit t (u ++ v) = true)
    (hc : choices a g 1 (u ++ v) = true) (hm : a.mass = t.mass) :
    let b := follow g u.length (last t u)
    b.mass = (last t u).mass ∧ (a.cost:ℝ) +
      (visibility u.length * blockSpeed fit.center (u.map Cell.data))^2 ≤ b.cost := by
  have hx := choices_hit (i := 0) (t := t) hn hc
  simp only [zero_add] at hx
  have hy := valid_mass hv (exact_response fit.center (u.map Cell.data))
  refine ⟨hx.1, Node.potential hx.2 ?_⟩
  rw [hm,hx.1]
  exact hy

theorem detour_upper {gs : List (List Panel)} {fit : Point} {a t : Node}
    {cs : List Cell} {ls : List Landmark}
    (h : Proper gs) (hm : cs.map Cell.data = gs.flatten) (hv : valid fit t cs = true)
    (hc : itinerary a cs ls = true) (ha : a.mass = t.mass)
    (hne : gs.map List.length ≠ ls.map Landmark.duration) :
    (a.cost:ℝ) + planValue fit.center gs ≤ (last t cs).cost := by
  induction gs generalizing a t cs ls with
  | nil =>
    have he : cs = [] := by simpa using hm
    subst cs
    cases ls with
    | nil => exact False.elim (hne rfl)
    | cons g ls =>
      simp only [itinerary, Bool.and_eq_true, decide_eq_true_eq, List.length_nil] at hc
      omega
  | cons p ps ih =>
    rw [Proper,List.forall_mem_cons] at h
    rw [List.flatten_cons] at hm
    obtain ⟨u,v,rfl,rfl,hw⟩ := split_panels hm
    have hn : u ≠ [] := by simpa using h.1
    cases ls with
    | nil =>
      simp [itinerary,hn] at hc
    | cons g ls =>
      rw [itinerary,Bool.and_eq_true,Bool.and_eq_true] at hc
      obtain ⟨he,hu⟩ := turn_edge hn hv hc.1.2 ha
      have ht := valid_tail hv
      have hi : ((follow g u.length (last t u)).cost:ℝ) + planValue fit.center ps ≤
          (last (last t u) v).cost := by
        by_cases hs : u.length = g.duration
        · rw [follow,ite_eq_left hs] at he ⊢
          have hct := hc.2
          rw [← hs,List.drop_left] at hct
          refine ih h.2 hw ht hct he (fun hh => hne ?_)
          rw [List.map_cons,List.map_cons,List.length_map,hs,hh]
        · rw [follow,ite_eq_right hs]
          exact plan_upper h.2 hw ht
      rw [last_append,planValue,List.map_cons,List.sum_cons,List.length_map]
      rw [planValue] at hi
      linarith only [hu,hi]

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
