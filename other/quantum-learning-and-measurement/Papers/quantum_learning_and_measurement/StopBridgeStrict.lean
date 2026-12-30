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

public import Papers.quantum_learning_and_measurement.StopBridgeTangent

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

@[simp] lemma totalRoot_empty (L : ℕ) : totalRoot L 0 = 0 := by
  simp [totalRoot,spanSum,levels,tall]

lemma erase_strict (hp : Positive B) (hc : Cap B L) (ha : a ∈ B) (hb : b ∈ B)
    (hab : a < b) (hi : i ∈ B) :
    totalRoot L (B.erase i) ^ 2 < tangent L B (levels (B.erase i)) := by
  have hl := hab.trans_le (hc b hb)
  obtain ⟨h1,h2⟩ := levels_split ha hb hab
  have h0 : 0 < levels B 0 := h1.trans_le (levels_mono B (Nat.zero_le a))
  apply tangent_strict (levels_nonneg _) (levels_erase_le hi) ((Nat.zero_le a).trans_lt hl) hl h0 h1
  rw [levels_erase hi,levels_erase hi,levels_zero hp,show mark i 0 = 1 by simp [mark,hp i hi]]
  unfold mark
  split <;> intro he <;> linarith

namespace Stock

lemma upper (h : Stock B t) (hc : Cap B L) : t.stopped ≤ totalRoot L B ^ 2 := by
  induction t generalizing B with
  | endRun => rw [Tree.stop_value]; exact sq_nonneg _
  | node d c ih =>
    obtain ⟨q,hq,he⟩ := Tree.bellman d c (h.limit hc)
    rw [h.choices] at hq he
    rw [he,← hq.tangent_sum]
    refine add_le_add (tangent_bound hq.reach_nonneg hq.covered L) (sum_le_sum ?_)
    intro i hi
    have hb := Multiset.mem_toFinset.mp hi
    exact mul_le_mul_of_nonneg_left ((ih i (h.child (h.available.mpr hb)) (hc.erase i)).trans
      (tangent_bound (levels_nonneg _) (levels_erase_le hb) L)) (hq.nonneg i hi)

lemma strict (h : Stock B t) (hc : Cap B L) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) :
    t.stopped < totalRoot L B ^ 2 := by
  cases t with
  | endRun => simp [h.empty] at ha
  | node d c =>
    obtain ⟨q,hq,he⟩ := Tree.bellman d c (h.limit hc)
    rw [h.choices] at hq he
    rw [he,← hq.tangent_sum]
    have hs (i) (hi : i ∈ B.toFinset) :
        (c i).stopped < tangent L B (levels (B.erase i)) := by
      have hm := Multiset.mem_toFinset.mp hi
      exact ((h.child (h.available.mpr hm)).upper (hc.erase i)).trans_lt
        (erase_strict h.positive hc ha hb hab hm)
    obtain ⟨i,hi,hp⟩ := hq.positive
    exact add_lt_add_of_le_of_lt (tangent_bound hq.reach_nonneg hq.covered L)
      (sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hs j hj).le (hq.nonneg j hj))
        ⟨i,hi,mul_lt_mul_of_pos_left (hs i hi) hp⟩)

lemma pair_gain (h : Stock B t) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) :
    energy B + a * ((b:ℝ) - a) / 2 ≤ t.stopped := by
  cases t with
  | endRun => simp [h.empty] at ha
  | node d c =>
    have ha' := h.available.mpr ha
    have hb' := h.available.mpr hb
    refine le_trans ?_ (Tree.mix (c:=c) ha' hb' hab)
    linarith [(h.child ha').cost, (h.child hb').cost,energy_erase ha,energy_erase hb]

lemma strict_gain (h : Stock B t) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) :
    t.declared < t.stopped := by
  rw [h.fixed_cost]
  have hp : (0:ℝ) < a := Nat.cast_pos.mpr (h.positive a ha)
  have hh : (0:ℝ) < b - (a:ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hab)
  exact (lt_add_of_pos_right _ (by positivity)).trans_le (h.pair_gain ha hb hab)

end Stock

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
