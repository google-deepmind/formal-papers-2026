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

public import Papers.quantum_learning_and_measurement.StopBridgeTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `drawMass` in the companion construction. -/
def drawMass : Multiset ℕ → List ℕ → ℝ
  | _, [] => 1
  | B, i :: l => draw B i * drawMass (B.erase i) l

lemma draw_swap (B : Multiset ℕ) (a b : ℕ) :
    draw B a * draw (B.erase a) b = draw B b * draw (B.erase b) a := by
  by_cases he : a = b
  · rw [he]
  simp only [draw,Multiset.count_erase_of_ne he,Multiset.count_erase_of_ne (Ne.symm he)]
  by_cases ha : a ∈ B
  · by_cases hb : b ∈ B
    · rw [Multiset.card_erase_of_mem ha,Multiset.card_erase_of_mem hb]
      ring
    simp [Multiset.count_eq_zero_of_notMem hb]
  simp [Multiset.count_eq_zero_of_notMem ha]

lemma draw_permutation {l r : List ℕ} (h : l.Perm r) (B : Multiset ℕ) :
    drawMass B l = drawMass B r := by
  induction h generalizing B with
  | nil => rfl
  | cons a _ ih => rw [drawMass,drawMass,ih]
  | swap a b l =>
    simp only [drawMass,← mul_assoc]
    rw [draw_swap B b a,Multiset.erase_comm B b a]
  | trans _ _ ih kh => exact (ih B).trans (kh B)

/-- `event` is given by `if r = l then 1 else 0`. -/
def event (l r : List ℕ) : ℝ := if r = l then 1 else 0

lemma Stock.draw_event (h : Stock B t) {l : List ℕ} (hl : l ∈ t.allowed) :
    samplingFilter.evaluate t B (event l) = drawMass B l ∧ 0 < drawMass B l := by
  induction t generalizing B l with
  | endRun =>
    simp [Tree.allowed] at hl
    simp [hl,Policy.evaluate,event,drawMass]
  | node d c ih =>
    cases l with
    | nil => exact (Tree.nil_forbidden hl).elim
    | cons i l =>
      obtain ⟨hi,hh⟩ := (Tree.cons_allowed l).mp hl
      obtain ⟨he,hp⟩ := ih i (h.child hi) hh
      rw [drawMass]
      refine ⟨?_,mul_pos (draw_positive (h.available.mp hi)) hp⟩
      rw [Policy.evaluate,sum_eq_single_of_mem i hi]
      · have hh' : (fun r => event (i :: l) (i :: r)) = event l := by
          funext r
          simp [event]
        rw [hh',← he]
        rfl
      intro j _ hj
      apply mul_eq_zero_of_right
      apply Policy.evaluate_zero
      intro r _
      simp [event,hj]

theorem Stock.uniform_order (h : Stock B t) {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}
    (hp : samplingFilter.Runs t B P) :
    ∃ (record : Ω → List ℕ) (w : ℝ), 0 < w ∧ (∀ z, (record z : Multiset ℕ) = B) ∧
      ∀ l : List ℕ, (l : Multiset ℕ) = B →
        ∑ z, (if record z = l then P z 0 else 0) = w := by
  obtain ⟨record,hr,he⟩ := hp.decode
  have hx := (h.draw_event ((h B.toList).mpr (Multiset.coe_toList _))).2
  refine ⟨record,drawMass B B.toList,hx,fun z => (h _).mp (hr z),fun l hl => ?_⟩
  have hh := (he (event l)).trans (h.draw_event ((h _).mpr hl)).1
  have he' := draw_permutation (Multiset.coe_eq_coe.mp (hl.trans (Multiset.coe_toList _).symm)) B
  simpa only [event,mul_ite,mul_zero,mul_one] using hh.trans he'

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
