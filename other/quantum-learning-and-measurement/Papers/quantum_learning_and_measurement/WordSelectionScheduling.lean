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

public import Papers.quantum_learning_and_measurement.WordSelectionMenu

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single choice of settings for every occurrence of the same slot
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}

variable {L : Menu B} (F : Local L) (O : Scheduler slots α) {s m : ℕ}

/-- `Local.weight` is given by `L.value q i (F.find q i)`. -/
def Local.weight (q : ℝ) (i : ι) : ℝ := L.value q i (F.find q i)

lemma Local.good (q : ℝ) (i : ι) : 0 ≤ F.weight q i := by
  obtain ⟨a,ha,hx,hc⟩ := L.idle i
  have hv := F.best q i a ha
  rwa [Menu.value, hx, hc, mul_zero, sub_zero] at hv

/-- `Local.word` is given by `O.pick (F.weight q)`. -/
def Local.word (q : ℝ) : Ω := O.pick (F.weight q)

/-- `Local.signal` is given by `∑ i ∈ slots (F.word O q), L.x i (F.find q i)`. -/
def Local.signal (q : ℝ) := ∑ i ∈ slots (F.word O q), L.x i (F.find q i)
/-- `Local.loss` is given by `∑ i ∈ slots (F.word O q), L.c i (F.find q i)`. -/
def Local.loss (q : ℝ) := ∑ i ∈ slots (F.word O q), L.c i (F.find q i)

/-- `Local.solve` in A single choice of settings for every occurrence of the same slot. -/
def Local.solve : Scheme ℝ where
  x := F.signal O
  cost := F.loss O
  ask := id
  nonneg q := Finset.sum_nonneg fun i _ => (L.bounds i _ (F.mem q i)).1
  start := by
    change 0 ≤ F.signal O 0
    apply Finset.sum_nonneg
    intro i _
    simpa [Local.weight, Menu.value] using F.good 0 i

lemma Local.cost (q : ℝ) (hm : ∀ w, (slots w).card ≤ m) :
    F.loss O q ≤ 6 * m := by
  calc
    _ ≤ ∑ _i ∈ slots (F.word O q), (6:ℝ) :=
      Finset.sum_le_sum fun i _ => (L.bounds i _ (F.mem q i)).2
    _ = 6 * (slots (F.word O q)).card := by simp [mul_comm]
    _ ≤ _ := by gcongr; exact hm _

lemma Local.compare (q : ℝ) (w : Ω) (b : ∀ i : slots w, B i)
    (hb : ∀ i : slots w, b i ∈ L.K i) :
    α * ((∑ i : slots w, L.x i (b i)) - q * ∑ i : slots w, L.c i (b i)) ≤ F.signal O q - q *
        F.loss O q := by
  have hh := O.works (F.weight q) (F.good q) w
  refine le_trans ?_ (hh.trans_eq ?_)
  · rw [← Finset.sum_coe_sort (slots w) (F.weight q), Finset.mul_sum _ _ q,
      ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => F.best q i (b i) (hb i))
      O.range.1
  · simp only [Local.signal, Local.loss, Local.word, Local.weight, Menu.value,
      Finset.mul_sum, Finset.sum_sub_distrib]

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
