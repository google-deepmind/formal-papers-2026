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

public import Papers.quantum_learning_and_measurement.StopBridgeMidpoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Tree

/-- `Bounded` is given by `∀ l ∈ t.allowed, ∀ i ∈ l, i ≤ L`. -/
def Bounded (L : ℕ) (t : Tree) := ∀ l ∈ t.allowed, ∀ i ∈ l, i ≤ L

lemma declared_nonneg (t : Tree) : 0 ≤ t.declared := by
  obtain ⟨l,_,he⟩ := t.declared_max.1
  rw [← he,← energy_list]
  exact energy_nonneg _

lemma length_square {l : List ℕ} (h : l ∈ t.allowed) (hi : i ∈ l) :
    (i:ℝ)^2 ≤ t.declared := by
  have hh : (i:ℝ)^2 ≤ energy l := (le_add_of_nonneg_right
    (energy_nonneg ((l:Multiset ℕ).erase i))).trans_eq (energy_erase (Multiset.mem_coe.mpr hi))
  rw [energy_list] at hh
  exact hh.trans (t.declared_max.2 ⟨l,h,rfl⟩)

lemma capped (t : Tree) : Bounded ⌊√t.declared⌋₊ t :=
  fun _ hl _ hi => Nat.le_floor (Real.le_sqrt_of_sq_le (length_square hl hi))

lemma Bounded.last {d : Choices} {c : ℕ → Tree} (h : Bounded L (.node d c)) :
    d.last ≤ L := by
  obtain ⟨l,hl⟩ := (c d.last).active
  exact h _ ((cons_allowed _).mpr ⟨d.last_mem,hl⟩) _ List.mem_cons_self

lemma Bounded.child {d : Choices} {c : ℕ → Tree} (h : Bounded L (.node d c))
    (hi : i ∈ d.set) : Bounded L (c i) :=
  fun _ hl _ hj => h _ ((cons_allowed _).mpr ⟨hi,hl⟩) _ (List.mem_cons_of_mem _ hj)

lemma Whole.bound (ht : Whole m t) (hb : Bounded L t) {x : ℝ} (hx : 0 ≤ x) :
    t.stopped ≤ shifted L x * (t.declared + x*m) := by
  induction t generalizing m with
  | endRun =>
    rw [stop_value,Tree.declared]
    exact mul_nonneg (shifted_nonneg _ hx) (by positivity)
  | node d c ih =>
    obtain ⟨q,hq,he⟩ := bellman d c hb.last
    have hp := shifted_nonneg L hx
    rw [he]
    refine le_trans (add_le_add (d.block_cost hq hx hb.last) le_rfl) ?_
    rw [Finset.mul_sum,← sum_add_distrib]
    conv_rhs => rw [← hq.average (shifted L x * ((node d c).declared + x*m))]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi',hh⟩ := ht.child hi
    have h1 := mul_le_mul_of_nonneg_left (ih i hh (hb.child hi)) (hq.nonneg i hi)
    rw [Nat.cast_sub hi'] at h1
    have h2 := mul_le_mul_of_nonneg_left (declared_child (c:=c) hi)
      (mul_nonneg (hq.nonneg i hi) hp)
    linarith

lemma Whole.upper (h : Whole m t) {x : ℝ} (hx : 0 ≤ x) :
    t.stopped ≤ shifted ⌊√t.declared⌋₊ x * (t.declared + x*m) := h.bound t.capped hx

lemma Whole.ratio_le (h : Whole m t) (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    t.ratio ≤ shifted ⌊√t.declared⌋₊ x * (1 + x*m / t.declared) := by
  have hp := (Nat.cast_pos.mpr hm).trans_le h.declared
  rw [ratio,div_le_iff₀ hp,mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  exact h.upper hx

end Tree

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
