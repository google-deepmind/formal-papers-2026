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

public import Papers.quantum_learning_and_measurement.BlockTester
public import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Causality at the last output

The operational hypothesis compares **probabilities**. For the event that i
finishes before j and l, jointly with a private flag 0 ≤ M ≤ I on i, changing
the final-output completions on j and l does not change this probability.
Only Hermitian perturbations in the allowed ball occur in this hypothesis.

After taking mixed differences, three separate span arguments yield an identity
for arbitrary complex insertions, including the possibly nonphysical one at i.
Undoing the global sandwich then annihilates every mixed product of swaps.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  {Ω : Type*} [Fintype I] [Fintype Ω]

/-- `Admissible` is given by `IsSelfAdjoint B ∧ ‖B‖ ≤ 1 / 2`. -/
def Admissible (B : Mat d) : Prop := IsSelfAdjoint B ∧ ‖B‖ ≤ 1 / 2

theorem admissible_zero : Admissible (0 : Mat d) :=
  ⟨IsSelfAdjoint.zero _, by norm_num⟩

/-- A small positive ball in a complex matrix algebra spans the whole algebra. -/
theorem vanish_small {r : ℝ} (hr : 0 < r) (f : Mat d → ℂ)
    (add : ∀ B C, f (B + C) = f B + f C)
    (scale : ∀ (z : ℂ) B, f (z • B) = z • f B)
    (small : ∀ B, 0 ≤ B → ‖B‖ ≤ r → f B = 0) (B : Mat d) :
    f B = 0 := by
  have h : B ∈ Submodule.span ℂ ({x : Mat d | 0 ≤ x} ∩ Metric.closedBall 0 r) := by
    rw [CStarAlgebra.span_nonneg_inter_closedBall hr]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx => exact small x hx.1 (by simpa only [Metric.mem_closedBall, dist_zero_right] using
      hx.2)
  | zero => exact small 0 le_rfl (by rw [norm_zero]; exact hr.le)
  | add x y _ _ hx hy => rw [add, hx, hy, add_zero]
  | smul z x _ hx => rw [scale, hx, smul_zero]

namespace Tester

variable [DecidableEq I] (t : Tester Ω I A) (m : Model D d) (w : Wires I D A)

/-- Probability of the recorded order event with three specified insertions
and the baseline X at every other site. -/
def cutForm (i j l : I) (M B C : Mat D) : ℂ :=
  t.event (t.first i j l) (w.triple m.X i j l M B C)

/-- No signalling to the private flag and the cut event from the not-yet-delivered
final outputs. The equality involves physical tests only. -/
def Causal : Prop :=
  ∀ ⦃i j l : I⦄, i ≠ j → i ≠ l → j ≠ l →
    ∀ M, 0 ≤ M → M ≤ 1 → ∀ B C, Admissible B → Admissible C →
      t.cutForm m w i j l M (1 + m.signed B) (1 + m.signed C) =
        t.cutForm m w i j l M 1 1

variable {t m w} {i j l : I}

theorem mixed_difference (h : t.Causal m w) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {M : Mat D} (hM : 0 ≤ M) (hM' : M ≤ 1) {B C : Mat d}
    (hB : Admissible B) (hC : Admissible C) :
    t.cutForm m w i j l M (m.signed B) (m.signed C) = 0 := by
  have hb := h hij hil hjl M hM hM' B 0 hB admissible_zero
  have hc := h hij hil hjl M hM hM' 0 C admissible_zero hC
  have hbc := h hij hil hjl M hM hM' B C hB hC
  simp only [cutForm, Wires.triple, map_zero, add_zero, map_add, mul_add, add_mul] at hb hc hbc ⊢
  linear_combination hbc - hb - hc

/-- Complex extension on j, l, and the flagged site i. No condition on the
matrix M at i remains. -/
theorem arbitrary_insertions (h : t.Causal m w) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (M : Mat D) (B C : Mat d) :
    t.cutForm m w i j l M (m.signed B) (m.signed C) = 0 := by
  refine vanish_small zero_lt_one (fun x => t.cutForm m w i j l x (m.signed B) (m.signed C))
    (by intros; simp only [cutForm, Wires.triple, map_add, add_mul])
    (by intros; simp only [cutForm, Wires.triple, map_smul, smul_mul_assoc]) ?_ M
  intro x hx hnx
  have hx' : x ≤ 1 := (CStarAlgebra.mem_Icc_iff_norm_le_one.mpr ⟨hx, hnx⟩).2
  refine vanish_small (show (0 : ℝ) < 1 / 2 by norm_num)
    (fun y => t.cutForm m w i j l x (m.signed y) (m.signed C))
    (by intros; simp only [cutForm, Wires.triple, map_add, mul_add, add_mul])
    (by intros; simp only [cutForm, Wires.triple, map_smul, mul_smul_comm, smul_mul_assoc]) ?_ B
  intro y hy hny
  refine vanish_small (show (0 : ℝ) < 1 / 2 by norm_num)
    (fun z => t.cutForm m w i j l x (m.signed y) (m.signed z))
    (by intros; simp only [cutForm, Wires.triple, map_add, mul_add, add_mul])
    (by intros; simp only [cutForm, Wires.triple, map_smul, mul_smul_comm, smul_mul_assoc]) ?_ C
  intro z hz hnz
  exact mixed_difference h hij hil hjl hx hx' ⟨hy.isSelfAdjoint, hny⟩ ⟨hz.isSelfAdjoint, hnz⟩

private theorem unit_term (h : t.Causal m w) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (B C G H : Mat d) :
    t.event (t.first i j l)
      (w.power m.S * (w.put i (m.tangent B) * w.put j (m.tangent C) *
        (w.put i (m.tangent G) * w.put l (m.tangent H))) * w.power m.S) = 0 := by
  rw [(w.disjoint hij.symm _ _).mul_mul_mul_comm, ← map_mul, ← mul_assoc (w.put i _),
    w.sandwich_triple m.S hij hil hjl, m.sandwich_tangent, m.sandwich_tangent]
  exact arbitrary_insertions h hij hil hjl _ C H

/-- Operator expansion and cancellation in the original summed tester. -/
theorem swap_event_zero (h : t.Causal m w) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    t.event (t.first i j l)
      (w.power m.S * (swap m w i j * swap m w i l) * w.power m.S) = 0 := by
  simp only [swap, Finset.sum_mul, Finset.mul_sum, map_sum]
  exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
    sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => unit_term h hij hil hjl _ _ _ _

/-- The mixed swap moment vanishes after summation over the order event,
even if the schedule depends on the observed history. -/
theorem mixed_swap_zero (hn : t.Normalized m w) (h : t.Causal m w)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∑ y ∈ t.first i j l, t.p m w y * (post hn y).R (swap m w i j * swap m w i l) = 0 := by
  have hz := congrArg Complex.re (swap_event_zero h hij hil hjl)
  simpa only [event_apply, Complex.re_sum, ← weighted_re hn, Complex.zero_re] using hz

end Tester


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
