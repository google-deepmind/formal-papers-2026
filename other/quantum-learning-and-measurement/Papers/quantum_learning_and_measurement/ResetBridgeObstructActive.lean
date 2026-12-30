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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructHalf

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real

/-- `active` is given by `∑ y, if i < c y then f y else 0`. -/
def active (c : Ω → ℕ) (i : ℕ) (f : Ω → ℝ) := ∑ y, if i < c y then f y else 0

lemma Mass.active_eq {f g : Ω → ℝ} (hf : Mass f) (hg : Mass g) {i : ℕ}
    (h : ∀ y, c y ≤ i → f y = g y) : active c i f = active c i g := by
  have h1 (y) : (if i < c y then f y else 0) - (if i < c y then g y else 0) =
      f y - g y := by
    split
    · rfl
    · rw [h y (by omega), sub_self, sub_self]
  apply sub_eq_zero.mp
  simp only [active,← Finset.sum_sub_distrib,h1]
  rw [Finset.sum_sub_distrib,hf.2,hg.2,sub_self]

lemma active_sum (hc : ∀ y, c y ≤ k) (f : Ω → ℝ) :
    ∑ i : Fin k, active c i.val f = ∑ y, (c y:ℝ) * f y := by
  unfold active
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have he : (Finset.range k).filter (fun i => i < c y) = Finset.range (c y) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun hi => hi.trans_le (hc y))
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < c y then f y else 0),← Finset.sum_filter,he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

omit [Nonempty n] [Fintype n] in
lemma Packet.arc_step (hg : Packet V G c) (h : Arc V X Y Z r)
    (i : Fin k) (y : Ω) :
    (√(G (cut k (i.val+1) X Y) y) - √(G (cut k i.val X Y) y))^2 ≤
      r^2 * (if i.val < c y then G (Function.update (cut k i.val X Y) i Z) y else 0) := by
  split
  · obtain ⟨L,hL⟩ := hg.slot (cut k i.val X Y) i y
    have hh (W) (hw : proc V W) : 0 ≤ L W := by
      rw [← hL]
      exact (hg.updated h.left h.right hw i).1 y
    have ht := h.test L hh
    rw [← hL,← hL,← hL,cut_step,cut_same] at ht
    exact ht
  · rw [hg.cut_end h.left h.right y (by omega),hg.cut_end h.left h.right y (by omega)]
    simp

omit [Nonempty n] [Fintype n] in
theorem Packet.arc_active (hg : Packet V G c) (h : Arc V X Y Z r)
    (i : Fin k) :
    Hsq (G (cut k (i.val+1) X Y)) (G (cut k i.val X Y)) ≤
      r^2 * active c i.val (G (same k X)) := by
  have he := (hg.updated h.left h.right h.other i).active_eq
    (hg.mass (same k X) (fun _ => h.left)) (hg.inactive h.left h.right h.other i)
  rw [← he, active,Finset.mul_sum]
  exact Finset.sum_le_sum (fun y _ => hg.arc_step h i y)

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
