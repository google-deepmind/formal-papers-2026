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

public import Papers.quantum_learning_and_measurement.ResetBridgeReuseDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Predicting experiments on sources of states needs only single-copy information
-/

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

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}

variable {d : Ω → ℝ}

open Testing.State

theorem state_cost (hx : proc (space n) X) (hy : proc (space n) Y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (l : List ℕ) :
    Declared.cost (localInfo (space n) X Y t) l =
      (l.sum:ℝ) * jOne (space n) (blend X Y t) (Y-X) := by
  induction l with
  | nil => simp [Declared.cost]
  | cons i l ih =>
    change jAll _ i _ _ + Declared.cost _ _ = _
    rw [state_info hx hy ht,ih,List.sum_cons,Nat.cast_add,add_mul]

theorem state_segment (hx : proc (space n) X) (hy : proc (space n) Y)
    (hw : 0 ≤ w) (hl : ∀ l ∈ L, (l.sum : ℝ) ≤ w) :
    distance (space n) L X Y ≤ min 1 (√(w * jOne (space n) (mid X Y) (Y-X))) := by
  have hj := information_nonneg (proper n) (hx.mid hy).1 (tangent hx.1 hy.1)
    (hy.1.isHermitian.sub hx.1.isHermitian)
  refine Real.sSup_le ?_ (le_min zero_le_one (Real.sqrt_nonneg _))
  rintro _ ⟨_,_,P,d,h,hd,rfl⟩
  refine le_min (h.trivial hx hy hd)
    (h.segment (proper n) hx hy (mul_nonneg hw hj) ?_ hd)
  intro t ht l hs
  have hu := segment_information (proper n) hx hy (tangent hx.1 hy.1)
    (hy.1.isHermitian.sub hx.1.isHermitian) ht
  rw [state_cost hx hy ht,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hl _ hs) (div_nonneg hj (tau_pos ht).le))

theorem list_segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hb : 0 < b) (hl : ∀ i ∈ l, 0 < i) :
    distance V {l} X Y ≤ min 1 (√(10*weight b l)*proxy V X Y b) := by
  apply segment hv hx hy hb (weight_nonneg b l)
  rintro k hk
  rw [Set.mem_singleton_iff] at hk
  subst k
  exact ⟨hl,le_rfl⟩

omit [Nonempty n] in
theorem nil (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    distance V {[]} X Y = 0 := by
  by_cases h : Nonempty n
  · have hs := list_segment hv hx hy (by decide : 0 < 1) (l:=[]) (by simp)
    exact le_antisymm (by simpa [weight,Declared.cost] using hs) (distance_range hx hy _).1
  · have : IsEmpty n := not_nonempty_iff.mp h
    have he : Y = X := by ext i _;exact isEmptyElim i
    rw [he]
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (distance_range hx hx _).1
    rintro _ ⟨_,_,_,_,_,_,rfl⟩
    simp

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
