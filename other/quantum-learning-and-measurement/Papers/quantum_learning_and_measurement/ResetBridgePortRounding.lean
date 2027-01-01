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

public import Papers.quantum_learning_and_measurement.ResetBridgePortCost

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

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}
open Fit

variable {L : Set (List ℕ)} {l : List ℕ}
variable {R N M : ℕ} {ξ ε : ℝ} {Q : Eval n (Model V)}

lemma rounded {d : ℕ} (he : 0 < ε) (he' : ε ≤ 1) (hw : 1 ≤ w) :
    ((enough d (ξ/2) w ε + 1 : ℕ) : ℝ) ≤
      ((multiplier (ξ/2) * d)^2 + 2) * w / ε^2 := by
  have hw' : 0 < w := by linarith
  have ht : ε^2 ≤ w := by nlinarith only [he,he',hw]
  have ha : 2 ≤ 2*w/ε^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [ht])
  rw [enough,Nat.cast_add,Nat.cast_one,add_mul,add_div]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (multiplier (ξ/2) * d)^2 * w / ε^2 by positivity)
  linarith only [ha,hc]

lemma lower_scale (he : 0 < ε) (h : (1 - 2 * ξ) ^ 2 * w ≤ 8192 * N * ε ^ 2) :
    lowerFactor ξ * w / ε^2 ≤ N := by
  rw [lowerFactor,div_le_iff₀ (by positivity)]
  linarith only [h]

omit [Nonempty n] in
theorem sharp_of_bounds (he : 0 < ε) (he' : ε ≤ 1) (hw : 1 ≤ w)
    (h : enough (dim V) (ξ / 2) w ε + 1 ∈ budgets V L R ε ξ)
    (hl : ∀ N ∈ presetBudgets V L R ε ξ, (1 - 2 * ξ) ^ 2 * w ≤ 8192 * N * ε ^ 2) :
    Sharp V L R ε ξ w := by
  obtain ⟨ha,hb,hm⟩ := cheapest (Set.nonempty_of_mem h)
  exact ⟨ha,hb,lower_scale he (hl _ hb),hm,
    (Nat.cast_le.mpr (Nat.sInf_le h)).trans (rounded he he' hw)⟩

omit [Nonempty n] in
theorem sharp_zero (h : 0 ∈ budgets V L R ε ξ) : Sharp V L R ε ξ 0 := by
  obtain ⟨ha,hb,hm⟩ := cheapest (Set.nonempty_of_mem h)
  refine ⟨ha,hb,by simp,hm,?_⟩
  have hz : minimax V L R ε ξ = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le h)
  simp [hz]

theorem with_paths (hv : traceless V) (hr : 0 < R) (he : 0 < ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hw : 0 ≤ w) (hl : Paths R L w) :
    enough (dim V) (ξ/2) w ε + 1 ∈ budgets V L R ε ξ := by
  obtain ⟨U,hu,hs⟩ := sufficient hv (Nat.succ_pos (enough (dim V) (ξ/2) w ε)) hr
    (half_pos hξ) (by linarith) he
  have ht := hs L w hw hl (Nat.le_succ _)
  rw [mul_div_cancel₀ ξ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact broad_success hu ht

theorem without_paths (hv : traceless V) (hr : 0 < R) (he : 0 ≤ ε)
    (hξ : 0 ≤ ξ) (hl : Paths R L 0) : Sharp V L R ε ξ 0 := by
  apply sharp_zero
  refine ⟨ret ⟨1,proc_one V⟩,.endAt _,fun X hx => ?_⟩
  have hh : distance V L X 1 ≤ ε := by
    have ht := segment hv hx (proc_one V) hr le_rfl hl
    simp only [mul_zero,Real.sqrt_zero,zero_mul,min_eq_right zero_le_one] at ht
    exact ht.trans he
  simpa only [ret,miss,hh,↓reduceIte]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
