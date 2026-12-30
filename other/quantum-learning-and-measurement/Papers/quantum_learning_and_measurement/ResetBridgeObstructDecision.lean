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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructStrategy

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


omit [Nonempty n] [Fintype n] in
theorem Strategy.complement (hp : Strategy V R α N P) (hx : proc V X) (d : α → ℝ) :
    P X (fun a => 1-d a) = 1 - P X d := by
  induction hp with
  | endAt a => rfl
  | @stage Ω _ N k G c Q _ hg _ _ ih =>
    have hs := (hg.mass (same k X) (fun _ => hx)).2
    simp only [play,Compete.average,ih,mul_sub,mul_one,Finset.sum_sub_distrib,hs]

omit [Nonempty n] [Fintype n] in
theorem Strategy.monotone (hp : Strategy V R α N P) (hx : proc V X)
    {d e : α → ℝ} (h : ∀ a, d a ≤ e a) : P X d ≤ P X e := by
  induction hp with
  | endAt a => exact h _
  | @stage Ω _ N k G c Q _ hg _ _ ih =>
    have hs := (hg.mass (same k X) (fun _ => hx)).1
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (hs i)

omit [Nonempty n] in
theorem test_of_fit {P : Eval n (Model V)} {L : Set (List ℕ)}
    (hp : Strategy V R (Model V) N P) (hs : Success V L ε ξ P)
    (hx : proc V X) (hy : proc V Y) (h : 2 * ε < distance V L X Y) :
    ∃ d : Model V → ℝ, (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧
      P X d ≤ ξ ∧ 1-ξ ≤ P Y d := by
  let d := miss (fun W : Model V => distance V L X W.val ≤ ε)
  refine ⟨d,fun W => ⟨miss_nonneg _ _,miss_le _ _⟩,hs X hx,?_⟩
  have he (W : Model V) : 1 - d W ≤ miss (fun A : Model V =>
      distance V L Y A.val ≤ ε) W := by
    by_cases hh : distance V L X W.val ≤ ε
    · have h' := distance_triangle hx W.prop hy L
      rw [distance_comm V L W.val Y] at h'
      have hg : ¬ distance V L Y W.val ≤ ε := by linarith
      simp [d,miss,hh,hg]
    · simp only [d,miss,ite_eq_right hh,sub_self]
      split <;> norm_num
  have hb := (hp.monotone hy he).trans (hs Y hy)
  rw [hp.complement hy d] at hb
  linarith

omit [Nonempty n] in
theorem decision_sq {P : Eval n (Model V)} {L : Set (List ℕ)}
    (hp : Strategy V R (Model V) N P) (hs : Success V L ε ξ P)
    (hx : proc V X) (hy : proc V Y) (h : 2 * ε < distance V L X Y)
    (hξ : ξ ≤ 1 / 2) :
    ∃ d : Model V → ℝ, (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧
      (1-2*ξ)^2 ≤ 4 * Hsq (bit (P X d)) (bit (P Y d)) := by
  obtain ⟨d,hd,ha,hb⟩ := test_of_fit hp hs hx hy h
  refine ⟨d,hd, le_trans ?_ (event_gap (hp.unit hx d hd) (hp.unit hy d hd))⟩
  rw [sub_sq_comm (P X d)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
