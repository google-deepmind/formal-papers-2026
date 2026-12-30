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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructSlots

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

lemma amortize_root {f g x y : Ω → ℝ}
    (hf : Mass f) (hg : Mass g) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (h : Hsq f g ≤ ∑ i, (f i + g i) / 2 * (w * c i)) (hc : ∀ i, c i ≤ N)
    (hs : ∀ i, Hsq (bit (x i)) (bit (y i)) ≤ w * ((N - c i : ℕ) : ℝ)) :
    Hsq (bit (Compete.average f x)) (bit (Compete.average g y)) ≤ w * N := by
  refine (mix_root hf hg hx hy).trans ((add_le_add_left h _).trans ?_)
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i, (f i + g i) / 2 * (w * N) := by
      apply Finset.sum_le_sum
      intro i _
      have ha : √(f i) * √(g i) ≤ (f i + g i) / 2 := by
        linarith only [root_gap (hf.1 i) (hg.1 i)]
      have hb : 0 ≤ Hsq (bit (x i)) (bit (y i)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine (add_le_add_right (mul_le_mul ha (hs i) hb ((by positivity :
        0 ≤ √(f i) * √(g i)).trans ha)) _).trans_eq ?_
      rw [Nat.cast_sub (hc i)]
      ring
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_div,Finset.sum_add_distrib,hf.2,hg.2]
      ring

omit [Nonempty n] [Fintype n] in
theorem Strategy.arc_cost (hp : Strategy V R α N P) (h : Arc V X Y Z r)
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    Hsq (bit (P X d)) (bit (P Y d)) ≤ R * r^2 * N := by
  induction hp with
  | endAt a =>
    simp only [ret,Hsq,sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    positivity
  | @stage Ω _ N k G c Q hk hg hc next ih =>
    exact amortize_root (hg.mass _ (fun _ => h.left)) (hg.mass _ (fun _ => h.right))
      (fun i => (next i).unit h.left d hd) (fun i => (next i).unit h.right d hd)
      (hg.dual_cost h hk) hc ih

omit [Nonempty n] [Fintype n] in
theorem Strategy.phase_advantage (hp : Strategy V R α N P) (h : Harmonic V F)
    (s t : ℝ) (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    (P (F s) d - P (F t) d)^2 ≤ N * R * (t-s)^2 :=
  (event_gap (hp.unit (h.physical _) d hd) (hp.unit (h.physical _) d hd)).trans
    ((mul_le_mul_of_nonneg_left (hp.arc_cost (h.arc s t) hd) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring))

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
