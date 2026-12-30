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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Concavity of affinity and the endpoint cost of shifting a common background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {A : Type*} [Fintype A] {p q : ℕ → A → ℝ} {n : ℕ}

theorem mean_affinity (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i))
    {d : ℝ} (hd : ∀ i, d ≤ affinity (p i) (q i)) (hn : 0 < n) :
    d ≤ affinity (mean p n) (mean q n) := by
  have h (a : A) :
      (∑ i ∈ Finset.range n, Real.sqrt (p i a)*Real.sqrt (q i a))/n ≤
      Real.sqrt (mean p n a) * Real.sqrt (mean q n a) := by
    have u := Real.sum_sqrt_mul_sqrt_le (Finset.range n)
      (fun i => (hp i).1 a) (fun i => (hq i).1 a)
    rw [mean,mean,Real.sqrt_div (Finset.sum_nonneg (fun i _ => (hp i).1 a)),
      Real.sqrt_div (Finset.sum_nonneg (fun i _ => (hq i).1 a)),div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right u (Nat.cast_nonneg _)
  refine le_trans ?_ (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => h a))
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm,← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hn)]
  simpa [affinity,mul_comm] using Finset.sum_le_sum (s:=Finset.range n) (fun i _ => hd i)

theorem sqrt_shift (hp : ∀ i, Law (p i)) (hn : 0 < n) (a : A) :
    Real.sqrt (mean (fun i => p (i+1)) n a) ≤
      Real.sqrt (mean p n a) + Real.sqrt (p n a) / Real.sqrt n := by
  rw [← Real.sqrt_div ((hp n).1 a),Real.sqrt_le_iff]
  have ha := (mean_valid hp hn).1 a
  have hb := div_nonneg ((hp n).1 a) (Nat.cast_nonneg n)
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hc := div_nonneg ((hp 0).1 a) (Nat.cast_nonneg n)
  linarith only [shift p n a,hc,show 0 ≤ 2*Real.sqrt (mean p n a)*Real.sqrt (p n a/n) by
    positivity]

theorem shifted_affinity (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) (hn : 0 < n) :
    affinity (mean (fun i => p (i+1)) n) (mean q n) ≤
      affinity (mean p n) (mean q n) + 1/Real.sqrt n := by
  calc
    _ ≤ ∑ a, (Real.sqrt (mean p n a) + Real.sqrt (p n a)/Real.sqrt n)*
          Real.sqrt (mean q n a) := Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_right (sqrt_shift hp hn a) (Real.sqrt_nonneg _))
    _ = affinity (mean p n) (mean q n) + affinity (p n) (mean q n)/Real.sqrt n := by
        simp only [affinity,add_mul,Finset.sum_add_distrib,
          div_eq_mul_inv,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right
        (affinity_le (hp n) (mean_valid hq hn)) (Real.sqrt_nonneg _))

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
