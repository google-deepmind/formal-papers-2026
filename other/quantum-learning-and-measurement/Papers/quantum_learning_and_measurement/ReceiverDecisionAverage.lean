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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionLaw
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Common arithmetic means of pairs of detector laws
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {A : Type*} [Fintype A]

/-- `mean` is given by `fun a => (∑ j ∈ Finset.range n, p j a)/n`. -/
def mean (p : ℕ → A → ℝ) (n : ℕ) : A → ℝ :=
  fun a => (∑ j ∈ Finset.range n, p j a)/n

variable {p q : ℕ → A → ℝ} {G : Set (Pair A)} {n : ℕ}

theorem mean_valid (hp : ∀ j, Law (p j)) (hn : 0 < n) : Law (mean p n) := by
  refine ⟨fun a => div_nonneg (Finset.sum_nonneg (fun i _ => (hp i).1 a))
    (Nat.cast_nonneg _),?_⟩
  unfold mean
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [fun i => (hp i).2,hn.ne']

omit [Fintype A] in
theorem average_in (hg : Convex ℝ G) (h : ∀ i, (p i, q i) ∈ G) (hn : 0 < n) :
    (mean p n,mean q n) ∈ G := by
  have ha := hg.sum_mem (t := Finset.range n) (w := fun _ => (n:ℝ)⁻¹)
    (z := fun i => (p i,q i)) (fun _ _ => by positivity)
    (by simp [hn.ne']) (fun i _ => h i)
  have he : (mean p n, mean q n) =
      ∑ i ∈ Finset.range n, (n:ℝ)⁻¹ • (p i,q i) := by
    refine Prod.ext ?_ ?_ <;> funext a <;>
      simp [mean,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,← Finset.sum_mul,div_eq_mul_inv,
        mul_comm]
  rwa [he]

omit [Fintype A] in
theorem shift (p : ℕ → A → ℝ) (n : ℕ) (a : A) :
    mean (fun i => p (i+1)) n a + p 0 a/n = mean p n a + p n a/n := by
  have h := Finset.sum_range_succ' (fun i => p i a) n
  rw [Finset.sum_range_succ] at h
  rw [mean,mean,← add_div,← add_div,h]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
