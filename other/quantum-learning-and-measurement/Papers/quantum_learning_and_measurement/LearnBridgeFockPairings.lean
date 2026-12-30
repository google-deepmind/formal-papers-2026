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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockEndpoints

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pair products summed over permutations of their endpoints
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
variable {α : Type} {L S : List α} {j : ℕ} {x₀ y₀ : α} (A : α → E)
variable [LinearOrder α]

/-- `chain` in pair products summed over permutations of their endpoints. -/
def chain : (n : ℕ) → (Fin (2*n) → α) → ℂ
  | 0, _ => 1
  | n+1, u =>
    link A (u 0) (u (Fin.succ (0 : Fin (2*n+1)))) *
      chain n (fun i => u i.succ.succ)

theorem peel_pair (u : Fin (2 * (n + 1)) → α) :
    (∑ σ : Equiv.Perm (Fin (2*(n+1))), chain A (n+1) (u ∘ σ)) =
      ∑ i, ∑ j, link A (u i) (omitAt u i j) *
        ∑ τ : Equiv.Perm (Fin (2*n)), chain A n (omitAt (omitAt u i) j ∘ τ) := by
  refine (perm_head (n := 2*n+1) u (chain A (n+1))).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [perm_head (n := 2*n) (omitAt u i) (fun v => chain A (n+1) (Fin.cons (u i) v))]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  simp only [chain,Fin.cons_zero,Fin.cons_succ]

theorem pairing_sum (u : Fin (2 * n) → α) (hk : 2 * n ≤ k) :
    (∑ σ : Equiv.Perm (Fin (2*n)), chain A n (u ∘ σ)) =
      2^n * (n.factorial : ℂ) * moment A k (List.ofFn u) := by
  induction n with
  | zero => simp [chain,moment_nil]
  | succ n ih =>
    rw [peel_pair]
    have he (i : Fin (2*(n+1))) :
        (∑ j, link A (u i) (omitAt u i j) *
          ∑ τ : Equiv.Perm (Fin (2*n)), chain A n (omitAt (omitAt u i) j ∘ τ)) =
        2^n * (n.factorial : ℂ) * moment A k (List.ofFn u) := by
      rw [moment_perm A k (to_head (n := 2*n+1) u i),
        moment_indices (n := 2*n) A (omitAt u i) (u i) (by omega),mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [ih _ (by omega),mul_left_comm]
    simp_rw [he]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem wick_moment (u : Fin (2 * n) → α) (hk : 2 * n ≤ k) :
    moment A k (List.ofFn u) =
      (2^n * (n.factorial : ℂ))⁻¹ *
         ∑ σ : Equiv.Perm (Fin (2*n)), chain A n (u ∘ σ) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [pairing_sum A u hk,inv_mul_cancel_left₀ (by simp [hn])]


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
