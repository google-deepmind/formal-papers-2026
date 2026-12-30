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

public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteBits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact cancellation through degree n plus one and a uniform factorial remainder
-/

open Finset MeasureTheory
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Rectangle
open Series Probe Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m d p q : ℕ} {a b T δ R : ℝ}
    {M : Bath E a} {N : Bath F a} {J : Letters n} {s : Fin n → Bool}
    {g : Fin n → ℝ → ℝ} {r : Cells n m}

open scoped Classical in
/-- `envelope` is given by `2 * Real.exp ((a+a)*T*n) / T^(n+2)`. -/
def envelope (a T : ℝ) (n : ℕ) := 2 * Real.exp ((a+a)*T*n) / T^(n+2)

open scoped Classical in
theorem envelope_nn (a : ℝ) (ht : 0 < T) (n : ℕ) : 0 ≤ envelope a T n := by
  unfold envelope
  positivity

open scoped Classical in
theorem remainder (ha : 0 ≤ a) (ht : 0 < T) (hm : 0 < m) (f : ℕ → ℂ)
    (early : ∀ i < n, f i = 0) (later : f (n + 1) = 0)
    (cost : ∀ i, ‖f i‖ ≤ majorant 2 ((a * step T m + a * step T m) * n) i) :
    ‖f n - ∑' i, f i‖ ≤ envelope a T n * step T m ^ (n+2) := by
  have h : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hw : 0 ≤ (a*step T m+a*step T m)*n := by unfold step; positivity
  have hs := (majorant_sum 2 _).summable.of_norm_bounded cost
  have he : ∑ i ∈ range (n+2), f i = f n := by
    rw [sum_range_succ,sum_range_succ,later,
      sum_eq_zero (s := range n) (fun i hi => early i (mem_range.mp hi)),zero_add,add_zero]
  rw [← hs.sum_add_tsum_nat_add (n+2),he,sub_add_cancel_left,norm_neg]
  refine (norm_tail zero_le_two hw (show 1 ≤ (m:ℝ) by exact_mod_cast hm) cost (n+2)).trans_eq ?_
  rw [show (m:ℝ)*((a*step T m+a*step T m)*n) = (a+a)*T*n by unfold step; field_simp,
    envelope,step,div_pow]
  field_simp

open scoped Classical in
theorem missing (M : Bath E a) (J : Letters n) (s : Fin n → Bool)
    (ht : 0 < T) (r : Cells n m) (hg : Legal g) (hd : d < n ∨ d = n + 1) :
    coeff (program M J s ht r hg) M.e d = 0 := by
  rcases hd with hd|rfl
  · have hx := cascade_begins (program M J s ht r hg) d (by rw [program_length]; exact hd)
    rw [coeff,hx]
    exact (evalState M.e).map_zero
  simpa only [program_length] using coeff_next (program M J s ht r hg) M.e

open scoped Classical in
theorem growth (M : Bath E a) (J : Letters n) (s : Fin n → Bool)
    (ht : 0 < T) (r : Cells n m) (hg : Legal g) (d : ℕ) :
    ‖coeff (program M J s ht r hg) M.e d‖ ≤
      bound ((a*step T m + a*step T m)*n) d := by
  simpa only [program_length] using coeff_controlled (program M J s ht r hg) M.unit d


end Rectangle
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
