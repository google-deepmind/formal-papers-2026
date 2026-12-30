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

public import Papers.quantum_learning_and_measurement.LearnBridgePulseBoxTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A direct real-envelope bound from finite one-qubit probabilities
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
/-- `price` is given by `4*oneBit T M N + envelope a T n * step T m ^ (n+2)`. -/
def price (T : ℝ) (M : Bath E a) (N : Bath F a) (n m : ℕ) :=
  4*oneBit T M N + envelope a T n * step T m ^ (n+2)

open scoped Classical in
theorem full (M : Bath E a) (N : Bath F a) (J : Letters n) (s : Fin n → Bool)
    (ha : 0 ≤ a) (ht : 0 < T) (hm : 0 < m) (hr : Function.Injective r) (hg : Legal g) :
    ‖∑' i, difference M N J s ht r hg i‖ ≤ 4*oneBit T M N := by
  have hu := bit_control ht (finite_dominates ha ht M N) J s hm hr hg
  have h (imag : Bool) :
      |report imag (∑' i, difference M N J s ht r hg i)| ≤ 2*oneBit T M N := by
    simpa only [difference,Complex.ofReal_one,one_pow,mul_one] using
      bit_difference hu M.unit N.unit imag (show |(1:ℝ)| ≤ 1 by norm_num)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (h false) (h true)).trans_eq (by ring))

open scoped Classical in
theorem lead (M : Bath E a) (N : Bath F a) (J : Letters n) (s : Fin n → Bool)
    (ha : 0 ≤ a) (ht : 0 < T) (hm : 0 < m) (hr : Function.Injective r) (hg : Legal g) :
    ‖difference M N J s ht r hg n‖ ≤ price T M N n m := by
  let f := difference M N J s ht r hg
  have hz (i : ℕ) (hi : i < n ∨ i = n+1) : f i = 0 := by
    unfold f
    rw [difference,missing M _ _ _ _ _ hi,
      missing N _ _ _ _ _ hi,sub_zero]
  have he := remainder ha ht hm f (fun i hi => hz i (.inl hi)) (hz _ (.inr rfl))
    (fun i => (norm_sub_le _ _).trans
      ((add_le_add (growth M J s ht r hg i) (growth N J s ht r hg i)).trans_eq
        (by unfold majorant bound; ring)))
  rw [price,add_comm]
  exact (norm_le_norm_sub_add (f n) (∑' i, f i)).trans (add_le_add he
    (full M N J s ha ht hm hr hg))

open scoped Classical in
theorem real_bound (M : Bath E a) (N : Bath F a) (J : Letters n)
    (ha : 0 ≤ a) (ht : 0 < T) (hm : 0 < m) (hr : Function.Injective r)
    (hs : Compatible s r) (hg : Legal g) :
    ‖∫ x in box T r, (amp (M.couplings J) M.e M.e x - amp (N.couplings J) N.e N.e x) *
      (test g x:ℂ)‖ ≤ price T M N n m := by
  have h := lead M N J s ha ht hm hr hg
  rw [difference,coeff_integral M J hs,coeff_integral N J hs,
    ← integral_sub (tested_integrable M J hg T r) (tested_integrable N J hg T r)] at h
  simpa only [tested,← sub_mul] using h


end Rectangle
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
