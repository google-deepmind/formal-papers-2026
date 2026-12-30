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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickRelabel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conventional Dyson integral with the full Wick sum over labelled endpoints

A permutation lists the endpoints in pairs. Every pairing has the same
multiplicity from the two orders of each pair and the orders of the pairs.
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}
variable {k N : ℕ}


/-- `wick` is given by `(2^k * (k.factorial:ℂ))⁻¹ * ∑ σ : Matching k, matching P u t σ`. -/
def wick (P : Spectrum ι M) (u : Labels ι k) (t : Row ℝ (2 * k)) :=
  (2^k * (k.factorial:ℂ))⁻¹ * ∑ σ : Matching k, matching P u t σ

theorem wick_integral (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι))
    (u : Labels ι k) :
    (∫ t, wick P u t * f (stamps u t ++ l) ∂cube (2*k)) =
      (2^k * (k.factorial:ℂ))⁻¹ *
        ∑ σ : Matching k, ∫ t, matching P u t σ * f (stamps u t ++ l) ∂cube (2*k) := by
  simp only [wick,mul_assoc,sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun σ _ => matching_int P h u l σ)]

namespace Receiver

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Receiver ι H G)

/-- `dyson` is given by `(((2*k).factorial:ℂ))⁻¹ * ∑ u : Labels ι k, R.sizes u * ∫ t, wick P u t *
R.word (stamps u t) ∂cube (2*k)`. -/
def dyson (P : Spectrum ι M) (k : ℕ) :=
  (((2*k).factorial:ℂ))⁻¹ *
    ∑ u : Labels ι k, R.sizes u *
      ∫ t, wick P u t * R.word (stamps u t) ∂cube (2*k)

theorem wick_sum (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι)) (k : ℕ) :
    (∑ u : Labels ι k, R.sizes u *
      ∫ t, wick P u t * f (stamps u t ++ l) ∂cube (2*k)) =
      (2^k * (k.factorial:ℂ))⁻¹ * ((2*k).factorial * R.joint P k f l) := by
  simp_rw [wick_integral P h]
  have he (u : Labels ι k) (x : ℂ) :
      R.sizes u * ((2^k * (k.factorial:ℂ))⁻¹ * x) =
        (2^k * (k.factorial:ℂ))⁻¹ * (R.sizes u * x) := mul_left_comm _ _ _
  simp_rw [he,← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [R.matching_joint P h]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin]

theorem dyson_eq (P : Spectrum ι M) (k : ℕ) : R.dyson P k = R.term P k := by
  have h := R.wick_sum P R.word_tested [] k
  simp only [List.append_nil,R.joint_eq P R.word_tested] at h
  rw [dyson,h,term,raw]
  have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hm : ((2*k).factorial:ℂ) ≠ 0 := by exact_mod_cast (2*k).factorial_ne_zero
  field_simp

theorem dyson_series (P : Spectrum ι M) : HasSum (R.dyson P) (R.response P) := by
  rw [funext (R.dyson_eq P)]
  exact (R.term_summable P).hasSum


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
