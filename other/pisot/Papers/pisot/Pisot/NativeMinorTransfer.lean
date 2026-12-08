/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativePositive
public import Papers.pisot.Pisot.NativeIterates
import Mathlib.Tactic.Ring

public section

/-! # Descent of a nonvanishing two-by-two minor to the native chain

Multiplying all coordinates by a common Laurent monomial changes each
minor by the same factor involving that monomial and its substitution
image. Thus any nonvanishing ordinary-polynomial minor gives a genuine
nonvanishing minor of the original native chain and its substitution.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open scoped BigOperators

/-- Substitution of polynomial edge chains using the ordinary prefix matrix. -/
@[expose] def ordinaryEdgeSubstitution (σ : Substitution) (Q : Letter → OrdinaryPolynomial) :
    Letter → OrdinaryPolynomial :=
  fun i => ∑ j, ordinaryPrefixMatrix σ i j * ordinaryAlpha σ (Q j)

theorem mvEmbed_ordinaryEdgeSubstitution (σ : Substitution)
    (Q : Letter → OrdinaryPolynomial) (i : Letter) :
    mvEmbed (ordinaryEdgeSubstitution σ Q i) =
      edgeSubstitution σ (fun j => mvEmbed (Q j)) i := by
  simp [ordinaryEdgeSubstitution, edgeSubstitution, mvEmbed_ordinaryAlpha]

/-- The polynomial boundary operator obtained by weighting entry `i` by `X i - 1`. -/
def ordinaryBoundary (Q : Letter → OrdinaryPolynomial) : OrdinaryPolynomial :=
  ∑ i, (MvPolynomial.X i - 1) * Q i

theorem mvEmbed_ordinaryBoundary (Q : Letter → OrdinaryPolynomial) :
    mvEmbed (ordinaryBoundary Q) = boundary (fun i => mvEmbed (Q i)) := by
  simp [ordinaryBoundary, boundary, boundaryRow]

theorem lift_preserves_closure (P : Chain) (t : Population)
    (Q : Letter → OrdinaryPolynomial) (hQ : ∀ i, mvEmbed (Q i) = monomial t * P i)
    (hP : boundary P = 0) : ordinaryBoundary Q = 0 := by
  apply mvEmbed_injective
  rw [map_zero, mvEmbed_ordinaryBoundary]
  calc
    boundary (fun i => mvEmbed (Q i)) = monomial t * boundary P := by
      simp [boundary, hQ, Finset.mul_sum, mul_left_comm]
    _ = 0 := by rw [hP, mul_zero]

theorem native_minor_descent (σ : Substitution) (P : Chain) (hP : P ≠ 0) :
    ∃ Q : Letter → OrdinaryPolynomial, Q ≠ 0 ∧
      (boundary P = 0 → ordinaryBoundary Q = 0) ∧
      ∀ i j, Q i * ordinaryEdgeSubstitution σ Q j ≠ Q j * ordinaryEdgeSubstitution σ Q i →
        P i * edgeSubstitution σ P j ≠ P j * edgeSubstitution σ P i := by
  obtain ⟨t, Q, hQ⟩ := simultaneous_ordinary_lift P
  refine ⟨Q, ?_, lift_preserves_closure P t Q hQ, ?_⟩
  · intro hzero
    apply hP
    funext i
    have h₁ : monomial t * P i = 0 := by rw [← hQ i, hzero]; simp
    have h₂ := congrArg (fun x : Laurent => monomial (-t) * x) h₁
    simpa only [← mul_assoc, monomial_mul, neg_add_cancel, monomial_zero,
      one_mul, mul_zero, Pi.zero_apply] using h₂
  · have hs (i : Letter) :
        mvEmbed (ordinaryEdgeSubstitution σ Q i) = alpha σ (monomial t) * edgeSubstitution σ
            P i := by
      rw [mvEmbed_ordinaryEdgeSubstitution]
      have hqfun : (fun j => mvEmbed (Q j)) = fun j => monomial t * P j := funext hQ
      rw [hqfun]
      exact congrFun (edgeSubstitution_semilinear σ (monomial t) P) i
    intro i j hminor heq
    apply hminor
    apply mvEmbed_injective
    simp only [map_mul, hQ, hs]
    calc
      _ = (monomial t * alpha σ (monomial t)) * (P i * edgeSubstitution σ P j) := by ring
      _ = (monomial t * alpha σ (monomial t)) * (P j * edgeSubstitution σ P i) := by rw [heq]
      _ = _ := by ring

end Papers.pisot.Pisot.Native
