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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Arbitrary endpoint permutations of a matching give the same integrated word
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


/-- Abbreviation for `Equiv.Perm (Fin (2*k))`. -/
abbrev Matching (k : ℕ) := Equiv.Perm (Fin (2*k))

/-- `matching` is given by `bonds P k (u ∘ σ) (t ∘ σ)`. -/
def matching (P : Spectrum ι M) (u : Labels ι k) (t : Row ℝ (2 * k)) (σ : Matching k) :=
  bonds P k (u ∘ σ) (t ∘ σ)

theorem matching_int (P : Spectrum ι M) (h : Tested f B) (u : Labels ι k)
    (l : List (Stamp ι)) (σ : Matching k) :
    Integrable (fun t => matching P u t σ * f (stamps u t ++ l)) (cube (2*k)) := by
  have hm : Measurable (fun t : Row ℝ (2*k) => t ∘ σ) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hs := (bonds_strong P _ (u ∘ σ)).comp_measurable hm
  refine (integrable_const (M^k*B)).mono' (hs.mul
    (h.stamps_strong u l)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul (bonds_bound _ _ _ _) (h.bounded _) (norm_nonneg _)
    (pow_nonneg P.nonneg _)

theorem matching_average (P : Spectrum ι M) (h : Tested f B) (u : Labels ι k)
    (l : List (Stamp ι)) (σ : Matching k) :
    (∫ t, matching P u t σ * f (stamps u t ++ l) ∂cube (2*k)) =
      average P f l (u ∘ σ) := by
  refine Eq.trans ?_ (cube_perm σ (fun t => bonds P k (u ∘ σ) t * f (stamps (u ∘ σ) t ++ l)))
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact congrArg (matching P u t σ * ·) (h.symmetric ((stamps_perm u t σ).symm.append_right l))

namespace Receiver

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Receiver ι H G)

theorem matching_joint (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι))
    (σ : Matching k) :
    (∑ u : Labels ι k, R.sizes u *
      ∫ t, matching P u t σ * f (stamps u t ++ l) ∂cube (2*k)) = R.joint P k f l := by
  let e : Labels ι k ≃ Labels ι k :=
    ⟨fun u => u ∘ σ,fun u => u ∘ σ.symm,
      fun u => by funext i; simp,fun u => by funext i; simp⟩
  unfold joint
  refine Fintype.sum_equiv e _ _ fun u => ?_
  change _ = R.sizes (u ∘ σ) * average P f l (u ∘ σ)
  rw [R.sizes_perm,matching_average P h]


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
