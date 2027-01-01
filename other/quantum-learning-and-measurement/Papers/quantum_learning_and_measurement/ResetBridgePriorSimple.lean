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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorRound

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {p : Mat d → Measure W} {L M : ℝ} {t : W → κ → ℝ}

variable {u : W → I} {μ : Measure W}
open Finset

theorem by_fibre (μ : Measure W) [IsProbabilityMeasure μ]
    (hu : ∀ i, MeasurableSet {y | u y = i}) (f : I → ℝ) :
    Integrable (fun y => f (u y)) μ ∧
    (∫ y, f (u y) ∂μ) = ∑ i, μ.real {y | u y = i} * f i := by
  classical
  let F (i : I) := ({y | u y = i} : Set W).indicator (fun _ => f i)
  have hi (i : I) : Integrable (F i) μ := (integrable_const _).indicator (hu i)
  have he : (fun y => f (u y)) = fun y => ∑ i, F i y := by
    funext y
    simp [F,Set.indicator]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact sum_congr rfl fun i _ => by
    unfold F
    rw [integral_indicator (hu i),setIntegral_const,smul_eq_mul]

omit [Fintype I] in
theorem close_integrals [Finite I] [IsProbabilityMeasure μ] (hu : ∀ i, MeasurableSet {y | u y = i})
    (f : I → ℝ) {g : W → ℝ} (hg : Measurable g)
    (he : ∀ y, |g y - f (u y)| < ε) :
    Integrable g μ ∧ |(∫ y, g y ∂μ) - (∫ y, f (u y) ∂μ)| ≤ ε := by
  let _ := Fintype.ofFinite I
  have hi := (by_fibre μ hu f).1
  have hb : ∀ᵐ y ∂μ, ‖g y - f (u y)‖ ≤ ε := Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact (he y).le
  have hs : Integrable (fun y => g y - f (u y)) μ :=
    Integrable.of_bound (hg.aestronglyMeasurable.sub hi.aestronglyMeasurable) ε hb
  have hgg : Integrable g μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hs.add hi
  refine ⟨hgg,?_⟩
  rw [← integral_sub hgg hi,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by rw [probReal_univ,mul_one])

/-- Fields of `Measured` for the companion construction: `normalized`, `finite`. -/
structure Measured (q : Coordinates d κ) (p : Mat d → Measure W) (L : ℝ) : Prop where
  /-- `Measured.normalized` has type `∀ H, Admissible H → IsProbabilityMeasure (p H)`. -/
  normalized : ∀ H, Admissible H → IsProbabilityMeasure (p H)
  /-- `Measured.finite` in the companion construction. -/
  finite : ∀ (I : Type) [Fintype I] (u : W → I), (∀ i, MeasurableSet {y | u y = i}) →
    ∃ (Ω : Type) (_ : Fintype Ω) (a : Mat d → Ω → ℝ) (v : Ω → I),
      Regular q a L ∧ ∀ H, Admissible H → ∀ f : I → ℝ,
        (∫ y, f (u y) ∂p H) = ∑ z, a H z * f (v z)

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
