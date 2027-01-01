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

public import Papers.quantum_learning_and_measurement.FisherValues
public import Papers.quantum_learning_and_measurement.FisherExpansion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A process simulated to first order by a finite hidden label
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}


/-- Fields of `Source` for A process simulated to first order by a finite hidden label: `p`, `d`,
`Z`, `positive`, `mass`, `centered`, `valid`. -/
structure Source (Λ : Type w) [Fintype Λ] (V : Submodule ℝ (Mat n)) where
  /-- `Source.p` has type `Λ → ℝ`. -/
  p : Λ → ℝ
  /-- `Source.d` has type `Λ → ℝ`. -/
  d : Λ → ℝ
  /-- `Source.Z` has type `Λ → Mat n`. -/
  Z : Λ → Mat n
  /-- `Source.positive` has type `∀ z, 0 < p z`. -/
  positive : ∀ z, 0 < p z
  /-- `Source.mass` has type `∑ z, p z = 1`. -/
  mass : ∑ z, p z = 1
  /-- `Source.centered` has type `∑ z, d z = 0`. -/
  centered : ∑ z, d z = 0
  /-- `Source.valid` has type `∀ z, proc V (Z z)`. -/
  valid : ∀ z, proc V (Z z)

variable {H : Ω → Mat n} {F : Mat n} (s : Source Λ V)

/-- `Source.X` is given by `∑ z, s.p z • s.Z z`. -/
def Source.X := ∑ z, s.p z • s.Z z
/-- `Source.D` is given by `∑ z, s.d z • s.Z z`. -/
def Source.D := ∑ z, s.d z • s.Z z
/-- `Source.score` is given by `s.d z / s.p z`. -/
def Source.score (z : Λ) := s.d z / s.p z
/-- `Source.K` is given by `∑ z, (s.d z)^2 / s.p z`. -/
def Source.K := ∑ z, (s.d z)^2 / s.p z
/-- `Source.J` is given by `jOne V s.X s.D`. -/
def Source.J := jOne V s.X s.D

omit [Fintype n] in
theorem Source.nominal : proc V s.X := by
  refine ⟨Matrix.posSemidef_sum _ fun z _ => (s.valid z).1.smul (s.positive z).le,?_⟩
  have h : (∑ z, s.p z • (s.Z z - (1 : Mat n))) ∈ V :=
    V.sum_mem fun z _ => V.smul_mem _ (s.valid z).2
  simpa only [Source.X,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,s.mass,one_smul] using h

omit [Fintype n] in
theorem Source.derivative : s.D ∈ V := by
  have h : (∑ z, s.d z • (s.Z z - (1 : Mat n))) ∈ V :=
    V.sum_mem fun z _ => V.smul_mem _ (s.valid z).2
  simpa only [Source.D,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,s.centered,zero_smul,
      sub_zero]
    using h

omit [Fintype n] in
theorem Source.weighted (z : Λ) : s.p z * s.score z = s.d z :=
  mul_div_cancel₀ _ (s.positive z).ne'

omit [Fintype n] in
theorem Source.zero_mean : ∑ z, s.p z * s.score z = 0 := by
  simp only [s.weighted,s.centered]

omit [Fintype n] in
theorem Source.second : ∑ z, s.p z * s.score z ^ 2 = s.K := by
  rw [Source.K]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← score_term,s.weighted]

omit [Fintype n] in
theorem Source.K_nonneg : 0 ≤ s.K :=
  Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (s.positive z).le

theorem Source.measure (F : Mat n) :
    rp F s.X = ∑ z, s.p z * rp F (s.Z z) := by
  simp only [Source.X,rp_sum,rp_smul]

theorem Source.slope (F : Mat n) :
    rp F s.D = ∑ z, s.d z * rp F (s.Z z) := by
  simp only [Source.D,rp_sum,rp_smul]

theorem Source.no_signal (hf : tester V F) : rp F s.D = 0 := by
  rw [s.slope]
  simp only [fun z => rp_comm F (s.Z z),fun z => hf.rp_eq (s.valid z),mul_one,s.centered]

theorem Source.null (hf : F.PosSemidef) (h : rp F s.X = 0) :
    rp F s.D = 0 := by
  rw [s.measure] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
    mul_nonneg (s.positive z).le (rp_nonneg hf (s.valid z).1))).mp h
  rw [s.slope]
  refine Finset.sum_eq_zero fun z hz' => ?_
  rw [(mul_eq_zero.mp (hz z hz')).resolve_left (s.positive z).ne',mul_zero]

end QuantumLearning.Reset.Labels

end

end Papers.quantum_learning_and_measurement
