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

public import Papers.quantum_learning_and_measurement.StopBridgeCombine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite independent reference measurement

The reference can have arbitrary zero-probability records. Its first
derivatives are linear in the vector of parameters. The reference Fisher
form is defined directly from the probabilities, using a zero score on
every nominally null record.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type} [Fintype Ω]

/-- Fields of `Reference` for A finite independent reference measurement: `Q`, `D`, `law`,
`slope`. -/
structure Reference (E Ω : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Ω] where
  /-- `Reference.Q` has type `Ω → E → ℝ`. -/
  Q : Ω → E → ℝ
  /-- `Reference.D` has type `Ω → E →L[ℝ] ℝ`. -/
  D : Ω → E →L[ℝ] ℝ
  /-- `Reference.law` has type `Law Q`. -/
  law : Law Q
  /-- `Reference.slope` has type `∀ i v, HasDerivAt (line v (Q i)) (D i v) 0`. -/
  slope : ∀ i v, HasDerivAt (line v (Q i)) (D i v) 0

namespace Reference
variable (R : Reference E Ω)

/-- `form` is given by `∑ i, R.D i v * R.D i w / R.Q i 0`. -/
def form (v w : E) := ∑ i, R.D i v * R.D i w / R.Q i 0
/-- `info` is given by `R.form v v`. -/
def info (v : E) := R.form v v
/-- `score` is given by `R.D i v / R.Q i 0`. -/
def score (v : E) (i : Ω) := R.D i v / R.Q i 0

theorem positive (i : Ω) : 0 ≤ R.Q i 0 := by
  simpa only [observe,line,zero_smul] using (R.law.smooth 0).nonneg i 0

theorem null (i : Ω) (v : E) (hz : R.Q i 0 = 0) : R.D i v = 0 := by
  rw [← (R.slope i v).deriv]
  exact (R.law.smooth v).null i (by simpa only [observe,line,zero_smul] using hz)

theorem centered (v : E) : ∑ i, R.score v i * R.Q i 0 = 0 := by
  have he (i) : R.score v i * R.Q i 0 = deriv (line v (R.Q i)) 0 := by
    rw [(R.slope i v).deriv,score]
    by_cases hz : R.Q i 0 = 0
    · rw [R.null i v hz,hz,mul_zero]
    exact div_mul_cancel₀ _ hz
  simp only [he,R.law.stationary]

theorem second_score (v : E) : second (R.score v) R.Q = R.info v := by
  unfold second info form score
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : R.Q i 0 = 0
  · simp [hz]
  field_simp

theorem directional (v w : E) :
    ∑ i, R.score v i * deriv (line w (R.Q i)) 0 = R.form v w := by
  refine sum_congr rfl fun i _ => ?_
  rw [score,(R.slope i w).deriv,div_mul_eq_mul_div]

theorem info_eq (v : E) : StopFilter.information (observe v R.Q) = R.info v := by
  rw [(R.law.smooth v).information,info,form]
  refine sum_congr rfl fun i _ => ?_
  change deriv (line v (R.Q i)) 0 ^ 2 / R.Q i ((0 : ℝ) • v) = _
  rw [zero_smul,(R.slope i v).deriv,pow_two]

theorem nonnegative (v : E) : 0 ≤ R.info v := by
  rw [← R.info_eq]
  exact (R.law.smooth v).information_nonneg

theorem kernel_iff (v : E) :
    R.info v = 0 ↔ ∀ i, R.D i v = 0 := by
  constructor
  · intro hz i
    have hn (j) : 0 ≤ R.D j v * R.D j v / R.Q j 0 :=
      div_nonneg (mul_self_nonneg _) (R.positive j)
    have hi : R.D i v * R.D i v / R.Q i 0 ≤ 0 :=
      (single_le_sum (f := fun j => R.D j v * R.D j v / R.Q j 0)
        (fun j _ => hn j) (mem_univ i)).trans_eq hz
    by_cases he : R.Q i 0 = 0
    · exact R.null i v he
    have hh := (div_eq_zero_iff.mp (hi.antisymm (hn i))).resolve_right he
    exact mul_self_eq_zero.mp hh
  · intro h
    simp [info,form,h]

theorem nullspace (v : E) : R.info v = 0 ↔ ∀ w, R.form v w = 0 := by
  constructor
  · intro h w
    simp [form,(R.kernel_iff v).mp h]
  · exact fun h => h v

theorem lawBound : LawBound R.Q R.info := ⟨R.law,fun v => (R.info_eq v).le⟩

end Reference

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
