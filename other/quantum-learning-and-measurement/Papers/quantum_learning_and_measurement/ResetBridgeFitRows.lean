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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitSeparate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {q q' : Report n}

/-- `denom` is given by `square q X + h ^ 2`. -/
def denom (q : Report n) (X : Mat n) (h : ℝ) := square q X + h ^ 2

/-- `normalizedMean` is given by `mean q X / √(denom q Y h)`. -/
def normalizedMean (Y : Mat n) (h : ℝ) (q : Report n) (X : Mat n) :=
  mean q X / √(denom q Y h)

omit [DecidableEq n] [Nonempty n] in
lemma denom_continuous (Y : Mat n) (h : ℝ) :
    Continuous (fun q : Report n => denom q Y h) := by
  simp only [denom, square, rp_comm _ Y]
  exact ((continuous_rp Y).comp continuous_snd.snd).add continuous_const

omit [Nonempty n] in
lemma denom_pos (hy : proc V Y) (hh : 0 < h) (hq : q ∈ reports V) :
    0 < denom q Y h :=
  add_pos_of_nonneg_of_pos (square_bounds hq hy).1 (sq_pos_of_pos hh)

omit [DecidableEq n] [Nonempty n] in
lemma normMean_sub (Y : Mat n) (h : ℝ) (q : Report n) (X Z : Mat n) :
    normalizedMean Y h q (X - Z) = normalizedMean Y h q X - normalizedMean Y h q Z := by
  rw [normalizedMean,normalizedMean,normalizedMean,mean,rp_sub,sub_div]; rfl

/-- `realRow` is given by `(√(denom q Y h))⁻¹ • (pairMap q.2.1).domRestrict (space V)`. -/
def realRow (V : Submodule ℝ (Mat n)) (Y : Mat n) (h : ℝ) (q : Report n) :
    space V →ₗ[ℝ] ℝ :=
  (√(denom q Y h))⁻¹ • (pairMap q.2.1).domRestrict (space V)

omit [DecidableEq n] [Nonempty n] in
lemma realRow_apply (Y : Mat n) (h : ℝ) (q : Report n) (x : space V) :
    realRow V Y h q x = normalizedMean Y h q x := by
  rw [normalizedMean, div_eq_inv_mul]
  rfl

theorem real_design (hv : traceless V) (hp : 0 < dim V) (hy : proc V Y) (hh : 0 < h) :
    ∃ v : Slots V → Report n, (∀ i, v i ∈ reports V) ∧
      ∀ q ∈ reports V, ∀ D ∈ space V,
        normalizedMean Y h q D ^ 2 ≤ ∑ i, normalizedMean Y h (v i) D ^ 2 := by
  have hc (x : space V) : ContinuousOn (fun q => realRow V Y h q x) (reports V) := by
    simp only [realRow_apply, normalizedMean, mean, rp_comm _ (x : Mat n)]
    refine ((continuous_rp _).comp continuous_snd.fst).continuousOn.div
      (denom_continuous Y h).sqrt.continuousOn (fun _ hq => ?_)
    exact (Real.sqrt_pos.mpr (denom_pos hy hh hq)).ne'
  have hs (x : space V) (hx : ∀ q ∈ reports V, realRow V Y h q x = 0) : x = 0 := by
    apply Subtype.ext
    apply report_separating hv x.prop.2
    intro q hq
    have he := hx q hq
    rw [realRow_apply,normalizedMean,div_eq_zero_iff] at he
    exact he.resolve_right (Real.sqrt_pos.mpr (denom_pos hy hh hq)).ne'
  obtain ⟨v, hv, h⟩ := Design.rows hp (compact_reports V) (realRow V Y h) hc hs
  refine ⟨v,hv,fun q hq D hD => ?_⟩
  simpa only [realRow_apply] using! h q hq ⟨D,hD⟩

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
