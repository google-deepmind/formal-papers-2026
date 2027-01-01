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

public import Papers.quantum_learning_and_measurement.StopBridgeBitAdaptive
public import Papers.quantum_learning_and_measurement.BlockCubature

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {Ω V W T : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {good : Ω → Prop} {f : Ω → V} {m n : ℕ}

/-- `Exact` is given by `(∑ i, w i • f (b i)) = ∫ x, f x ∂μ`. -/
def Exact (μ : Measure Ω) (b : Fin n → Ω) (w : Fin n → ℝ) (f : Ω → V) :=
  (∑ i, w i • f (b i)) = ∫ x, f x ∂μ

theorem quadrature [IsFiniteMeasure μ] (hg : ∀ᵐ x ∂μ, good x) (hf : Integrable f μ) :
    ∃ (n : ℕ) (b : Fin n → Ω) (w : Fin n → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = μ.real Set.univ) ∧ Exact μ b w f := by
  classical
  by_cases hz : μ = 0
  · subst μ
    exact ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,by simp,by simp [Exact]⟩
  let _ : NeZero μ := ⟨hz⟩
  obtain ⟨x₀,hx₀⟩ := hg.exists
  let best := fun x => if good x then x else x₀
  have hb (x : Ω) : good (best x) := by unfold best;split <;> assumption
  have he : f =ᵐ[μ] fun x => f (best x) := by
    filter_upwards [hg] with x hx
    simp [best,hx]
  let c := μ Set.univ
  have hc : c ≠ 0 := Measure.measure_univ_ne_zero.mpr hz
  have ht : c ≠ ∞ := measure_ne_top _ _
  have hp := ENNReal.toReal_pos hc ht
  let ν := c⁻¹ • μ
  let _ : IsProbabilityMeasure ν := ⟨ENNReal.inv_mul_cancel hc ht⟩
  have hi : Integrable (fun x => f (best x)) ν :=
    (hf.congr he).smul_measure (ENNReal.inv_ne_top.mpr hc)
  obtain ⟨n,b,w,hw,hs,hi'⟩ := QuantumLearning.Block.Cubature.quadrature hi
  refine ⟨n,best ∘ b,fun i => c.toReal * w i,fun _ => hb _,
    fun i => mul_nonneg hp.le (hw i),?_,?_⟩
  · rw [← Finset.mul_sum,hs,mul_one]
    rfl
  · simp only [Exact,Function.comp_apply,mul_smul,← Finset.smul_sum,hi',ν,
      integral_smul_measure,ENNReal.toReal_inv,smul_inv_smul₀ hp.ne']
    exact integral_congr_ae he.symm

end Phase.Certification.Integrated.Sampling
end

end Papers.quantum_learning_and_measurement
