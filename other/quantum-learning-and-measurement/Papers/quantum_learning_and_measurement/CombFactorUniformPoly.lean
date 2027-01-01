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

public import Papers.quantum_learning_and_measurement.CombFactorMaximum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous accuracy of finite quadratic maximizations

The witness polynomials may depend on the tester. A single degree
bound works for every tester, by a directed open cover of the compact
set of normalizations.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise
variable {J : Response P}

theorem uniform_polynomial_limit (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hj : ContinuousOn J.top boundary) (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : BddAbove (allDualValues κ J))
    {L : Sq P ℂ →ₗ[ℝ] ℝ} (hL : Set.EqOn L (fun F => dualCost κ F J.top) (testers P)) :
    TendstoUniformlyOn (fun n F => polynomialCost κ F J.top n)
      (fun F => dualCost κ F J.top) atTop (testers P) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  let U := fun n : ℕ => {F : Sq P ℂ | ∃ C : Coeff (history P) n,
    L F - ε < score κ F J.top (polynomialTrials κ (history P) n C)}
  have hu (n : ℕ) : IsOpen (U n) := by
    unfold U
    rw [Set.ofPred_exists]
    apply isOpen_iUnion
    intro C
    have hc := (scoreLinear hk (polynomial_admissible hk C) hj).continuous_of_finiteDimensional
    exact isOpen_lt (L.continuous_of_finiteDimensional.sub continuous_const) hc
  have hm : Monotone U := by
    intro m n hmn F hF
    obtain ⟨C,hC⟩ := hF
    obtain ⟨D,hD⟩ := polynomialScores_mono κ F J.top hmn
      (show score κ F J.top (polynomialTrials κ (history P) m C) ∈
        polynomialScores κ F J.top m from ⟨C,rfl⟩)
    exact ⟨D,hC.trans_eq hD.symm⟩
  have hc : testers P ⊆ ⋃ n, U n := by
    rintro _ ⟨G,t,rfl⟩
    have ht := polynomial_limit hk t.positive hj hs (individual_bounded hb _ t.mem)
    have he' : L t.F - ε < dualCost κ t.F J.top := by
      rw [show L t.F = dualCost κ t.F J.top from hL t.mem]
      exact sub_lt_self _ he
    obtain ⟨n,hn⟩ := (ht.eventually_const_lt he').exists
    obtain ⟨C,hC⟩ := (polynomial_maximum hk t.positive hj hs n).1
    exact Set.mem_iUnion.mpr ⟨n,C,hn.trans_eq hC.symm⟩
  obtain ⟨N,hN⟩ := (testers_compact ha ho).elim_directed_cover U hu hc hm.directed_le
  filter_upwards [eventually_ge_atTop N] with n hn
  rintro _ ⟨G,t,rfl⟩
  obtain ⟨C,hC⟩ := hm hn (hN t.mem)
  have hg := polynomial_maximum hk t.positive hj hs n
  have hlt : L t.F - ε < polynomialCost κ t.F J.top n := hC.trans_le (hg.2 ⟨C,rfl⟩)
  have hle := (dualCost_lub hk (individual_bounded hb _ t.mem)).1
    (polynomialScores_subset hk _ _ n hg.1)
  rw [show L t.F = dualCost κ t.F J.top from hL t.mem] at hlt
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith only [hlt]

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
