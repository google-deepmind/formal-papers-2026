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

public import Papers.quantum_learning_and_measurement.LearnBridgeCosineFilter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-particle norm seen by the matched probe
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick


open scoped Classical in
theorem lag_projection (hm : 0 < m) (hn : 0 ≤ n) (t : ℝ) :
    (∫ r in time, cosine m r * Real.cos (freq n * (t-r))) =
      cosine n t * matched m n := by
  have he (r : ℝ) : cosine m r * Real.cos (freq n * (t-r)) =
      cosine n t * (cosine n r * cosine m r) + sine n t * (sine n r * cosine m r) := by
    rw [mul_sub,Real.cos_sub]
    unfold cosine sine
    ring
  simp_rw [he]
  have hi : IntegrableOn (fun r => cosine n r * cosine m r) time :=
    (show Continuous (fun r => cosine n r * cosine m r) by
      unfold cosine
      fun_prop).integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hj : IntegrableOn (fun r => sine n r * cosine m r) time :=
    (show Continuous (fun r => sine n r * cosine m r) by
      unfold cosine sine
      fun_prop).integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    cosine_orthogonal hm hn,sine_orthogonal hm hn,mul_zero,add_zero]

variable {z : Line} (i : ι) (h : admissible M s z)

open scoped Classical in
theorem field_component (hm : 0 < m) (hn : 0 ≤ z.1) (t : ℝ) :
    inner ℂ ((spike i h).field i t) ((spike i h).component (2*m) (i,false)) =
      ((z.2 * (cosine z.1 t * matched m z.1) : ℝ) : ℂ) := by
  let P := spike i h
  rw [Spectrum.component,← integral_inner (P.component_int (2*m) (i,false)),
    ← lag_projection hm hn,← integral_const_mul,← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ico fun r _ => ?_
  simp only [inner_smul_right,Spectrum.field_pair,cosine_profile,P,paired_kernel,
    Complex.ofReal_mul]
  ring

open scoped Classical in
theorem component_energy (hm : 0 < m) (hn : 0 ≤ z.1) :
    ‖(spike i h).component (2*m) (i,false)‖^2 = z.2 * (matched m z.1)^2 := by
  let P := spike i h
  have he : inner ℂ (P.component (2*m) (i,false)) (P.component (2*m) (i,false)) =
      ((z.2 * (matched m z.1)^2 : ℝ) : ℂ) := by
    conv_lhs => arg 3; unfold Spectrum.component
    rw [← integral_inner (P.component_int (2*m) (i,false))]
    have hh : z.2 * matched m z.1^2 =
        (z.2 * matched m z.1) * ∫ t in time, cosine z.1 t * cosine m t := by
      rw [cosine_orthogonal hm hn]
      ring
    rw [hh,← integral_const_mul,← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
    change inner ℂ (P.component (2*m) (i,false))
      ((realTone (2*m) false t : ℂ) • P.field i t) = _
    rw [inner_smul_right,← inner_conj_symm,field_component i h hm hn t,
      Complex.conj_ofReal,cosine_profile]
    push_cast
    ring
  rw [inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
