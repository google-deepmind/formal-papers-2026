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

public import Papers.quantum_learning_and_measurement.LearnBridgeLinePartial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Convergence to the actual response of the deterministic classical drive
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

theorem layer_majorant (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (l : List (Stamp ι)) (k : ℕ) :
    ‖coefficient i c q f k l‖ ≤ bound (2*a) k * B := by
  rw [coefficient,norm_div,Complex.norm_natCast,bound,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((layer_test i hc h hq k).bounded l) (Nat.cast_nonneg _)

theorem coefficient_sum (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (l : List (Stamp ι)) :
    Summable fun k => coefficient i c q f k l :=
  Summable.of_norm_bounded ((bound_sum (2*a)).summable.mul_right B)
    (layer_majorant i hc h hq l)

variable [Fintype ι] (R : Receiver ι H G)

theorem rest_bound (i : ι) (hc : Envelope c a) (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ‖rest R i c k q l‖ ≤ bound (2*a*q) k := by
  induction k generalizing q l with
  | zero =>
    simpa [rest,partialSum,bound] using face_bound R (generator R i hc) (directed_skew R i c) hq.1 l
  | succ k ih =>
    have he := bound_antiderivative (2*a) hq.1 k
    simp only [sub_zero] at he
    rw [rest_next R i hc hl hq,← he]
    have hi : Continuous (fun t => 2*a * bound (2*a*t) k) := by unfold bound; fun_prop
    refine norm_integral_le_of_norm_le (hi.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [act,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hu (x : Bool) := ih (hl.cons ht hq.2 (x,i)) (subset_unit hq.2 ht)
    refine (mul_le_mul (hc.bound t) ((norm_add_le _ _).trans
      (add_le_add (hu false) (hu true))) (norm_nonneg _) hc.nonneg).trans_eq ?_
    ring

theorem classical_series (i : ι) (hc : Envelope c a) (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k => coefficient i c q R.word k l) (face R (directed R i c) q l) := by
  have hu := coefficient_sum i hc R.word_tested hq l
  have hv := hu.hasSum.tendsto_sum_nat
  have hx : Tendsto (fun k => rest R i c k q l) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => rest_bound R i hc hl hq k)
      (bound_sum (2*a*q)).summable.tendsto_atTop_zero
  have he := tendsto_nhds_unique hx
    ((tendsto_const_nhds (x := face R (directed R i c) q l)).sub hv)
  exact (sub_eq_zero.mp he.symm).symm ▸ hu.hasSum


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
