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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockPartial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Factorial approximation for the unitary response to multiple channels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

theorem layer_majorant (h : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (l : List (Stamp ι)) (k : ℕ) :
    ‖coefficient R q f k l‖ ≤ bound (2*G) k * B := by
  rw [coefficient,norm_div,Complex.norm_natCast,bound,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((layer_test R h hq k).bounded l) (Nat.cast_nonneg _)

theorem coefficient_sum (h : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (l : List (Stamp ι)) :
    Summable fun k => coefficient R q f k l :=
  Summable.of_norm_bounded ((bound_sum (2*G)).summable.mul_right B)
    (layer_majorant R h hq l)


theorem rest_bound (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ‖rest R k q l‖ ≤ bound (2*G*q) k := by
  induction k generalizing q l with
  | zero =>
    simpa [rest,partialSum,bound] using face_bound R (generator R) (directed_skew R) hq.1 l
  | succ k ih =>
    have he := bound_antiderivative (2*G) hq.1 k
    simp only [sub_zero] at he
    rw [rest_next R hl hq,← he]
    have hi : Continuous (fun t => 2*G * bound (2*G*t) k) := by unfold bound; fun_prop
    refine norm_integral_le_of_norm_le (hi.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hG := nonneg R
    have ht' := ht.1
    exact act_local R (by unfold bound; positivity) fun v =>
      ih (hl.cons ht hq.2 v) (subset_unit hq.2 ht)

theorem full_series (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k => coefficient R q R.word k l) (face R (directed R) q l) := by
  have hu := coefficient_sum R R.word_tested hq l
  have hv := hu.hasSum.tendsto_sum_nat
  have hx : Tendsto (fun k => rest R k q l) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => rest_bound R hl hq k)
      (bound_sum (2*G*q)).summable.tendsto_atTop_zero
  have he := tendsto_nhds_unique hx
    ((tendsto_const_nhds (x := face R (directed R) q l)).sub hv)
  exact (sub_eq_zero.mp he.symm).symm ▸ hu.hasSum


theorem expectation :
    face R (directed R) 1 [] =
      inner ℂ (evolve (directed R) 0 1 R.input) (R.observe (evolve (directed R) 0 1 R.input)) := by
  simp only [face, Receiver.stock, List.nil_append, Wick.sorted, List.insertionSort_cons,
    List.insertionSort_nil, List.orderedInsert_nil]
  change inner ℂ R.input ((evolve (directed R) 0 1).adjoint
    ((R.observe * (1 : Op H)) (evolve (directed R) 0 1 R.input))) = _
  rw [mul_one,ContinuousLinearMap.adjoint_inner_right]

theorem error (k : ℕ) :
    ‖inner ℂ (evolve (directed R) 0 1 R.input) (R.observe (evolve (directed R) 0 1 R.input)) -
      partialSum R 1 R.word k []‖ ≤ bound (2*G) k := by
  rw [← expectation]
  simpa only [rest,mul_one] using rest_bound R (l := []) (q := 1) (by simp [Ahead])
    ⟨zero_le_one,le_rfl⟩ k


end Dyson
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
