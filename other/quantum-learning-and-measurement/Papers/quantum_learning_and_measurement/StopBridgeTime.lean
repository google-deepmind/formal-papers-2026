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

public import Papers.quantum_learning_and_measurement.StopBridgeExclusive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Exclusive
open WordFamily StopHull.Tester

variable {ι Ω : Type} [DecidableEq ι] [Fintype ι] [Fintype Ω]
  {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {R : Ω → Type} [∀ w, Fintype (R w)]
  {S : Stream.Spaces n} {H : ∀ w, R w → Mat (Row n (slots w))}
  {X D : ∀ i, Mat (n i)} {s : ι → ℝ} {d : ℕ → ℝ} {m : ℕ} {time : ι → ℕ}

/-- Each branch uses at most one of the available choices at every time. -/
structure ClassicalTimes (slots : Ω → Finset ι) (time : ι → ℕ) (m : ℕ) : Prop where
  /-- `ClassicalTimes.before` has type `∀ i, time i < m`. -/
  before : ∀ i, time i < m
  /-- `ClassicalTimes.unique` has type `∀ w, ∀ i ∈ slots w, ∀ j ∈ slots w, time i = time j → i =
  j`. -/
  unique : ∀ w, ∀ i ∈ slots w, ∀ j ∈ slots w, time i = time j → i = j

omit [DecidableEq ι] [Fintype Ω] in
theorem ClassicalTimes.alternatives (ht : ClassicalTimes slots time m) (k : ℕ) :
    Alternatives slots (univ.filter (fun i => time i = k)) := by
  intro w i hi j hj hwi hwj
  exact ht.unique w i hwi j hwj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

omit [Fintype ι] in
theorem ClassicalTimes.fisher [Finite ι] (ht : ClassicalTimes slots time m) (hh : Test slots S H)
    (L : ∀ i, Lift (S i) (X i) (D i) (s i)) (hd : ∀ j < m, 0 ≤ d j)
    (hle : ∀ i, s i ≤ d (time i)) :
    WordFamily.fisher slots H X D ≤ (∑ j ∈ range m, d j) ^ 2 := by
  let _ := Fintype.ofFinite ι
  obtain ⟨B,hb⟩ := factors hh.total_psd
  let V := fun i => (L i).V
  let U := fun i => (L i).U
  have hg := hh.derivative_bound (V := V) (U := U) (fun i => (L i).factor)
    (fun i => (L i).tangent) hb
  let z := component slots B V U
  have hm : ∀ i ∈ (univ : Finset ι), time i ∈ range m :=
    fun i _ => mem_range.mpr (ht.before i)
  have ha : 2 * ‖∑ i, z i‖ ≤ ∑ j ∈ range m, d j := by
    rw [← sum_fiberwise_of_maps_to hm]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))
    rw [Finset.mul_sum]
    refine sum_le_sum fun j hj => (ht.alternatives j).group_bound hh hb L
      (hd j (mem_range.mp hj)) ?_
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact hle i
  rw [deriv_sum (J := univ) (fun _ => subset_univ _)] at hg
  apply hg.trans
  rw [show (4 : ℝ) = 2^2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ha 2

omit [Fintype ι] in
theorem ClassicalTimes.information [Finite ι] (ht : ClassicalTimes slots time m) (hh : Test slots S
    H)
    {f : ℝ → ∀ i, Mat (n i)} (hf : ∀ i, HasDerivAt (fun t => f t i) (D i) 0)
    (L : ∀ i, Lift (S i) (f 0 i) (D i) (s i)) (hd : ∀ j < m, 0 ≤ d j)
    (hle : ∀ i, s i ≤ d (time i)) :
    WordFamily.information slots H f 0 ≤ (∑ j ∈ range m, d j) ^ 2 := by
  let _ := Fintype.ofFinite ι
  rw [hh.information_eq (fun i => (L i).physical) hf]
  exact ht.fisher hh L hd hle

end Exclusive
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
