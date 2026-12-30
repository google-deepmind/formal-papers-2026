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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorTail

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

open Real

theorem many_tails {n m : ℕ} (hn : 0 < n) (hm : m ≤ 9 ^ (2 * n)) :
    (m : ℝ) * (2 * exp (-18*n)) ≤ 1/100 := by
  have he : 2^18 ≤ exp (18 : ℝ) := by
    have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith [exp_one_gt_d9] :
      (2 : ℝ) ≤ exp 1) 18
    rw [← exp_natCast_mul] at ha
    norm_num at ha
    norm_num
    exact ha
  have hb : 9^2 / exp (18 : ℝ) ≤ 1/200 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith
  calc
    _ ≤ (9:ℝ)^(2*n) * (2 * exp (-18*n)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hm
    _ = 2 * (9^2/exp (18:ℝ))^n := by
      rw [pow_mul,div_pow,← exp_natCast_mul, neg_mul,exp_neg,mul_comm (n:ℝ)]
      ring
    _ ≤ 2 * (1/200) := mul_le_mul_of_nonneg_left
      ((pow_le_of_le_one (by positivity) (hb.trans (by norm_num)) hn.ne').trans hb)
      (by norm_num)
    _ = _ := by norm_num

omit [DecidableEq κ]
theorem net_tail {V : Type} {n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (S : Finset V) (hm : S.card ≤ 9 ^ (2 * n)) (a : V → κ → ℝ)
    (ha : ∀ v ∈ S, ∑ i, a v i ^ 2 ≤ 1)
    {bad : Set (κ → ℝ)} (hmB : MeasurableSet bad)
    (hb : ∀ x ∈ bad, ∃ v ∈ S, threshold n h ≤ |∑ i, a v i * x i|) :
    (∫ x in box κ h, bad.indicator (fun y => root h y ^ 2) x) ≤ 1/100 := by
  let F := fun (v : V) (x : κ → ℝ) =>
    root h x ^ 2 * envelope (tilt n h) (threshold n h) (a v) x
  have hc (v : V) : Continuous (F v) :=
    ((root_cont h).pow 2).mul (envelope_cont _ _ _)
  have hp (v : V) (x : κ → ℝ) : 0 ≤ F v x :=
    mul_nonneg (sq_nonneg _) (envelope_nonneg _ _ _ _)
  have he (x : κ → ℝ) :
      bad.indicator (fun y => root h y ^ 2) x ≤ ∑ v ∈ S, F v x := by
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx]
      obtain ⟨v,hv,hy⟩ := hb x hx
      refine le_trans ?_ (Finset.single_le_sum (f := fun u => F u x)
        (fun u _ => hp u x) hv)
      exact le_mul_of_one_le_right (sq_nonneg _) (envelope_one
        (by unfold tilt; positivity) (a v) x hy)
    rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun u _ => hp u x
  have hg : IntegrableOn (fun x : κ → ℝ => root h x ^ 2) (box κ h) :=
    ((root_cont h).pow 2).continuousOn.integrableOn_Icc
  refine (setIntegral_mono_on (hg.indicator hmB)
    ((continuous_finsetSum S (fun v _ => hc v)).continuousOn.integrableOn_Icc)
    measurableSet_Icc (fun x _ => he x)).trans ?_
  have hi (v : V) : IntegrableOn (F v) (box κ h) := (hc v).continuousOn.integrableOn_Icc
  rw [integral_finsetSum S (fun i _ => hi i)]
  apply (Finset.sum_le_sum fun v hv => tail hh (a v) (ha v hv) n).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact many_tails hn hm

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
