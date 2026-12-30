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

public import Papers.quantum_learning_and_measurement.GuardedPhaseStationary
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact optimization over panel strengths

Compactness gives a maximizer in the closed cube. Its normalized signal
contributions solve the certificate minimization on the positive simplex.
Both extrema are attained. For at least three panels each optimizer is
unique, by the equality case of the weighted product estimate.
-/

open Finset
noncomputable section
namespace QuantumLearning.GuardedPhase

variable {ι : Type*}

theorem cube_compact (ι : Type*) : IsCompact (cube ι) :=
  isCompact_pi_infinite (s := fun _ : ι => Set.Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)

variable [Fintype ι] {d C b x p q : ι → ℝ}

theorem response_continuous (hC : ∀ i, 0 < C i) (d : ι → ℝ) :
    Continuous (response d C) := by
  have hs : Continuous (signal d) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)
  have hn : Continuous (normalizer C) := by
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_const.add (continuous_const.mul ((continuous_apply i).pow 2))).sqrt
  exact hs.div hn fun b => (normalizer_pos hC b).ne'

theorem exists_max (hC : ∀ i, 0 < C i) (d : ι → ℝ) :
    ∃ b ∈ cube ι, ∀ x ∈ cube ι, response d C x ≤ response d C b := by
  have hne : (cube ι).Nonempty := ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨b,hb,hmax⟩ := (cube_compact ι).exists_isMaxOn hne (response_continuous hC d).continuousOn
  exact ⟨b,hb,isMaxOn_iff.mp hmax⟩

variable [Nonempty ι]

theorem balanced_exists (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i) :
    ∃ p ∈ simplex ι, Balanced d C p := by
  obtain ⟨b,hb,hmax⟩ := exists_max hC d
  have h := stationary_of_max hd hC hb hmax
  exact ⟨shares d b,shares_mem hd h,balanced_shares hd hb h⟩

theorem balanced_iff_min (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i) (hp : p ∈ simplex ι) :
    Balanced d C p ↔ ∀ q ∈ simplex ι, certificate d C p ≤ certificate d C q := by
  constructor
  · intro h q hq
    exact (balanced_attains hp h).symm.trans_le (response_bound hq hd hC (strengths_mem hp _))
  · intro h
    obtain ⟨q,hq,hbal⟩ := balanced_exists hd hC
    refine balanced_of_equality hp hd hC (strengths_mem hq C)
      (le_antisymm (response_bound hp hd hC (strengths_mem hq C)) ?_)
    exact (h q hq).trans_eq (balanced_attains hq hbal).symm

theorem shares_of_balanced (hd : ∀ i, 0 < d i) (hp : p ∈ simplex ι) (h : Balanced d C p) :
    shares d (strengths C p) = p := by
  obtain ⟨R,hr⟩ := h
  have hs : signal d (strengths C p) = R := by
    rw [signal, sum_congr rfl (fun i _ => hr i), ← mul_sum, hp.2, mul_one]
  have hR : 0 < R := (peak_pos hp hd C).trans_eq (peak_eq hp hr)
  funext i
  rw [shares,hs,hr i,mul_div_cancel_left₀ _ hR.ne']

/-- Matched primal and dual witnesses with a common value. -/
theorem max_min (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i) :
    ∃ p ∈ simplex ι, Balanced d C p ∧ strengths C p ∈ cube ι ∧
      shares d (strengths C p) = p ∧
      response d C (strengths C p) = certificate d C p ∧
      IsGreatest (response d C '' cube ι) (certificate d C p) ∧
      IsLeast (certificate d C '' simplex ι) (certificate d C p) := by
  obtain ⟨p,hp,h⟩ := balanced_exists hd hC
  have ht := strengths_mem hp C
  have he := balanced_attains hp h
  refine ⟨p,hp,h,ht,shares_of_balanced hd hp h,he,⟨⟨_,ht,he⟩,?_⟩,⟨⟨_,hp,rfl⟩,?_⟩⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact response_bound hp hd hC hb
  · rintro _ ⟨q,hq,rfl⟩
    exact (balanced_iff_min hd hC hp).mp h q hq

theorem value_identity (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i) :
    sSup (response d C '' cube ι) = sInf (certificate d C '' simplex ι) := by
  obtain ⟨_,_,_,_,_,_,hmax,hmin⟩ := max_min hd hC
  rw [hmax.csSup_eq,hmin.csInf_eq]

theorem stationary_unique (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i)
    (hn : 3 ≤ Fintype.card ι) (hb : b ∈ cube ι) (hx : x ∈ cube ι)
    (h : Stationary d C b) (h' : Stationary d C x) :
    b = x := by
  have hp := shares_mem hd h'
  have he := (equality_iff hp hd hC hb).mpr ⟨h,balanced_shares hd hx h'⟩
  exact (equality_strengths hp hd hC hb hn he).trans (strengths_shares hd hx h')

theorem balanced_unique (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i)
    (hn : 3 ≤ Fintype.card ι) (hp : p ∈ simplex ι) (hq : q ∈ simplex ι)
    (h : Balanced d C p) (h' : Balanced d C q) :
    p = q := by
  have hs := ((equality_iff hp hd hC (strengths_mem hp C)).mp (balanced_attains hp h)).1
  have he := (equality_iff hq hd hC (strengths_mem hp C)).mpr ⟨hs,h'⟩
  have ht := equality_strengths hq hd hC (strengths_mem hp C) hn he
  exact (shares_of_balanced hd hp h).symm.trans
    ((congrArg (shares d) ht).trans (shares_of_balanced hd hq h'))

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
