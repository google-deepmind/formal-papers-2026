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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseFiniteRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Asymptotic information per call and exact attainment
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {L n k : ℕ}


open Filter Topology

theorem Visible.rate_limit (hv : Visible v) (hl : 0 < L) :
    Tendsto (fun m : ℕ => bellman v L m / (m:ℝ)) atTop (𝓝 (price L v)) := by
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
    ((period L v:ℝ) * price L v)
  have hd := he.const_sub (price L v)
  rw [sub_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by positivity
    apply (le_div_iff₀ hm').mpr
    rw [sub_mul,div_mul_cancel₀ _ hm'.ne']
    linarith only [(hv.error hl m).2]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
      ((hv.bellman_upper hl m).trans_eq (mul_comm _ _))

theorem Visible.achievable_rate (hv : Visible v) (hl : 0 < L) :
    IsGreatest {a : ℝ | ∃ (m : ℕ) (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      0 < m ∧ Policy v L m P ∧ StopFilter.information P / (m:ℝ) = a} (price L v) := by
  constructor
  · obtain ⟨Ω,fo,P,hp,he⟩ := plan_optimal hv hl (period L v)
    have hn := hv.period_positive hl
    refine ⟨_,Ω,fo,P,hn,hp.policy,?_⟩
    rw [he,hv.divisible hl (dvd_refl _),mul_div_cancel_left₀ _ (by positivity)]
  · rintro _ ⟨m,_,_,_,hm,hp,rfl⟩
    exact (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
      (((hp.upper hv).trans (hv.bellman_upper hl m)).trans_eq (mul_comm _ _))

theorem reset_rate (hv : Valid v) (hl : 0 < L) :
    let k := min L ⌊1/(1-v^2)⌋₊
    Tendsto (fun m : ℕ => bellman v L m / (m:ℝ)) atTop
      (𝓝 (v^2 * k * (1-(1-v^2))^(k-1))) ∧
    (∀ m : ℕ, k ∣ m → bellman v L m =
      m*(v^2 * k * (1-(1-v^2))^(k-1))) := by
  have hu := visible hv
  dsimp only
  rw [← period_eq hv,← price_eq]
  exact ⟨hu.rate_limit hl,fun _ h => hu.divisible hl h⟩

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
