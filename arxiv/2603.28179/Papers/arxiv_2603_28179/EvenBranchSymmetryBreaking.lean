module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "Critical phase
   transitions in minimum-energy configurations for the exponential kernel family $e^{-|x-y|^q}$
   on the unit interval", arXiv:2603.28179 (v2), https://arxiv.org/abs/2603.28179. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: asymmetric
   one-interior-point counterexample and even-branch transition certificate at k = 6,
   q = 29/25 in Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2603_28179.CriticalExponents
public import Papers.arxiv_2603_28179.EvenBranchCertificate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Even-branch symmetry breaking at six points

This module connects the pure-kernel interval certificate in
`Papers.arxiv_2603_28179.EvenBranchCertificate` directly to `evenBranchDiff`,
`endpointOptimalExponents`, and `globalCriticalExponent` from
`Papers.arxiv_2603_28179.CriticalExponents`, showing that at `k = 6` (`m = 3`) and
`q = 29/25`, the symmetric two-interior-point branch already attains its minimum at the
balanced endpoint (`evenBranchDiff 3 (29 / 25) = 0`), while the asymmetric configuration
`(0, 0, 0, 3/4, 1, 1)` has strictly lower energy, forcing
`(29 / 25 : ℝ) ≤ globalCriticalExponent 6`.
-/

@[expose] public section

namespace Papers.arxiv_2603_28179

open Set Finset

private lemma sum_Ioi_eq_sum_ite {k : ℕ} (f : Fin k → ℝ) (i : Fin k) :
    (∑ j ∈ Finset.Ioi i, f j) = ∑ j : Fin k, if i < j then f j else 0 := by
  have hIoi : Finset.Ioi i = Finset.univ.filter (fun j : Fin k ↦ i < j) := by
    ext j
    simp
  rw [hIoi, Finset.sum_filter]

/-- At `m = 3` and `q = 29/25`, the infimum of the symmetric even branch over `[0, 1/2]`
equals the balanced endpoint energy. -/
theorem sInf_evenInteriorConfig_three_eq_evenEndpointConfig :
    sInf ((fun a : ℝ ↦ pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a)) ''
      Set.Icc (0 : ℝ) (1 / 2)) =
      pointEnergy 6 (29 / 25) (evenEndpointConfig 3) := by
  have hlower : ∀ y ∈
      ((fun a : ℝ ↦ pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a)) ''
        Set.Icc (0 : ℝ) (1 / 2)),
      pointEnergy 6 (29 / 25) (evenEndpointConfig 3) ≤ y := by
    rintro _ ⟨a, ha, rfl⟩
    exact EvenBranchCertificate.symmetric_branch_minimized_at_zero a ha
  have hmem : pointEnergy 6 (29 / 25) (evenEndpointConfig 3) ∈
      ((fun a : ℝ ↦ pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a)) ''
        Set.Icc (0 : ℝ) (1 / 2)) := by
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hq : (0 : ℝ) < 29 / 25 := by norm_num
    change pointEnergy (2 * 3) (29 / 25) (evenInteriorConfig 3 0) =
      pointEnergy (2 * 3) (29 / 25) (evenEndpointConfig 3)
    rw [pointEnergy_evenInteriorConfig (by norm_num : 1 ≤ 3) ⟨le_rfl, by norm_num⟩ hq,
      pointEnergy_evenEndpointConfig 3 hq]
    simp only [sub_zero, mul_zero, Real.zero_rpow hq.ne', Real.one_rpow, neg_zero, Real.exp_zero]
    ring
  exact le_antisymm (csInf_le ⟨_, hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

/-- At `m = 3` and `q = 29/25`, the even symmetric-branch difference vanishes. -/
theorem evenBranchDiff_three_twentyNine_div_twentyFive_eq_zero :
    evenBranchDiff 3 (29 / 25) = 0 := by
  rw [evenBranchDiff_def, sInf_evenInteriorConfig_three_eq_evenEndpointConfig]
  ring

/-- At `q = 29/25`, the balanced six-point endpoint configuration is not a global minimizer. -/
theorem not_isMinOn_pointEnergy_six_twentyNine_div_twentyFive_evenEndpointConfig :
    ¬ IsMinOn (pointEnergy 6 (29 / 25)) (orderedUnitConfigs 6) (evenEndpointConfig 3) := by
  intro hmin
  have hle :
      pointEnergy 6 (29 / 25) (evenEndpointConfig 3) ≤
        pointEnergy 6 (29 / 25) EvenBranchCertificate.witnessConfig :=
    hmin EvenBranchCertificate.asymmetric_witness_admissible
  exact not_lt_of_ge hle EvenBranchCertificate.witness_beats_balanced_endpoint

private lemma pointEnergy_evenEndpointConfig_le_of_isEndpointSupported {x : Fin 6 → ℝ}
    (hx : IsEndpointSupported x) :
    pointEnergy 6 (29 / 25) (evenEndpointConfig 3) ≤ pointEnergy 6 (29 / 25) x := by
  have hexp : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hend : pointEnergy 6 (29 / 25) (evenEndpointConfig 3) = 6 + 9 * Real.exp (-1) := by
    change pointEnergy (2 * 3) (29 / 25) (evenEndpointConfig 3) = 6 + 9 * Real.exp (-1)
    rw [pointEnergy_evenEndpointConfig 3 (by norm_num)]
    norm_num
  rw [hend, pointEnergy_apply]
  simp only [sum_Ioi_eq_sum_ite, Fin.sum_univ_six, Fin.lt_def]
  have hx' : ∀ i : Fin 6, x i = 0 ∨ x i = 1 := isEndpointSupported_iff.mp hx
  rcases hx' 0 with h0 | h0 <;> rcases hx' 1 with h1 | h1 <;>
    rcases hx' 2 with h2 | h2 <;> rcases hx' 3 with h3 | h3 <;>
    rcases hx' 4 with h4 | h4 <;> rcases hx' 5 with h5 | h5
  all_goals
    rw [h0, h1, h2, h3, h4, h5]
    simp only [expKernel_apply]
    norm_num
    linarith [hexp]

/-- The exponent `29/25` is not endpoint-optimal for six points. -/
theorem twentyNine_div_twentyFive_not_mem_endpointOptimalExponents_six :
    (29 / 25 : ℝ) ∉ endpointOptimalExponents 6 := by
  intro hmem
  rw [endpointOptimalExponents_def] at hmem
  obtain ⟨x, hx, hmin⟩ :=
    exists_isMinOn_pointEnergy 6 (q := (29 / 25 : ℝ)) (by norm_num)
  have hlower :
      pointEnergy 6 (29 / 25) (evenEndpointConfig 3) ≤ pointEnergy 6 (29 / 25) x :=
    pointEnergy_evenEndpointConfig_le_of_isEndpointSupported (hmem.2 x hx hmin)
  have hle :
      pointEnergy 6 (29 / 25) x ≤
        pointEnergy 6 (29 / 25) EvenBranchCertificate.witnessConfig :=
    hmin EvenBranchCertificate.asymmetric_witness_admissible
  exact not_lt_of_ge (hlower.trans hle) EvenBranchCertificate.witness_beats_balanced_endpoint

/-- The exponent `29/25` lies below the six-point global critical exponent. -/
theorem twentyNine_div_twentyFive_le_globalCriticalExponent_six :
    (29 / 25 : ℝ) ≤ globalCriticalExponent 6 := by
  rw [globalCriticalExponent_def]
  refine le_csInf (endpointOptimalExponents_nonempty (by decide)) ?_
  intro r hr
  by_contra hnot
  exact twentyNine_div_twentyFive_not_mem_endpointOptimalExponents_six
    (endpointOptimalExponents_mem_of_lt hr (lt_of_not_ge hnot))

/-- There is an exponent above one at which the six-point symmetric branch difference vanishes
but the exponent is not endpoint-optimal. -/
theorem exists_q_evenBranchDiff_eq_zero_and_not_mem_endpointOptimalExponents_six :
    ∃ q : ℝ, 1 < q ∧ evenBranchDiff 3 q = 0 ∧ q ∉ endpointOptimalExponents 6 :=
  ⟨29 / 25, by norm_num, evenBranchDiff_three_twentyNine_div_twentyFive_eq_zero,
    twentyNine_div_twentyFive_not_mem_endpointOptimalExponents_six⟩

end Papers.arxiv_2603_28179

end
