module

public import Papers.arxiv_2603_28179.CriticalExponents
public import Papers.arxiv_2603_28179.EvenBranchCertificate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source paper attribution (adapted work):
   Adapted from: Michael T. M. Emmerich, "Critical phase transitions in minimum-energy
   configurations for the exponential kernel family $e^{-|x-y|^q}$ on the unit interval",
   arXiv:2603.28179 (v2), https://arxiv.org/abs/2603.28179. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: asymmetric
   one-interior-point counterexample and even-branch transition certificate at k = 6,
   q = 29/25 in Lean 4; no endorsement by the original author is implied. See README.md.
-/

/-!
# Even-branch symmetry breaking at six points

This module bridges the pure-kernel interval certificate in
`Papers.arxiv_2603_28179.EvenBranchCertificate` to the critical-exponent definitions in
`Papers.arxiv_2603_28179.CriticalExponents`.

The certificate proves that the symmetric even branch is minimized at its balanced endpoint
configuration for `m = 3` and `q = 29/25`, while the asymmetric configuration
`(0,0,0,3/4,1,1)` has strictly smaller energy. The bridge transfers this result to
`evenBranchDiff`, `pointEnergy`, `endpointOptimalExponents`, and `globalCriticalExponent`.
-/

@[expose] public section

namespace Papers.arxiv_2603_28179

open Set Finset

/-! ### Certificate-to-critical-exponent bridges -/

/-- The critical-exponent point energy agrees with the certificate configuration energy. -/
theorem pointEnergy_eq_certificate_configEnergy (k : ℕ) (q : ℝ) (x : Fin k → ℝ) :
    pointEnergy k q x = EvenBranchCertificate.configEnergy k q x := by
  rw [pointEnergy_apply]
  have hIoi : ∀ i : Fin k,
      Finset.Ioi i = Finset.univ.filter (fun j : Fin k ↦ i < j) := by
    intro i
    ext j
    simp
  unfold EvenBranchCertificate.configEnergy
  simp_rw [hIoi, Finset.sum_filter]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [expKernel_apply]

/-- Membership in `orderedUnitConfigs` is equivalent to the certificate admissibility
predicate. -/
theorem mem_orderedUnitConfigs_iff_isOrderedConfig (k : ℕ) (x : Fin k → ℝ) :
    x ∈ orderedUnitConfigs k ↔ EvenBranchCertificate.IsOrderedConfig k x := by
  rw [mem_orderedUnitConfigs_iff]
  constructor
  · rintro ⟨hmono, hbounds⟩
    exact ⟨hmono, fun i ↦ hbounds i⟩
  · rintro ⟨hmono, hbounds⟩
    exact ⟨hmono, fun i ↦ ⟨(hbounds i).1, (hbounds i).2⟩⟩
/-- The balanced six-point endpoint configuration belongs to `orderedUnitConfigs 6`. -/
theorem evenEndpointConfig_three_mem_orderedUnitConfigs :
    evenEndpointConfig 3 ∈ orderedUnitConfigs 6 := by
  rw [evenEndpointConfig_def]
  exact endpointSplitConfig_mem_orderedUnitConfigs 6 3

/-- The asymmetric certificate witness belongs to `orderedUnitConfigs 6`. -/
theorem certificate_witnessConfig_mem_orderedUnitConfigs :
    EvenBranchCertificate.witnessConfig ∈ orderedUnitConfigs 6 :=
  (mem_orderedUnitConfigs_iff_isOrderedConfig 6 _).2
    EvenBranchCertificate.asymmetric_witness_admissible

private lemma sum_Ioi_eq_sum_ite {k : ℕ} (f : Fin k → ℝ) (i : Fin k) :
    (∑ j ∈ Finset.Ioi i, f j) = ∑ j : Fin k, if i < j then f j else 0 := by
  have hIoi : Finset.Ioi i = Finset.univ.filter (fun j : Fin k ↦ i < j) := by
    ext j
    simp
  rw [hIoi, Finset.sum_filter]
private lemma evenEndpointConfig_three_apply_zero : evenEndpointConfig 3 0 = 0 := by
  rw [evenEndpointConfig_def, endpointSplitConfig_apply]
  norm_num
private lemma evenEndpointConfig_three_apply_one : evenEndpointConfig 3 1 = 0 := by
  rw [evenEndpointConfig_def, endpointSplitConfig_apply]
  norm_num
private lemma evenEndpointConfig_three_apply_two : evenEndpointConfig 3 2 = 0 := by
  rw [evenEndpointConfig_def, endpointSplitConfig_apply]
  norm_num
private lemma evenEndpointConfig_three_apply_three : evenEndpointConfig 3 3 = 1 := by
  rw [evenEndpointConfig_def, endpointSplitConfig_apply]
  norm_num
private lemma evenEndpointConfig_three_apply_four : evenEndpointConfig 3 4 = 1 := by
  rw [evenEndpointConfig_def, endpointSplitConfig_apply]
  norm_num
private lemma evenEndpointConfig_three_apply_five : evenEndpointConfig 3 5 = 1 := by
  rw [evenEndpointConfig_def, endpointSplitConfig_apply]
  norm_num
private lemma evenInteriorConfig_three_apply_zero (a : ℝ) :
    evenInteriorConfig 3 a 0 = 0 := by
  rw [evenInteriorConfig_apply]
  norm_num
private lemma evenInteriorConfig_three_apply_one (a : ℝ) :
    evenInteriorConfig 3 a 1 = 0 := by
  rw [evenInteriorConfig_apply]
  norm_num
private lemma evenInteriorConfig_three_apply_two (a : ℝ) :
    evenInteriorConfig 3 a 2 = a := by
  rw [evenInteriorConfig_apply]
  norm_num
private lemma evenInteriorConfig_three_apply_three (a : ℝ) :
    evenInteriorConfig 3 a 3 = 1 - a := by
  rw [evenInteriorConfig_apply]
  norm_num
private lemma evenInteriorConfig_three_apply_four (a : ℝ) :
    evenInteriorConfig 3 a 4 = 1 := by
  rw [evenInteriorConfig_apply]
  norm_num
private lemma evenInteriorConfig_three_apply_five (a : ℝ) :
    evenInteriorConfig 3 a 5 = 1 := by
  rw [evenInteriorConfig_apply]
  norm_num

/-- At six points, the critical-exponent energy of the balanced endpoint configuration equals
the certificate endpoint energy. -/
theorem pointEnergy_evenEndpointConfig_three_eq_certificate :
    pointEnergy 6 (29 / 25) (evenEndpointConfig 3) =
      EvenBranchCertificate.endpointEnergy 3 := by
  rw [pointEnergy_apply]
  simp only [sum_Ioi_eq_sum_ite, Fin.sum_univ_six, Fin.lt_def,
    evenEndpointConfig_three_apply_zero, evenEndpointConfig_three_apply_one,
    evenEndpointConfig_three_apply_two, evenEndpointConfig_three_apply_three,
    evenEndpointConfig_three_apply_four, evenEndpointConfig_three_apply_five]
  simp only [expKernel_apply]
  norm_num
  unfold EvenBranchCertificate.endpointEnergy
  norm_num
  ring

/-- On the symmetric interval, the critical-exponent energy of the six-point interior
configuration equals the certificate branch energy. -/
theorem pointEnergy_evenInteriorConfig_three_eq_certificate {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a) =
      EvenBranchCertificate.branchEnergy 3 (29 / 25) a := by
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 / 2 := ha.2
  have h1a : 0 ≤ 1 - a := by linarith
  have h12a : 0 ≤ 1 - 2 * a := by linarith
  have hsub : 1 - a - a = 1 - 2 * a := by ring
  have hcancel : 1 - (1 - a) = a := by ring
  rw [pointEnergy_apply]
  simp only [sum_Ioi_eq_sum_ite, Fin.sum_univ_six, Fin.lt_def,
    evenInteriorConfig_three_apply_zero, evenInteriorConfig_three_apply_one,
    evenInteriorConfig_three_apply_two, evenInteriorConfig_three_apply_three,
    evenInteriorConfig_three_apply_four, evenInteriorConfig_three_apply_five]
  simp only [sub_zero, hsub, hcancel, abs_of_nonneg ha0, abs_of_nonneg h1a,
    abs_of_nonneg h12a, expKernel_apply]
  norm_num
  unfold EvenBranchCertificate.branchEnergy
  norm_num
  ring

private lemma pointEnergy_certificate_witness_lt_endpointEnergy :
    pointEnergy 6 (29 / 25) EvenBranchCertificate.witnessConfig <
      EvenBranchCertificate.endpointEnergy 3 := by
  rw [pointEnergy_eq_certificate_configEnergy]
  simpa only [EvenBranchCertificate.witnessExponent] using
    EvenBranchCertificate.witness_beats_balanced_endpoint

/-! ### Symmetric branch and global optimality -/
private theorem sInf_evenInteriorConfig_three_eq_endpointEnergy :
    sInf ((fun a : ℝ ↦ pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a)) ''
      Set.Icc (0 : ℝ) (1 / 2)) =
      EvenBranchCertificate.endpointEnergy 3 := by
  have hlower : ∀ y ∈
      ((fun a : ℝ ↦ pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a)) ''
        Set.Icc (0 : ℝ) (1 / 2)),
      EvenBranchCertificate.endpointEnergy 3 ≤ y := by
    rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [pointEnergy_evenInteriorConfig_three_eq_certificate (a := a) ha]
    simpa only [EvenBranchCertificate.witnessExponent] using
      EvenBranchCertificate.symmetric_branch_minimized_at_zero a ha.1 ha.2
  have hmem : EvenBranchCertificate.endpointEnergy 3 ∈
      ((fun a : ℝ ↦ pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a)) ''
        Set.Icc (0 : ℝ) (1 / 2)) := by
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    rw [pointEnergy_evenInteriorConfig_three_eq_certificate (a := 0) (by norm_num)]
    exact EvenBranchCertificate.branch_at_zero_eq_endpoint 3 (29 / 25) (by norm_num)
  exact le_antisymm (csInf_le ⟨_, hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

/-- At `m = 3` and `q = 29/25`, the even symmetric-branch difference vanishes. -/
theorem evenBranchDiff_three_twentyNine_div_twentyFive_eq_zero :
    evenBranchDiff 3 (29 / 25) = 0 := by
  rw [evenBranchDiff_def]
  have hs : sInf ((fun a : ℝ ↦ pointEnergy (2 * 3) (29 / 25) (evenInteriorConfig 3 a)) ''
      Set.Icc (0 : ℝ) (1 / 2)) = EvenBranchCertificate.endpointEnergy 3 :=
    sInf_evenInteriorConfig_three_eq_endpointEnergy
  have he : pointEnergy (2 * 3) (29 / 25) (evenEndpointConfig 3) =
      EvenBranchCertificate.endpointEnergy 3 :=
    pointEnergy_evenEndpointConfig_three_eq_certificate
  rw [hs, he]
  ring

/-- At `q = 29/25`, the balanced six-point endpoint configuration is not a global minimizer. -/
theorem not_isMinOn_pointEnergy_six_twentyNine_div_twentyFive_evenEndpointConfig :
    ¬ IsMinOn (pointEnergy 6 (29 / 25)) (orderedUnitConfigs 6) (evenEndpointConfig 3) := by
  intro hmin
  have hle :
      pointEnergy 6 (29 / 25) (evenEndpointConfig 3) ≤
        pointEnergy 6 (29 / 25) EvenBranchCertificate.witnessConfig :=
    hmin certificate_witnessConfig_mem_orderedUnitConfigs
  rw [pointEnergy_evenEndpointConfig_three_eq_certificate] at hle
  exact not_lt_of_ge hle pointEnergy_certificate_witness_lt_endpointEnergy
private lemma endpointEnergy_le_pointEnergy_of_isEndpointSupported {x : Fin 6 → ℝ}
    (hx : IsEndpointSupported x) :
    EvenBranchCertificate.endpointEnergy 3 ≤ pointEnergy 6 (29 / 25) x := by
  have hexp : Real.exp (-1 : ℝ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  have hx' : ∀ i : Fin 6, x i = 0 ∨ x i = 1 := isEndpointSupported_iff.mp hx
  have h0 : x 0 = 0 ∨ x 0 = 1 := hx' 0
  have h1 : x 1 = 0 ∨ x 1 = 1 := hx' 1
  have h2 : x 2 = 0 ∨ x 2 = 1 := hx' 2
  have h3 : x 3 = 0 ∨ x 3 = 1 := hx' 3
  have h4 : x 4 = 0 ∨ x 4 = 1 := hx' 4
  have h5 : x 5 = 0 ∨ x 5 = 1 := hx' 5
  rw [pointEnergy_apply]
  simp only [sum_Ioi_eq_sum_ite, Fin.sum_univ_six, Fin.lt_def]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
  all_goals
    rw [h0, h1, h2, h3, h4, h5]
    simp only [expKernel_apply]
    norm_num
    unfold EvenBranchCertificate.endpointEnergy
    norm_num
    linarith [hexp]
/-- The exponent `29/25` is not endpoint-optimal for six points. -/
theorem twentyNine_div_twentyFive_not_mem_endpointOptimalExponents_six :
    (29 / 25 : ℝ) ∉ endpointOptimalExponents 6 := by
  intro hmem
  have hopt :
      1 < (29 / 25 : ℝ) ∧
        ∀ x ∈ orderedUnitConfigs 6,
          IsMinOn (pointEnergy 6 (29 / 25)) (orderedUnitConfigs 6) x →
            IsEndpointSupported x := by
    rw [endpointOptimalExponents_def] at hmem
    exact hmem
  obtain ⟨x, hx, hmin⟩ :=
    exists_isMinOn_pointEnergy 6 (q := (29 / 25 : ℝ)) (by norm_num)
  have hsupported : IsEndpointSupported x := hopt.2 x hx hmin
  have hlower :
      EvenBranchCertificate.endpointEnergy 3 ≤ pointEnergy 6 (29 / 25) x :=
    endpointEnergy_le_pointEnergy_of_isEndpointSupported hsupported
  have hupper :
      pointEnergy 6 (29 / 25) x ≤
        pointEnergy 6 (29 / 25) EvenBranchCertificate.witnessConfig :=
    hmin certificate_witnessConfig_mem_orderedUnitConfigs
  exact not_lt_of_ge (hlower.trans hupper) pointEnergy_certificate_witness_lt_endpointEnergy
/-- The endpoint-optimal exponent set for six points is nonempty. -/
theorem endpointOptimalExponents_six_nonempty :
    (endpointOptimalExponents 6).Nonempty := by
  refine ⟨Real.exp 1, ?_⟩
  rw [mem_endpointOptimalExponents_iff]
  refine ⟨?_, fun x hx hmin ↦
    isEndpointSupported_of_isMinOn_of_exp_one_sub_one_le (by decide) (by linarith) hx hmin⟩
  linarith [Real.add_one_le_exp (1 : ℝ)]
/-- The exponent `29/25` lies below the six-point global critical exponent. -/
theorem twentyNine_div_twentyFive_le_globalCriticalExponent_six :
    (29 / 25 : ℝ) ≤ globalCriticalExponent 6 := by
  rw [globalCriticalExponent_def]
  refine le_csInf endpointOptimalExponents_six_nonempty ?_
  intro r hr
  by_contra hnot
  have hrq : r < 29 / 25 := lt_of_not_ge hnot
  exact twentyNine_div_twentyFive_not_mem_endpointOptimalExponents_six
    (endpointOptimalExponents_mem_of_lt hr hrq)

/-- There is an exponent above one at which the six-point symmetric branch difference vanishes
but the exponent is not endpoint-optimal. -/
theorem exists_q_evenBranchDiff_eq_zero_and_not_mem_endpointOptimalExponents_six :
    ∃ q : ℝ, 1 < q ∧ evenBranchDiff 3 q = 0 ∧ q ∉ endpointOptimalExponents 6 := by
  refine ⟨29 / 25, by norm_num, evenBranchDiff_three_twentyNine_div_twentyFive_eq_zero,
    twentyNine_div_twentyFive_not_mem_endpointOptimalExponents_six⟩

end Papers.arxiv_2603_28179

end
