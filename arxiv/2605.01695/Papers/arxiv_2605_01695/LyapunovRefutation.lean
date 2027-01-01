/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Authors: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
   Title: Relaxation dynamics of the Inertial Winfree model
   Source: arXiv:2605.01695 (v1), https://arxiv.org/abs/2605.01695
   Copyright: Copyright © 2026 Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
   License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Modification notice: AI-generated Lean 4 formalization adapted from the preprint.
   Non-endorsement: Neither the authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2605_01695.Defs
public import Papers.arxiv_2605_01695.VolumeAndConjectures
public import Papers.arxiv_2605_01695.ConjecturesRefutation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of the refined Lyapunov conjecture

This module completes the compactness and mean-value argument for the dilution
counterexample constructed in `ConjecturesRefutation`.

The main results are:

* `periodic_lyapunov_int`: integral periodicity of a phase-periodic Lyapunov functional;
* `exists_lyapunov_lower_bound`: compactness gives a lower bound along the dilution orbit;
* `not_refinedLyapunovConjecture`: the refined Lyapunov conjecture is false;
* `not_open_conjectures`: all three open conjectures are false.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2605_01695
private theorem periodic_lyapunov_neg {N : ℕ} (hN : 0 < N)
    (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hper : ∀ (θ p : Fin N → ℝ) (i : Fin N),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p)
    (θ p : Fin N → ℝ) (n : ℕ) :
    L (Function.update θ ⟨0, hN⟩
        (θ ⟨0, hN⟩ + (-(n : ℝ)) * (2 * Real.pi))) p = L θ p := by
  let i : Fin N := ⟨0, hN⟩
  induction n with
  | zero =>
      simp
  | succ n ih =>
      let θn : Fin N → ℝ :=
        Function.update θ i (θ i + (-(n : ℝ)) * (2 * Real.pi))
      let θnext : Fin N → ℝ :=
        Function.update θ i (θ i + (-((n + 1 : ℕ) : ℝ)) * (2 * Real.pi))
      have hupdate :
          Function.update θnext i (θnext i + 2 * Real.pi) = θn := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [θn, θnext, Function.update_self]
          push_cast
          ring
        · simp [θn, θnext, hj]
      have hstep : L θn p = L θnext p := by
        rw [← hupdate]
        exact hper θnext p i
      exact hstep.symm.trans ih

/-- Integral phase shifts preserve a `2π`-periodic Lyapunov functional. -/
theorem periodic_lyapunov_int {N : ℕ} (hN : 0 < N)
    (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hper : ∀ (θ p : Fin N → ℝ) (i : Fin N),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p)
    (θ p : Fin N → ℝ) (k : ℤ) :
    L (Function.update θ ⟨0, hN⟩
        (θ ⟨0, hN⟩ + (k : ℝ) * (2 * Real.pi))) p = L θ p := by
  cases k with
  | ofNat n =>
      simpa using periodic_lyapunov_nat hN L hper θ p n
  | negSucc n =>
      simpa using periodic_lyapunov_neg hN L hper θ p (n + 1)
/-- Every continuous phase-periodic Lyapunov functional is bounded below along the canonical
`N = 23`, `m = 1 / 11` dilution trajectory. -/
theorem exists_lyapunov_lower_bound
    (L : (Fin 23 → ℝ) → (Fin 23 → ℝ) → ℝ)
    (hL : ContDiff ℝ 1 (Function.uncurry L))
    (hper : ∀ (θ p : Fin 23 → ℝ) (i : Fin 23),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t →
      M ≤ L (dilutionSol 23 (by norm_num : (0 : ℝ) < 1 / 11) t)
        (deriv (dilutionSol 23 (by norm_num : (0 : ℝ) < 1 / 11)) t) := by
  let hN : 0 < 23 := by norm_num
  let hδ : (0 : ℝ) < 1 / 11 := by norm_num
  let i : Fin 23 := ⟨0, hN⟩
  let θ : ℝ → Fin 23 → ℝ := dilutionSol 23 hδ
  let F : ℝ × ℝ → ℝ := fun q ↦
    L (Function.update (dilutionTheta0 23) i q.1)
      (Function.update (dilutionOmega0 23 (1 / 11)) i q.2)
  have hθcont :
      Continuous (fun q : ℝ × ℝ ↦
        Function.update (dilutionTheta0 23) i q.1) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simpa only [Function.update_self] using continuous_fst
    · simpa only [Function.update_of_ne hj] using continuous_const
  have hωcont :
      Continuous (fun q : ℝ × ℝ ↦
        Function.update (dilutionOmega0 23 (1 / 11)) i q.2) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simpa only [Function.update_self] using continuous_snd
    · simpa only [Function.update_of_ne hj] using continuous_const
  have hmap : Continuous (fun q : ℝ × ℝ ↦
      (Function.update (dilutionTheta0 23) i q.1,
        Function.update (dilutionOmega0 23 (1 / 11)) i q.2)) :=
    hθcont.prodMk hωcont
  have hF : Continuous F := hL.continuous.comp hmap
  let box : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc 0 1
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hne : box.Nonempty := ⟨(0, 0), by simp [box, Real.pi_pos.le]⟩
  obtain ⟨q, hq, hmin⟩ := hbox.exists_isMinOn hne hF.continuousOn
  refine ⟨F q, fun t ht ↦ ?_⟩
  let x : ℝ := θ t i
  let v : ℝ := activeVelocity hN hδ t
  let k : ℤ := -⌊x / (2 * Real.pi)⌋
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfloor : ⌊x / (2 * Real.pi)⌋ ≤ x / (2 * Real.pi) := Int.floor_le _
  have hnext : x / (2 * Real.pi) < ⌊x / (2 * Real.pi)⌋ + 1 :=
    Int.lt_floor_add_one _
  have hmulLower : ⌊x / (2 * Real.pi)⌋ * (2 * Real.pi) ≤ x :=
    (le_div_iff₀ hpi).mp hfloor
  have hmulUpper : x < (⌊x / (2 * Real.pi)⌋ + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hpi).mp hnext
  have hx : x + (k : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
    dsimp only [k]
    rw [Int.cast_neg]
    constructor <;> linarith
  have hv : v ∈ Icc 0 1 := by
    refine ⟨?_, active_velocity_upper_bound_23 ht⟩
    exact (by norm_num : (0 : ℝ) ≤ 1 / 253).trans
      (active_velocity_lower_bound_23 ht)
  have hθstate :
      θ t = Function.update (dilutionTheta0 23) i x := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [x]
    · change dilutionSol 23 hδ t j =
        Function.update (dilutionTheta0 23) i x j
      rw [dilutionSol_passive_eq_pi hN hδ j hj]
      rw [Function.update_of_ne hj]
      rfl
  have hωstate :
      deriv θ t = Function.update (dilutionOmega0 23 (1 / 11)) i v := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, θ, v, activeVelocity, i]
    · have hjval : j.val ≠ 0 := by
        intro h
        apply hj
        ext
        exact h
      have hωj : dilutionOmega0 23 (1 / 11) j = 0 := by
        simp only [dilutionOmega0, hjval, ↓reduceIte]
      change deriv (dilutionSol 23 hδ) t j =
        Function.update (dilutionOmega0 23 (1 / 11)) i v j
      rw [deriv_dilutionSol_passive_eq_zero hN hδ j hj]
      rw [Function.update_of_ne hj]
      exact hωj.symm
  have hperiodic :
      L (Function.update (dilutionTheta0 23) i
          (x + (k : ℝ) * (2 * Real.pi)))
          (Function.update (dilutionOmega0 23 (1 / 11)) i v) =
        L (Function.update (dilutionTheta0 23) i x)
          (Function.update (dilutionOmega0 23 (1 / 11)) i v) := by
    have h := periodic_lyapunov_int hN L hper
      (Function.update (dilutionTheta0 23) i x)
      (Function.update (dilutionOmega0 23 (1 / 11)) i v) k
    have hself : (Function.update (dilutionTheta0 23) i x) i = x := by
      simp
    have hupdate :
        Function.update (Function.update (dilutionTheta0 23) i x) i
            (x + (k : ℝ) * (2 * Real.pi)) =
          Function.update (dilutionTheta0 23) i
            (x + (k : ℝ) * (2 * Real.pi)) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [hself, hupdate] at h
    exact h
  have hbound : F q ≤ F (x + (k : ℝ) * (2 * Real.pi), v) :=
    hmin ⟨hx, hv⟩
  dsimp only [F] at hbound
  rw [hperiodic, ← hθstate, ← hωstate] at hbound
  exact hbound
/-- The refined Lyapunov conjecture is false. -/
theorem not_refinedLyapunovConjecture : ¬ RefinedLyapunovConjecture := by
  intro hconj
  let hN : 0 < 23 := by norm_num
  let hδ : (0 : ℝ) < 1 / 11 := by norm_num
  let ν : Fin 23 → ℝ := dilutionNu 23 (1 / 11)
  let θ : ℝ → Fin 23 → ℝ := dilutionSol 23 hδ
  have hcrit : criticalCouplingStrength ν < 1 := by
    have h := criticalCouplingStrength_le_norm hN ν
    have hnorm : ‖ν‖ = 1 / 11 := norm_dilutionNu hN hδ
    linarith
  have hlam :
      ‖dilutionOmega0 23 (1 / 11)‖ + ‖ν‖ + 2 * 1 ≤ 3 := by
    rw [norm_dilutionOmega0 hN hδ, norm_dilutionNu hN hδ]
    norm_num
  obtain ⟨_, C₂, L, _, hC₂, hL, hper, hbound⟩ :=
    hconj 23 hN ν 1 (1 / 11) 3 hcrit hδ (by norm_num)
  have hsol : IsInertialWinfreeSol ν 1 (1 / 11) (dilutionTheta0 23)
      (dilutionOmega0 23 (1 / 11)) θ :=
    isInertialWinfreeSol_dilutionSol 23 hδ
  have hlower := exists_lyapunov_lower_bound L hL hper
  obtain ⟨M, hM⟩ := hlower
  let f : ℝ → ℝ := fun t ↦ L (θ t) (deriv θ t)
  have hhas : ∀ t : ℝ, 0 ≤ t → ∃ dL : ℝ,
      HasDerivAt f dL t ∧
        -_ * ‖deriv θ t‖ ^ 2 ≤ dL ∧ dL ≤ -C₂ * ‖deriv θ t‖ ^ 2 :=
    hbound (dilutionTheta0 23) (dilutionOmega0 23 (1 / 11)) θ hlam hsol
  let a : ℝ := C₂ * (1 / 253 : ℝ) ^ 2
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  obtain ⟨T, hT⟩ := exists_gt (max 0 ((f 0 - M) / a))
  have hTpos : 0 < T := (le_max_left 0 ((f 0 - M) / a)).trans_lt hT
  have haT : f 0 - M < a * T := by
    have hdiv : (f 0 - M) / a < T :=
      (le_max_right 0 ((f 0 - M) / a)).trans_lt hT
    calc
      f 0 - M < T * a := (div_lt_iff₀ ha).mp hdiv
      _ = a * T := mul_comm T a
  have hcont : ContinuousOn f (Icc 0 T) := by
    intro t ht
    obtain ⟨d, hd, -, -⟩ := hhas t ht.1
    exact hd.continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (deriv f t) t := by
    intro t ht
    obtain ⟨d, hd, -, -⟩ := hhas t ht.1.le
    rw [hd.deriv]
    exact hd
  obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hTpos hcont hderiv
  obtain ⟨d, hd, -, hdUpper⟩ := hhas c hc.1.le
  have hvelocity : (1 / 253 : ℝ) ≤ ‖deriv θ c‖ := by
    have hv := active_velocity_lower_bound_23 hc.1.le
    have hnorm := norm_deriv_dilutionSol_ge hN hδ c
    exact hv.trans ((le_abs_self _).trans hnorm)
  have hsquare : (1 / 253 : ℝ) ^ 2 ≤ ‖deriv θ c‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hvelocity 2
  have haLe : a ≤ C₂ * ‖deriv θ c‖ ^ 2 := by
    dsimp only [a]
    exact mul_le_mul_of_nonneg_left hsquare hC₂.le
  have hdLe : d ≤ -a := by linarith
  have hslope : (f T - f 0) / (T - 0) ≤ -a := by
    rw [← hcEq, hd.deriv]
    exact hdLe
  have hTsub : 0 < T - 0 := sub_pos.mpr hTpos
  have hdrop : f T - f 0 ≤ -a * (T - 0) :=
    (div_le_iff₀ hTsub).mp hslope
  have hfT : f T < M := by linarith
  exact not_le_of_gt hfT (hM T hTpos.le)

/-- All three open conjectures formalized from the paper are false. -/
theorem not_open_conjectures :
    ¬ UniformPathwiseSyncConjecture ∧
      ¬ LargeInertiaGlobalSyncConjecture ∧
      ¬ RefinedLyapunovConjecture :=
  ⟨not_uniformPathwiseSyncConjecture,
    not_largeInertiaGlobalSyncConjecture,
    not_refinedLyapunovConjecture⟩

end Papers.arxiv_2605_01695
