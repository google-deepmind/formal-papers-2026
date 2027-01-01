module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SoftFieldDrift
import Mathlib.Tactic.Linarith

/-!
# Bounded iterates and the critical limits of Theorem 4.4
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter Topology

variable {γ u : ℝ} {r : ℕ}

/-- A positive log mass forces a linear increase in all later potentials. -/
theorem linear_rise (hγ : γ ≤ 1) (hu : 0 ≤ u) (hc : u ≤ driftCap)
    (hm : u ≤ H γ r - γ) (n : ℕ) :
    H γ r + n * (u ^ 2 / 9) ≤ H γ (r + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := log_mass_drift hγ (r + n) hu hc
      (hm.trans (sub_le_sub (H_mono γ (by omega)) le_rfl))
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, h]

theorem H_le_of_bounded (h : γ ∈ bounded M) (r : ℕ) : H γ r ≤ γ := by
  by_contra! hm
  have hγ : γ ≤ 1 := by
    by_contra! hn
    have hu : H γ r ≤ H upper r := H_antitone r (upper_lt_one.trans hn).le
    exact hm.not_ge (hu.trans ((bounded_at_upper r).2.trans (upper_lt_one.trans hn).le))
  let u := min (H γ r - γ) driftCap
  have hu : 0 < u := lt_min (sub_pos.mpr hm) driftCap_pos
  obtain ⟨C, hC⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (u ^ 2 / 9))
  have hh := linear_rise hγ hu.le (min_le_right _ _) (min_le_left _ _) n
  have he := (H_bounds γ (r + n)).2.trans (hC (Set.mem_range_self _))
  have hc := (div_lt_iff₀ (by positivity : 0 < u ^ 2 / 9)).mp hn
  linarith only [hh, he, hc, H_nonneg γ r]

theorem H_le_parameter (hγ : gammaStar ≤ γ) (r : ℕ) : H γ r ≤ γ := by
  have h : (bounded M).Nonempty := ⟨1, bounded_of_one_le M H M_zero M_step H_bounds le_rfl⟩
  have ht : ∀ᶠ c in 𝓝[>] γ, H c r ≤ c := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨d, hd, hdc⟩ := exists_lt_of_csInf_lt h (hγ.trans_lt (show γ < c from hc))
    have hh : H c r ≤ H d r := H_antitone r hdc.le
    exact hh.trans ((H_le_of_bounded hd r).trans hdc.le)
  exact le_of_tendsto_of_tendsto
    ((continuous_fields r).2.continuousWithinAt (x := γ) (s := Set.Ioi γ))
    (continuous_id.continuousWithinAt (x := γ) (s := Set.Ioi γ)) ht

theorem M_le_one (hγ : gammaStar ≤ γ) (r : ℕ) : M γ r ≤ 1 := by
  cases r with
  | zero => rw [M_zero]; exact zero_le_one
  | succ r =>
    rw [M_step, exp_le_one_iff]
    exact sub_nonpos.mpr (H_le_parameter hγ r)

theorem bounded_iff : γ ∈ bounded M ↔ gammaStar ≤ γ := by
  refine ⟨fun h ↦ csInf_le ⟨_, lower_bound M H M_zero M_step H_bounds⟩ h,
    fun h ↦ ⟨1, ?_⟩⟩
  rintro _ ⟨r, rfl⟩
  exact M_le_one h r

theorem critical_rate (r : ℕ) :
    gammaStar - 4 / ((r : ℝ) + 4) ≤ H gammaStar r := by
  have ht : ∀ᶠ c in 𝓝[<] gammaStar, gammaStar - 4 / ((r : ℝ) + 4) ≤ H c r := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact sub_le_comm.mp (approach_star hc r)
  exact ge_of_tendsto ((continuous_fields r).2.continuousWithinAt
    (x := gammaStar) (s := Set.Iio gammaStar)) ht

theorem critical_potential : Tendsto (H gammaStar) atTop (𝓝 gammaStar) := by
  have ht : Tendsto (fun r : ℕ ↦ (r : ℝ) + 4) atTop atTop :=
    tendsto_atTop_mono (fun r ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun r : ℕ ↦ gammaStar - 4 / ((r : ℝ) + 4)) atTop (𝓝 gammaStar) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := gammaStar)).sub ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    critical_rate (H_le_parameter le_rfl)

theorem critical_mass : Tendsto (M gammaStar) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [M_step, sub_self, exp_zero] using
    (critical_potential.sub (tendsto_const_nhds (x := gammaStar))).rexp

/-- The lower bound on the critical parameter in Theorem 4.4. -/
theorem c₀_le_gammaStar : c₀ ≤ gammaStar := by
  have h := le_of_tendsto_of_tendsto (critical_mass.const_mul c₀) critical_potential
    (Eventually.of_forall fun r ↦ (fields_regular gammaStar r).h_bounds.1)
  simpa only [mul_one] using h

/-- Theorem 4.4 for the countable iterates from the frozen boundary. -/
theorem critical_threshold :
    c₀ ≤ gammaStar ∧ gammaStar < 1 ∧
    (∀ γ, Monotone (M γ) ∧ Monotone (H γ)) ∧
    (∀ γ ≥ gammaStar, ∀ r, M γ r ≤ 1) ∧
    Tendsto (M gammaStar) atTop (𝓝 1) ∧
    Tendsto (H gammaStar) atTop (𝓝 gammaStar) ∧
    ∀ γ < gammaStar, Tendsto (M γ) atTop atTop ∧ Tendsto (H γ) atTop atTop :=
  ⟨c₀_le_gammaStar, gammaStar_lt_one, fun γ ↦ ⟨M_mono γ, H_mono γ⟩,
    fun _ hγ ↦ M_le_one hγ, critical_mass, critical_potential, fun _ hγ ↦ supercritical hγ⟩

end

end

end Papers.arxiv_2611_05981.SoftField
