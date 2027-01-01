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

public import Papers.quantum_learning_and_measurement.PaperAuditQSpinEstimate
public import Papers.quantum_learning_and_measurement.PaperAuditQLimits

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Sharp information per call at fixed visibility

The balancing width can grow arbitrarily slowly. It only needs to diverge
and have square negligible compared with the number of calls.
-/

open Filter Topology QuantumLearning.GuardedPhase
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

theorem upper_rate {v : ℝ} (hv : Valid v) :
    ∀ᶠ m : ℕ in atTop, uniformJ m v / m ≤ v^2 / (1-v^2) := by
  have hl : Tendsto (fun m : ℕ => ((m-1:ℕ):ℝ) * noise v) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)).atTop_mul_const (noise_pos hv)
  filter_upwards [eventually_ge_atTop 2,hl.eventually_ge_atTop 1] with m hm hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hc := finite_joint (α := Fin (k+1)) (v := fun _ => v) (d := fun _ => 1)
    (fun _ => hv) (fun _ => zero_le_one)
  have h := hc.2.1.trans hc.2.2
  rw [Fintype.card_fin] at h
  change uniformJ (k+1) v ≤ finiteFactor (k+1) * uniformH (k+1) (noise v)^2 at h
  have he := uniform_identity (by omega : 0 < k) (noise_pos hv) hn
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  have hv' := hv.1
  rw [div_le_iff₀ (by positivity : 0 < (k.succ:ℝ))]
  refine h.trans_eq ?_
  rw [Nat.cast_succ,← he,noise]
  field_simp

theorem width_limits {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hs : Tendsto (fun m => (l m : ℝ) ^ 2 / m) atTop (𝓝 0)) :
    Tendsto (fun m => 1 / width (l m)) atTop (𝓝 0) ∧
    Tendsto (fun m => (width (l m))^2 / m) atTop (𝓝 0) ∧
    Tendsto (fun m => width (l m) / m) atTop (𝓝 0) := by
  have hW : Tendsto (fun m => width (l m)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.comp hl)
    filter_upwards with m
    change (l m : ℝ) ≤ 2*l m + 1
    linarith only [Nat.cast_nonneg (α := ℝ) (l m)]
  have h₂ : Tendsto (fun m => (width (l m))^2 / m) atTop (𝓝 0) := by
    have hh := hs.const_mul 9
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards with m using div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [hl.eventually_ge_atTop 1] with m hm
      have hm' : (1:ℝ) ≤ l m := by exact_mod_cast hm
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by unfold width; nlinarith) (Nat.cast_nonneg _)
  refine ⟨hW.const_div_atTop 1,h₂,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
  · filter_upwards with m
    unfold width
    positivity
  · filter_upwards with m
    have h : 1 ≤ width (l m) := by simp [width]
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

/-- Both the attained slope-to-second-moment ratio and the joint optimum
have the stated per-call limit. -/
theorem spin_rate {v : ℝ} (hv : Valid v) {l : ℕ → ℕ}
    (hl : Tendsto l atTop atTop)
    (hs : Tendsto (fun m => (l m : ℝ) ^ 2 / m) atTop (𝓝 0)) :
    Tendsto (fun m => signalRate v m (l m)) atTop (𝓝 (v^2 / (1-v^2))) ∧
      Tendsto (fun m : ℕ => uniformJ m v / m) atTop (𝓝 (v^2 / (1-v^2))) := by
  obtain ⟨h₀,h₁,h₂⟩ := width_limits hl hs
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  have hlow : Tendsto (fun m => rawBound v m (l m)) atTop (𝓝 (v^2 / (1-v^2))) := by
    have hr := (((h₂.const_sub 1).mul (h₀.const_sub 1)).const_mul v).pow 2
    have hd := (h₁.const_mul (v^2)).add_const (1-v^2)
    rw [sub_zero,one_mul,mul_one] at hr
    rw [mul_zero,zero_add] at hd
    exact hr.div hd hq.ne'
  have hfit : ∀ᶠ m : ℕ in atTop, 2*l m+1 ≤ m := by
    filter_upwards [h₂.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with m h hm
    have e := (div_lt_one (by positivity : 0 < (m:ℝ))).mp h
    unfold width at e
    exact_mod_cast e.le
  have hbot := hfit.mono fun m hm => (finite_bound hv hm).1
  have hmid := hfit.mono fun m hm => (finite_bound hv hm).2
  have hh := upper_rate hv
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hbot
      (hmid.and hh |>.mono fun _ h => h.1.trans h.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hbot.and hmid |>.mono fun _ h => h.1.trans h.2) hh⟩

/-- One explicit choice, the nested integer square root. -/
def halfWidth (m : ℕ) := m.sqrt.sqrt

theorem halfWidth_limits :
    Tendsto halfWidth atTop atTop ∧
      Tendsto (fun m => (halfWidth m : ℝ)^2 / m) atTop (𝓝 0) := by
  have ht : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k*k)] with n hn
    exact Nat.le_sqrt.mpr hn
  refine ⟨ht.comp ht,?_⟩
  have hh : Tendsto (fun m : ℕ => 1 / (m.sqrt:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ht).const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards with m using div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 0] with m hm hs
    rw [div_le_div_iff₀ (by positivity : 0 < (m:ℝ)) (by positivity : 0 < (m.sqrt:ℝ)),
      one_mul,sq]
    exact_mod_cast (Nat.mul_le_mul_right m.sqrt (Nat.sqrt_le m.sqrt)).trans (Nat.sqrt_le m)

theorem fixed_visibility_joint {v : ℝ} (hv : Valid v) :
    Tendsto (fun m : ℕ => uniformJ m v / m) atTop (𝓝 (v^2 / (1-v^2))) :=
  (spin_rate hv halfWidth_limits.1 halfWidth_limits.2).2


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
