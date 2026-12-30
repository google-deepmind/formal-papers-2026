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

public import Papers.quantum_learning_and_measurement.ResetBridgeTariff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Limiting profile, including sequences without convergent declared contrast
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


open Filter Topology ResetInventory.Geometric

namespace Tree

variable {n z : ℝ} {t : Tree} {a b d : Bool}


lemma allocation_limit (z : ℝ) :
    Tendsto (fun m : ℕ => allocation m z) atTop (𝓝 (z^2)) := by
  have h := (tariff_limit.mul (tendsto_const_nhds (x := 4*z^2))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub (log_reciprocal (4*z^2))) (by norm_num)
  rw [show (1:ℝ)/4*(4*z^2)/(1-0) = z^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [log_unbounded.eventually_gt_atTop 0,
    log_unbounded.eventually_gt_atTop (4*z^2)] with m hm he
  have h₁ := sub_pos.mpr he
  have h₂ := sub_pos.mpr ((div_lt_one hm).mpr he)
  rw [Pi.div_apply,allocation,level]
  field_simp

lemma cap_limit (z : ℝ) : Tendsto (fun m : ℕ => cap m z) atTop (𝓝 0) := by
  simpa only [cap,zero_add,mul_zero] using
    ((allocation_limit z).div_const 2).mul ((log_reciprocal 1).add (root_reciprocal 2))

theorem envelope_limit (z : ℝ) :
    Tendsto (fun m : ℕ => envelope m z) atTop (𝓝 (curve z)) := by
  have h := ((allocation_limit z).mul ((tendsto_const_nhds (x := (1:ℝ))).add
    (log_reciprocal 1))).neg.div ((tendsto_const_nhds (x := (1:ℝ))).sub (cap_limit z))
      (by norm_num)
  simpa only [envelope,curve,Pi.div_apply,sub_zero,add_zero,mul_one,div_one] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub h.rexp).sqrt

theorem uniform_profile (hz : 0 < z) {v : ℝ} (hv : curve z < v) :
    ∀ᶠ m : ℕ in atTop, ∀ t : Tree, t.budget ≤ m → ∀ a b d,
      Real.sqrt (Real.log m)*t.value b true prior ≤ 2*z → t.value a d prior < v := by
  filter_upwards [eventually_ge_atTop 2,log_unbounded.eventually_ge_atTop 1,
    log_unbounded.eventually_gt_atTop (4*z^2),
    (cap_limit z).eventually (gt_mem_nhds zero_lt_one),
    (envelope_limit z).eventually (gt_mem_nhds hv)] with m hm h h' hc he t hb a b d ht
  exact (profile_estimate (Nat.ofNat_le_cast.mpr hm) h hz h' hc hb ht a d).trans_lt he

lemma curve_continuous : Continuous curve := by
  unfold curve
  fun_prop

theorem profile {T : ℕ → Tree} (a b d : Bool) (hz : 0 ≤ z)
    (hb : ∀ᶠ m : ℕ in atTop, (T m).budget ≤ m)
    (hle : ∀ y : ℝ, 2*z < y → ∀ᶠ m : ℕ in atTop,
      Real.sqrt (Real.log m)*(T m).value b true prior < y) :
    ∀ v, curve z < v → ∀ᶠ m : ℕ in atTop, (T m).value a d prior < v := by
  intro v hv
  have h : Tendsto curve (𝓝[>] z) (𝓝 (curve z)) :=
    curve_continuous.continuousWithinAt
  have hy : ∀ᶠ y in 𝓝[>] z, z < y := self_mem_nhdsWithin
  obtain ⟨y,hy,hy'⟩ := (hy.and (h.eventually (gt_mem_nhds hv))).exists
  filter_upwards [hb,uniform_profile (hz.trans_lt hy) hy',
    hle (2*y) (mul_lt_mul_of_pos_left hy (by norm_num : (0:ℝ) < 2))] with m hm hu he
  exact hu (T m) hm a b d he.le

theorem profile_limsup {T : ℕ → Tree} (a b d : Bool) (hz : 0 ≤ z)
    (hb : ∀ᶠ m : ℕ in atTop, (T m).budget ≤ m)
    (hbd : IsBoundedUnder (· ≤ ·) atTop
      (fun m : ℕ => Real.sqrt (Real.log m)*(T m).value b true prior))
    (hle : limsup (fun m : ℕ => Real.sqrt (Real.log m)*(T m).value b true prior) atTop ≤ 2*z) :
    limsup (fun m : ℕ => (T m).value a d prior) atTop ≤ curve z := by
  have hu := profile a b d hz hb fun _ hy => eventually_lt_of_limsup_lt
    (hle.trans_lt hy) hbd
  have h₁ := isCoboundedUnder_le_of_le atTop (fun m : ℕ => (T m).nonnegative a d prior)
  have h₂ : IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ => (T m).value a d prior) :=
    ⟨1,eventually_map.mpr (Eventually.of_forall fun m : ℕ => ((T m).sine_upper a d).trans
        (Real.sin_le_one _))⟩
  exact (limsup_le_iff h₁ h₂).mpr hu

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
