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

public import Papers.quantum_learning_and_measurement.StopBridgeRadius

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Filter Asymptotics Topology

variable {α : Type} {l : Filter α} {δ r t : α → ℝ}

theorem precise_rate (ht : ∀ᶠ x in l, 0 < t x)
    (h : ∀ᶠ x in l, min 1 ((δ x / t x) ^ 2) / 38880 ≤ r x ∧
      r x ≤ 3 / 2 * min 1 ((δ x / t x) ^ 2)) :
    Tendsto r l (𝓝 0) ↔ δ =o[l] t := by
  rw [isLittleO_iff_tendsto' (ht.mono (fun _ hx he => (hx.ne' he).elim))]
  constructor
  · intro hr
    have hh : Tendsto (fun x => 38880 * r x) l (𝓝 0) := by
      simpa using hr.const_mul 38880
    have hp : Tendsto (fun x => (δ x / t x)^2) l (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) _ hh
      filter_upwards [h,hh.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with x hx he
      have hb : min 1 ((δ x / t x)^2) ≤ 38880 * r x := by linarith only [hx.1]
      exact (min_le_iff.mp hb).resolve_left (not_le.mpr he)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hp.sqrt
  · intro hd
    have hp : Tendsto (fun x => 3/2 * (δ x / t x)^2) l (𝓝 0) := by
      simpa using (hd.pow 2).const_mul (3/2)
    refine squeeze_zero' ?_ ?_ hp
    · filter_upwards [h] with x hx
      exact le_trans (by positivity) hx.1
    · filter_upwards [h] with x hx
      exact hx.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

lemma square_ratio (m n : ℕ) (δ c : ℝ) :
    (δ / ((n:ℝ)^(-c) / m))^2 = (n:ℝ)^(c * (2 : ℝ)) * (m * δ)^2 := by
  rw [Real.rpow_neg (Nat.cast_nonneg _),div_div_eq_mul_div,div_inv_eq_mul,mul_pow,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  push_cast
  ring

variable {M N : α → ℕ}

theorem state_vanishes (h : ∀ᶠ x in l, 2 ≤ M x ∧ 0 < N x ∧ 0 ≤ δ x) :
    Tendsto (fun x => stateRisk (M x) (N x) (δ x)) l (𝓝 0) ↔
      δ =o[l] (fun x => (N x : ℝ) ^ (-(1/4 : ℝ)) / M x) := by
  apply precise_rate
  · filter_upwards [h] with x hx
    have hm : 0 < M x := Nat.lt_of_succ_lt hx.1
    have hn := hx.2.1
    positivity
  · filter_upwards [h] with x hx
    rw [square_ratio, show (1/4:ℝ)*2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    exact state_radius hx.1 hx.2.1 hx.2.2

theorem channel_vanishes (h : ∀ᶠ x in l, 2 ≤ M x ∧ 0 < N x ∧ 0 ≤ δ x) :
    Tendsto (fun x => channelRisk (M x) (N x) (δ x)) l (𝓝 0) ↔
      δ =o[l] (fun x => (N x : ℝ) ^ (-(1/2 : ℝ)) / M x) := by
  apply precise_rate
  · filter_upwards [h] with x hx
    have hm : 0 < M x := Nat.lt_of_succ_lt hx.1
    have hn := hx.2.1
    positivity
  · filter_upwards [h] with x hx
    rw [square_ratio, show (1/2:ℝ)*2 = 1 by norm_num,Real.rpow_one]
    exact channel_radius hx.1 hx.2.1 hx.2.2

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
