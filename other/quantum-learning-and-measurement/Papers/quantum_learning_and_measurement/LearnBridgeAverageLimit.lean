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

public import Papers.quantum_learning_and_measurement.LearnBridgeUniformAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operational convergence uniformly over the class
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

variable {e : ℕ → X → ℝ} {m : ℕ}

/-- `DyadicSmall` is given by `UniformSmall (fun k => e (2^k))`. -/
def DyadicSmall (e : ℕ → X → ℝ) := UniformSmall (fun k => e (2^k))

/-- `UpperAverages` is given by `∀ m, 0 < m → ∀ x, Truncation T (M x).bath ((M x).bath.averaged hT
m) (e m x)`. -/
def UpperAverages (hT : 0 < T) (M : X → Device a) (e : ℕ → X → ℝ) :=
  ∀ m, 0 < m → ∀ x, Truncation T (M x).bath ((M x).bath.averaged hT m) (e m x)

/-- `LowerAverages` is given by `∀ m, 0 < m → ∀ x, oneBit T (M x).bath ((M x).bath.averaged hT m)
≤ e m x`. -/
def LowerAverages (hT : 0 < T) (M : X → Device a) (e : ℕ → X → ℝ) :=
  ∀ m, 0 < m → ∀ x, oneBit T (M x).bath ((M x).bath.averaged hT m) ≤ e m x

theorem all_averages (ha : 0 < a) (hT : 0 < T) (hc : CompactMoments ha T M)
    (hu : UpperAverages hT M e) : UniformSmall e := by
  intro ε he
  obtain ⟨n,hn⟩ := ((tailError_limit a T).eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [eventually_gt_atTop 0,uniform_partial ha hT hc n _ (half_pos he)] with m hm h
  exact fun x => (hu m hm x n).trans ((add_le_add (h x) (le_of_lt hn)).trans_eq (add_halves ε))

theorem UniformSmall.dyadic (h : UniformSmall e) : DyadicSmall e := by
  intro ε he
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2)).eventually (h ε he)

theorem dyadic_moment (ha : 0 < a) (hT : 0 < T) (hl : LowerAverages hT M e)
    (hc : DyadicSmall e) (K : Letters q) (J : Letters p) :
    DyadicSmall (fun m x => gap T (M x).bath ((M x).bath.averaged hT m) K J) := by
  intro ε he
  by_cases hn : 1 ≤ q+p
  · have hevent : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ h₁ h₂
      exact ⟨h₁,h₂⟩
    obtain ⟨δ,hg,hδ,hδ'⟩ := (((rate_limit_zero (price a T (2*a*T)) hn).eventually
      (gt_mem_nhds he)).and hevent).exists
    have hδ₀ : 0 < δ := hδ
    filter_upwards [hc δ hδ₀] with k hk
    intro x
    exact (moment_rate ha hT hn hδ₀.le (le_of_lt hδ')
      (finite_tests ha.le hT ((hl (2^k) (by positivity) x).trans (hk x)) q p hn K J)).trans
        (le_of_lt hg)
  obtain rfl : q = 0 := by omega
  obtain rfl : p = 0 := by omega
  exact Eventually.of_forall fun _ _ => by simpa [gap,moment_empty] using he.le


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
