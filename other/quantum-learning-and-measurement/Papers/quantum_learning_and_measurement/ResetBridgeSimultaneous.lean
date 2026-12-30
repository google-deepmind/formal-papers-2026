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

public import Papers.quantum_learning_and_measurement.ResetBridgeScaling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous attainment of both limits for a fixed multiset at each size
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


open Filter Topology
variable {n : ℕ} {z : ℝ} {S : ResetInventory.Sequence}


/-- `experiment` is given by `(Tree.stack_exists (angle z n (S.schedule n)) (inventory n
(S.schedule n)) (inventory_positive _ _)).choose`. -/
def experiment (S : ResetInventory.Sequence) (z : ℝ) (n : ℕ) : Tree :=
  (Tree.stack_exists (angle z n (S.schedule n)) (inventory n (S.schedule n))
    (inventory_positive _ _)).choose

theorem stack (S : ResetInventory.Sequence) (z : ℝ) (n : ℕ) :
    Tree.Stack (angle z n (S.schedule n)) (experiment S z n) (inventory n (S.schedule n)) :=
  (Tree.stack_exists _ _ (inventory_positive _ _)).choose_spec

theorem budget (S : ResetInventory.Sequence) (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, (experiment S z n).budget = n := by
  filter_upwards [S.paths] with n hp
  rw [(stack S z n).counts,(hp _ (.refl _)).1]

theorem energy (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => Real.log n * (experiment S z n).energy) atTop (𝓝 ((2*z)^2)) := by
  refine (price_limit S hz).congr' (Eventually.of_forall fun n => ?_)
  simp only [(stack S z n).energy,inventory_squares]

theorem vanishing (S : ResetInventory.Sequence) (hz : 0 ≤ z) :
    Tendsto (fun n => (experiment S z n).energy) atTop (𝓝 0) := by
  refine ((energy S hz).div_atTop log_limit).congr' ?_
  filter_upwards [log_limit.eventually_gt_atTop 0] with n h
  exact mul_div_cancel_left₀ _ h.ne'

theorem declared_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) (b : Bool) :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log n)*(experiment S z n).value b true Tree.prior)
      atTop (𝓝 (2*z)) := by
  have he := energy S hz
  have hl := he.div ((vanishing S hz).add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
  rw [zero_add,div_one] at hl
  have h : Tendsto (fun n : ℕ => Real.log n * ((experiment S z n).value b true Tree.prior)^2)
      atTop (𝓝 ((2*z)^2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl he ?_ ?_
    · filter_upwards [log_limit.eventually_gt_atTop 0] with n hp
      rw [Pi.div_apply,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((Tree.rational_energy
        (experiment S z n).energy_nonneg).trans ((experiment S z n).declared_bounds b).1) hp.le
    · filter_upwards [log_limit.eventually_gt_atTop 0] with n hp
      exact mul_le_mul_of_nonneg_left ((experiment S z n).declared_bounds b).2 hp.le
  have ht := h.sqrt
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2*z)] at ht
  refine ht.congr' ?_
  filter_upwards [log_limit.eventually_gt_atTop 0] with n hp
  rw [Real.sqrt_mul hp.le,Real.sqrt_sq ((experiment S z n).nonnegative _ _ _)]

theorem stop_limit (S : ResetInventory.Sequence) (hz : 0 ≤ z) (a : Bool) :
    Tendsto (fun n => (experiment S z n).value a false Tree.prior) atTop (𝓝 (Tree.curve z)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro v hv
    filter_upwards [(lower_limit S hz).eventually (lt_mem_nhds hv),weak S hz,S.bad]
      with n hl hw hb
    exact hl.trans_le (finite_lower (stack S z n) hw hb a)
  · exact Tree.profile a false false hz ((budget S z).mono fun _ h => h.le)
      (fun _ h => (declared_limit S hz false).eventually (gt_mem_nhds h))

theorem simultaneous (hz : 0 ≤ z) (a b : Bool) :
    ∃ T : ℕ → Tree,
      (∀ n, Tree.Stack (angle z n (canonical.schedule n)) (T n) (inventory n (canonical.schedule
          n))) ∧
      (∀ᶠ n : ℕ in atTop, (T n).budget = n) ∧
      Tendsto (fun n : ℕ => Real.sqrt (Real.log n)*(T n).value b true Tree.prior)
        atTop (𝓝 (2*z)) ∧
      Tendsto (fun n => (T n).value a false Tree.prior) atTop (𝓝 (Tree.curve z)) :=
  ⟨experiment canonical z,stack canonical z,budget canonical z,
    declared_limit canonical hz b,stop_limit canonical hz a⟩

end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
