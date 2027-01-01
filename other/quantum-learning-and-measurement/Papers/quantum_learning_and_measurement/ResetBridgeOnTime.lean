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

public import Papers.quantum_learning_and_measurement.ResetBridgeAttempts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite contrast on the good event for the original duration law
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


variable {l : List ℕ} {n : ℕ}


/-- `scale` is given by `2 * rate s γ * (1 - 1/Real.log n) * attempts n * (γ.θ*s.H)^2`. -/
def scale (n : ℕ) (s : Schedule) (γ : Angle) :=
  2 * rate s γ * (1 - 1/Real.log n) * attempts n * (γ.θ*s.H)^2

/-- `lower` is given by `(1-2*tailBound n) * Real.sqrt (1-Real.exp (-(scale n s γ)))`. -/
def lower (n : ℕ) (s : Schedule) (γ : Angle) :=
  (1-2*tailBound n) * Real.sqrt (1-Real.exp (-(scale n s γ)))

lemma power_bound {ω : Word (attempts n) s.R} (h : Weak s γ) (hw : ResetInventory.Good n s ω) :
    (traceFactor s γ ω)^2 ≤ Real.exp (-(scale n s γ)) := by
  let k := ResetInventory.count ω s.terminal
  have hh : (1-1/Real.log n) * attempts n * s.pLast < (k:ℝ) :=
    lt_of_not_ge fun he => hw.2 ⟨s.terminal,he⟩
  have hp := mul_nonneg h.rate_range.1 h.burst_nonneg
  have he : (traceFactor s γ ω)^2 ≤
      Real.exp (-(rate s γ * burst s γ)) ^ (k*2) := by
    rw [traceFactor,← pow_mul]
    exact pow_le_pow_left₀ h.ending_range.1 Weak.ending_exp _
  refine he.trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right hh.le hp
  have h₂ : s.pLast * burst s γ = (γ.θ*s.H)^2 := mul_div_cancel₀ _ h.pos.ne'
  unfold scale
  linarith only [h₁,congrArg (fun x => (1-1/Real.log n)*(attempts n:ℝ)*rate s γ*x) h₂]

lemma successful {ω : Word (attempts n) s.R} (h : Weak s γ) (hw : ResetInventory.Good n s ω) :
    Real.sqrt (1-Real.exp (-(scale n s γ))) ≤ Tree.prior.score (traceFactor s γ ω) := by
  refine (Real.sqrt_le_sqrt (sub_le_sub_left (power_bound h hw) 1)).trans_eq ?_
  let k := traceFactor s γ ω
  change Real.sqrt (1-k^2) = Real.sqrt (((1/2)*1+(1/2)*1)^2-(2*k*((1/2)*1))^2)
  ring_nf

theorem finite_lower {t : Tree} (hs : Tree.Stack γ t (inventory n s)) (h : Weak s γ)
    (hb : chance (fun j => s.q j) (fun ω => ¬ ResetInventory.Good n s ω) ≤ 2 * tailBound n)
    (a : Bool) : lower n s γ ≤ t.value a false Tree.prior := by
  classical
  have hh : 1-2*tailBound n ≤ chance (fun j => s.q j) (ResetInventory.Good n s) := by
    linarith only [s.mass.complement (ResetInventory.Good n s),hb]
  refine le_trans ?_ ((attempts_bound hs h (attempts n) Tree.prior).trans (t.storage a _ _))
  refine le_trans (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) ?_
  rw [chance,sum_mul]
  apply sum_le_sum
  intro ω _
  by_cases hw : ResetInventory.Good n s ω
  · rw [ite_eq_left hw,payoffMass,ite_eq_left (enough hw.1)]
    exact mul_le_mul_of_nonneg_left (successful h hw) (s.mass.weight_nonnegative ω)
  · rw [ite_eq_right hw,zero_mul]
    exact mul_nonneg (payoff_nonneg _ _ _) (Gram.score_nonneg _ _)

end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
