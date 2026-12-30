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

public import Papers.quantum_learning_and_measurement.StopBridgeBitRound

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
variable {A' : Mat (D × D) → Prop} {p : ℝ}
namespace Bits
variable {b d L j : ℕ} {Q : ℝ}

theorem relative {d S T : ℝ} (hd : 0 < d) (ht : 0 ≤ T) (hs : S ≤ T + d) :
    1 + S/d ≤ 2 * (1+T/d) := by
  have hh := div_le_div_of_nonneg_right hs hd.le
  rw [add_div,div_self hd.ne'] at hh
  linarith [div_nonneg ht hd.le]

theorem factor {d S T : ℝ} (hd : 0 < d) (he : 0 < ε) (ht : 0 ≤ T)
    (hs : T ≤ S) (hs' : S ≤ T + d) :
    Resources.cost d T ε ≤ 2 * Resources.cost d S ε := by
  rw [Resources.cost,Resources.cost,mul_max_of_nonneg _ _ (by norm_num)]
  refine max_le_max (le_mul_of_one_le_left (Resources.linear_pos hd he).le (by norm_num)) ?_
  have hS := ht.trans hs
  have hu := relative hd ht hs'
  rw [Resources.quadratic,Resources.quadratic,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ d * ε^2 by positivity)
  linarith only [hh]

theorem within_two (hd : 0 < d) (he : 0 < ε) (hk : cap ≤ d) (L : ℕ) (hQ : 0 ≤ Q) :
    Resources.cost d (spent cap L Q) ε ≤ 2 * Resources.cost d (total cap L Q) ε := by
  have hr := rounded cap L hQ
  exact factor (Nat.cast_pos.mpr hd) he (by unfold spent;positivity) hr.1
    (hr.2.trans (add_le_add le_rfl (Nat.cast_le.mpr hk)))

theorem usable (hd : 0 < d) (hb : 1 < b) (he : 0 < ε) (L : ℕ) (hQ : 0 ≤ Q) :
    let k := levels d b
    k+1 ≤ b ∧ (cuts k L Q : ℝ)*bits (k+1) ≤ Q ∧ cuts k L Q ≤ L-1 ∧
      Resources.cost d (spent k L Q) ε ≤ 2 * Resources.cost d (total k L Q) ε := by
  have hk : 0 < levels d b := by unfold levels;omega
  exact ⟨by unfold levels;omega,affordable hk L hQ,count _ _ hQ,
    within_two hd he (min_le_right _ _) L hQ⟩

end Bits
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
