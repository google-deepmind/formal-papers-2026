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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructFlag

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

omit [Nonempty n] in
theorem Flag.gap (h : Flag V A B) (hl : l ∈ L) (hm : 0 < l.sum)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    u/2 ≤ Reuse.distance V L (blend A B (rate l.sum 0)) (blend A B (rate l.sum u)) := by
  have hm' : (1:ℝ) ≤ l.sum := by exact_mod_cast hm
  have hp := rate_zero hm'
  have hq := rate_mem hm' hu
  exact (rate_gap hm hu).trans (h.distance hl ⟨hp.1.le,hp.2.le⟩ ⟨hq.1.le,hq.2.le⟩)

omit [Nonempty n] in
theorem Strategy.first_cost {P : Eval n (Model V)} (hp : Strategy V R (Model V) N P)
    (hs : Success V L ε ξ P) (h : Flag V A B) (hl : l ∈ L)
    (he : 0 < ε) (he' : ε ≤ 1 / 32) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * l.sum ≤ 2048 * N * ε^2 := by
  by_cases hm : 0 < l.sum
  · have hu : 8*ε ∈ Set.Icc (0:ℝ) (1/4) := ⟨by linarith,by linarith⟩
    have hg := lt_of_lt_of_le (by linarith : 2*ε < 8*ε/2) (h.gap hl hm hu)
    exact (hp.rate_obstruction hs h.low h.high (by exact_mod_cast hm) hu hg hξ).trans_eq (by ring)
  rw [Nat.eq_zero_of_not_pos hm,Nat.cast_zero,mul_zero]
  positivity

omit [Nonempty n] in
theorem Strategy.phase_cost {P : Eval n (Model V)} (hp : Strategy V R (Model V) N P)
    (hs : Success V L ε ξ P) (h : Harmonic V F)
    (hg : 2 * ε < distance V L (F 0) (F θ)) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 ≤ N * R * θ^2 := by
  obtain ⟨d,hd,ha,hb⟩ := test_of_fit hp hs (h.physical 0) (h.physical θ) hg
  have ht := hp.phase_advantage h 0 θ hd
  rw [sub_zero,sub_sq_comm (P _ _)] at ht
  exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) _) ht

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
