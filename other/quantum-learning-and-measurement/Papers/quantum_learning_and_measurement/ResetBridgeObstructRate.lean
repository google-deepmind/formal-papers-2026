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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructRare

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


lemma rate_separation (ht : 1 ≤ t) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4)) (hm : (M : ℝ) ≤ t) :
    M / t * (u/2) ≤ (1-rate t 0)^M - (1-rate t u)^M := by
  have ht' : 0 < t := by linarith
  have hp := rate_zero ht
  have hq := rate_mem ht hu
  have he : (1-rate t 0) - (1-rate t u) = u/t := by unfold rate; ring
  have hf := sub_nonneg.mp (he.symm ▸ div_nonneg hu.1 ht'.le :
    0 ≤ (1-rate t 0) - (1-rate t u))
  refine le_trans ?_ (power_difference (sub_nonneg.mpr hq.2.le) hf (by linarith [hq.1]) M)
  have hpow := one_minus_pow (sub_nonneg.mpr hq.2.le) M
  rw [sub_sub_cancel] at hpow
  have hb : 1/2 ≤ (1-rate t u)^M := by
    have ha := mul_le_mul_of_nonneg_right hm hq.1.le
    have heq : t * rate t u = 1/4+u := mul_div_cancel₀ _ ht'.ne'
    linarith only [ha,hpow,heq,hu.2]
  rw [he]
  have := hu.1
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (M:ℝ) * (u/t)))

lemma rate_gap (hm : 0 < M) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    u/2 ≤ (1-rate M 0)^M - (1-rate M u)^M := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  simpa only [div_self (by positivity : (M:ℝ) ≠ 0),one_mul]
    using rate_separation hm' hu (le_refl (M:ℝ))

omit [Nonempty n] in
theorem Strategy.rate_obstruction {P : Eval n (Model V)} {L : Set (List ℕ)}
    (h : Strategy V R (Model V) N P) (hs : Success V L ε ξ P)
    (ha : proc V A) (hb : proc V B) (ht : 1 ≤ t) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hg : 2 * ε < distance V L (blend A B (rate t 0)) (blend A B (rate t u))) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * t ≤ 32 * N * u^2 := by
  have hp := rate_zero ht
  have hq := rate_mem ht hu
  obtain ⟨d,hd,h1,h2⟩ := test_of_fit h hs (ha.blend hb hp.1.le hp.2.le)
    (ha.blend hb hq.1.le hq.2.le) hg
  refine (mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ t)).trans
    (h.rate_advantage ha hb ht hu hd)
  rw [sub_sq_comm (P _ _)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
