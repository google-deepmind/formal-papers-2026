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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitRetain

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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {q q' : Report n}

/-- `halfScore` is given by `rp (H i) (Z-X) / (2 * rp (H i) (mid X Z))`. -/
def halfScore (H : Ω → Mat n) (X Z : Mat n) (i : Ω) :=
  rp (H i) (Z-X) / (2 * rp (H i) (mid X Z))

omit [Nonempty n] [Fintype Ω] in
lemma halfScore_bound (hx : proc V X) (hz : proc V Z)
    (hp : ∀ i, (H i).PosSemidef) (i : Ω) : |halfScore H X Z i| ≤ 1 := by
  have ha := rp_nonneg (hp i) hx.1
  have hb := rp_nonneg (hp i) hz.1
  rw [halfScore,mid,rp_sub,rp_smul,rp_add,abs_div]
  have hc : 0 ≤ 2*((1/2:ℝ)*(rp (H i) X + rp (H i) Z)) := by positivity
  rw [abs_of_nonneg hc]
  rcases hc.eq_or_lt with he | he
  · rw [← he, div_zero]
    norm_num
  rw [div_le_iff₀ he, abs_le]
  constructor <;> linarith

omit [Nonempty n] [DecidableEq n] in
lemma halfScore_mean (H : Ω → Mat n) (X Z : Mat n) :
    mean (bundle H (halfScore H X Z)) (Z-X) = oneFisher H (mid X Z) (Z-X) / 2 := by
  rw [bundle_mean, oneFisher, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [halfScore, div_mul_eq_mul_div, sq, mul_comm (2:ℝ)]
    ring

omit [Nonempty n] [DecidableEq n] in
lemma halfScore_square (H : Ω → Mat n) (X Z : Mat n) :
    square (bundle H (halfScore H X Z)) (mid X Z) =
      oneFisher H (mid X Z) (Z-X) / 4 := by
  rw [bundle_square,oneFisher, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [halfScore]
  by_cases he : rp (H i) (mid X Z) = 0
  · rw [he,mul_zero,div_zero,zero_div]
  field_simp
  ring

lemma solve_small {a J : ℝ} (ha : 0 ≤ a) (h : (J / 2) ^ 2 ≤ 16 * a * (J / 4 + a)) : J ≤ 20*a := by
  by_contra! h'
  nlinarith only [h, mul_pos (sub_pos.mpr h') (show 0 < J+4*a by linarith), sq_nonneg a]

theorem jOne_small (hv : traceless V) (hy : proc V Y)
    (hx : X ∈ retain V h Y) (hz : Z ∈ retain V h Y) :
    jOne V (mid X Z) (Z-X) ≤ 20 * h ^ 2 := by
  apply csSup_le (oneValues_nonempty hv _ _)
  rintro _ ⟨m,H,hp,ht,rfl⟩
  have he := pair_mean hv hy hx hz
    (bundle_mem hv hp ht (halfScore_bound hx.1 hz.1 hp))
  rw [halfScore_mean, denom, halfScore_square] at he
  exact solve_small (sq_nonneg h) he

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
