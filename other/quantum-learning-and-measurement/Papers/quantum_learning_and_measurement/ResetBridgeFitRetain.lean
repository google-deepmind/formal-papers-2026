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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitScales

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

lemma widths {a s t u : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : (s - u) ^ 2 ≤ a * (u + a)) (h₂ : (t - u) ^ 2 ≤ a * (u + a)) :
    u + a ≤ 4 * ((s+t)/2 + a) := by
  let w := u + a
  let z := (s+t)/2 + a
  have hz : a ≤ z := by unfold z; linarith
  have hdiff : (w-z)^2 ≤ a*w := by
    unfold w z
    nlinarith only [h₁,h₂,sq_nonneg (s-t)]
  change w ≤ 4*z
  by_contra! h
  have hpos : 0 < w := by linarith
  have hq : (3*w/4)^2 < (w-z)^2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  nlinarith only [hq,hdiff,mul_lt_mul_of_pos_right (show 4*a < w by linarith) hpos,sq_nonneg w]

omit [DecidableEq n] [Nonempty n] in
lemma square_mid (q : Report n) (X Z : Mat n) :
    square q (mid X Z) = (square q X + square q Z) / 2 := by
  unfold mid square
  rw [rp_smul,rp_add]
  ring

theorem comparable_mid (hv : traceless V) (hy : proc V Y)
    (hx : X ∈ retain V h Y) (hz : Z ∈ retain V h Y) (hq : q ∈ reports V) :
    denom q Y h ≤ 4 * denom q (mid X Z) h := by
  obtain ⟨q',hq',he,hle⟩ := squared hv hq
  have h₁ := hx.2 q' hq'
  have h₂ := hz.2 q' hq'
  rw [he,he,denom] at h₁ h₂
  unfold denom
  rw [square_mid]
  have hu := mul_le_mul_of_nonneg_left (add_le_add_left (hle Y hy) (h^2)) (sq_nonneg h)
  exact widths (sq_nonneg _) (square_bounds hq hx.1).1 (square_bounds hq hz.1).1
      (h₁.trans hu) (h₂.trans hu)

theorem pair_mean (hv : traceless V) (hy : proc V Y)
    (hx : X ∈ retain V h Y) (hz : Z ∈ retain V h Y) (hq : q ∈ reports V) :
    mean q (Z - X) ^ 2 ≤ 16 * h ^ 2 * denom q (mid X Z) h := by
  have h₁ := hx.2 q hq
  have h₂ := hz.2 q hq
  have h₃ := mul_le_mul_of_nonneg_left (comparable_mid hv hy hx hz hq) (sq_nonneg h)
  rw [mean,rp_sub]
  change (mean q Z - mean q X)^2 ≤ _
  nlinarith only [h₁,h₂,h₃,sq_nonneg (mean q Z + mean q X - 2*mean q Y)]

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
