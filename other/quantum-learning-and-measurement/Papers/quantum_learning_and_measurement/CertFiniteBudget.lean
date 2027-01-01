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

public import Papers.quantum_learning_and_measurement.CertFiniteLong

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An integer query bound with no hidden dependence on confidence
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open Integrated.Cuts
open Real
variable {d S ε η : ℝ} {k n L t : ℕ}

/-- `spend` is given by `⌈Resources.cost d S ε * (1752193*log (1/η))⌉₊`. -/
def spend (d S ε η : ℝ) := ⌈Resources.cost d S ε * (1752193*log (1/η))⌉₊

theorem confidence_size (hη : 0 < η) (hη' : η ≤ 1 / 2) : 1/2 ≤ log (1/η) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1/η by positivity)
  rw [one_div,inv_inv] at h
  rw [one_div η]
  linarith only [h,hη']

theorem spend_bounds (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    d/ε+1 ≤ spend d S ε η ∧
    (spend d S ε η:ℝ) ≤ 1752195 * (Resources.cost d S ε * log (1/η)) := by
  have h₁ := confidence_size hη hη'
  have h₂ : 1 ≤ d/ε := (one_le_div he).mpr (he'.trans hd)
  have h₃ : d/ε ≤ Resources.cost d S ε := le_max_left _ _
  have h₄ : Resources.cost d S ε * (1/2) ≤ Resources.cost d S ε * log (1/η) :=
    mul_le_mul_of_nonneg_left h₁ (by linarith only [h₂,h₃])
  have hp : 0 ≤ Resources.cost d S ε * (1752193*log (1/η)) := by
    linarith only [h₂,h₃,h₄]
  exact ⟨le_trans (by linarith only [h₂,h₃,h₄]) (Nat.le_ceil _),
    (Nat.ceil_lt_add_one hp).le.trans (by linarith only [h₂,h₃,h₄])⟩

theorem spend_exponent (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 0 ≤ S) (hb : S ≤ ((L - 1 : ℕ) : ℝ) * k) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    0 < spend d S ε η ∧
    log (1/η) ≤ Resources.score d (Risk.trimmed S (spend d S ε η) k)
        ε (spend d S ε η) / 1752193 := by
  have hl := (spend_bounds (S := S) hd he he' hη hη').1
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hn : 0 < spend d S ε η := Nat.cast_pos (α := ℝ) |>.mp
    ((by positivity : 0 < d/ε+1).trans_le hl)
  refine ⟨hn,?_⟩
  rw [cap_recedes hp he hn hl hb,le_div_iff₀' (by norm_num : (0:ℝ)<1752193)]
  have hh := confidence_size hη hη'
  exact dual_upper hp he hs (by linarith only [hh]) (Nat.le_ceil _)

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
