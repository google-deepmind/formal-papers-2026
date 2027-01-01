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

public import Papers.quantum_learning_and_measurement.PhaseControl

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A physical one-qubit readout

The two effects are complementary equatorial projectors. The axis
depends only on the candidates and the copy budget. A single fixed pair
of arms is used at every step and under both hypotheses.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate


/-- `phaseEffect` is given by `fringe (conj u)`. -/
def phaseEffect (u : ℂ) : Qub := fringe (conj u)

theorem phaseEffect_psd {u : ℂ} (hu : u * conj u = 1) :
    (phaseEffect u).PosSemidef := by
  let v : Bool → ℂ := fun i => if i then conj u else 1
  have he : phaseEffect u = (1/2 : ℝ) • vecMulVec v (star v) := by
    ext i j
    cases i <;> cases j <;>
      simp [phaseEffect,fringe,vecMulVec,v,← Complex.coe_smul,
        mul_comm (conj u), hu] <;> ring
  rw [he]
  exact (posSemidef_vecMulVec_self_star v).smul (by norm_num)

theorem phaseEffect_measure {u : ℂ} (hu : u * conj u = 1) :
    (phaseEffect u).PosSemidef ∧ (phaseEffect (-u)).PosSemidef ∧
      phaseEffect u + phaseEffect (-u) = 1 := by
  refine ⟨phaseEffect_psd hu,phaseEffect_psd (by simpa using hu),?_⟩
  ext i j
  cases i <;> cases j <;> simp [phaseEffect,fringe] <;> ring

theorem phaseEffect_prob (u w : ℂ) :
    trace (phaseEffect u * fringe w) = (1 + (u * w).re : ℂ) / 2 := by
  simp only [phaseEffect,trace,diag_apply,Matrix.mul_apply,Fintype.sum_bool,
    fringe,of_apply,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte,
    starRingEnd_self_apply,Complex.re_eq_add_conj,map_mul]
  ring

theorem phaseEffect_projector {u : ℂ} (hu : u * conj u = 1) :
    phaseEffect u * phaseEffect u = phaseEffect u := by
  ext i j
  cases i <;> cases j <;>
    simp [phaseEffect,fringe,Matrix.mul_apply] <;>
    field_simp <;> first | ring1 | linear_combination hu

theorem fringe_start : (fringe 1).PosSemidef ∧ trace (fringe 1) = 1 := by
  refine ⟨by simpa [phaseEffect] using phaseEffect_psd (u := 1) (by simp),?_⟩
  norm_num [fringe,trace,Fintype.sum_bool]

variable {P : List Port}

/-- `circuitAccept` is given by `(trace (phaseEffect u * repeatControl (branchPair a b c z)
M)).re`. -/
def circuitAccept (a b : Arm P) (u : ℂ) (M : ℕ) (c : Circuit P) (z : ℂ) : ℝ :=
  (trace (phaseEffect u * repeatControl (branchPair a b c z) M)).re

theorem circuitAccept_eq {a b : Arm P} {Z : Sq P ℂ}
    (he : a.wiresᴴ * b.wires = (outputDim P : ℂ) • Z)
    {c : Circuit P} {z : ℂ} (hc : c.ValidAt z) (M : ℕ) (u : ℂ) :
    circuitAccept a b u M c z = (1 + (u * trace (c.scaled z * Z)^M).re) / 2 := by
  rw [circuitAccept,branchControl he hc,phaseEffect_prob]
  simp

theorem physical_quarter {M : ℕ} {c₀ c₁ : Circuit P} {z₀ z₁ : ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hm : 1 ≤ M)
    (h₀ : c₀.ValidAt z₀) (h₁ : c₁.ValidAt z₁) :
    ∃ (a b : Arm P) (u : ℂ), u * conj u = 1 ∧
      Phase.tAll (portSpace P) M (c₀.scaled z₀) (c₁.scaled z₁) / 4 ≤
        |circuitAccept a b u M c₁ z₁ - circuitAccept a b u M c₀ z₀| := by
  let _ := history_nonempty P ha ho
  obtain ⟨Z,H,K,hz,_,_,hgap⟩ := Phase.quarter (portSpace_traceless P) hm
    (c₀.physical z₀ h₀) (c₁.physical z₁ h₁)
  obtain ⟨a,b,he⟩ := arms_realized ha ho hz
  obtain ⟨u,hu,hu'⟩ := Phase.align
    (trace (c₁.scaled z₁ * Z) ^ M - trace (c₀.scaled z₀ * Z) ^ M)
  refine ⟨a,b,u,hu,?_⟩
  rw [circuitAccept_eq he h₁, circuitAccept_eq he h₀, ← sub_div, add_sub_add_left_eq_sub,
    ← Complex.sub_re, ← mul_sub, hu', Complex.ofReal_re, abs_of_nonneg (by positivity)]
  exact hgap


end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
