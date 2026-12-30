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

public import Papers.quantum_learning_and_measurement.CertFinitePassRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One finite laboratory common to all memoryless alternatives
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

variable {C : Mat (D × D)} {ε : ℝ} {t : ℕ}

variable {W : Samples D → Matrix D J ℂ}

/-- `blockReject` is given by `(∑ s, timeMean (blockMatrix C r (W s)) t) / dim (Samples D)`. -/
def blockReject (W : Samples D → Matrix D J ℂ) (r : Ket D) (t : ℕ) (C : Mat (D × D)) :=
  (∑ s, timeMean (blockMatrix C r (W s)) t) / dim (Samples D)

/-- `blockGain` is given by `min 1 ((t*k*ε/(18*d))^2) / (2704*k)`. -/
def blockGain (d k t ε : ℝ) := min 1 ((t*k*ε/(18*d))^2) / (2704*k)

theorem gain_nonneg (d t ε : ℝ) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ blockGain d k t ε := by
  unfold blockGain
  positivity

theorem probability [Nonempty J] (hc : Channel C) (hr : ‖r‖ = 1)
    (hw : ∀ s, (W s)ᴴ * W s = 1) (ht : 0 < t) :
    0 ≤ blockReject W r t C ∧ blockReject W r t C ≤ 1 := by
  have hp : 0 < dim (Samples D) := dim_pos
  rw [blockReject]
  refine ⟨div_nonneg (Finset.sum_nonneg fun s _ => time_nonneg hc hr (hw s) ht) hp.le,?_⟩
  rw [div_le_iff₀ hp,one_mul]
  refine (Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    time_probability hc hr (hw s) ht).trans ?_
  simp [dim]

theorem target (hr : ‖r‖ = 1) (hw : ∀ s, (W s)ᴴ * W s = 1) (t : ℕ) :
    blockReject W r t (choiOp 1) = 0 := by
  simp only [blockReject,time_success hr (hw _),Finset.sum_const_zero,zero_div]

theorem uniformity [Nonempty J] (hd : Fintype.card J ≤ Fintype.card D) :
    ∃ W : Samples D → Matrix D J ℂ, (∀ s, (W s)ᴴ*W s = 1) ∧
      ∀ (C : Mat (D × D)) (r : Ket D) (t : ℕ) (ε : ℝ), Channel C → ‖r‖=1 →
      0 < t → 0 < ε → ε ≤ echoHalfDiamond C (choiOp 1) →
      blockGain (dim D) (dim J) t ε ≤ blockReject W r t C := by
  obtain ⟨W,hw,he⟩ := compression hd
  refine ⟨W,hw,fun C r t ε hc hr ht hε hp => ?_⟩
  have hg := (he (1-deviceMatrix C r)).pay (fun s => timeMean (blockMatrix C r (W s)) t)
    (fun s => time_nonneg hc hr (hw s) ht) (by unfold dim; positivity)
    (fun s hi => time_good hc hr (hw s) ht hε hp hi)
  rw [blockReject,le_div_iff₀ (dim_pos (n := Samples D))]
  exact (le_of_eq (by unfold dim blockGain; ring)).trans hg

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
