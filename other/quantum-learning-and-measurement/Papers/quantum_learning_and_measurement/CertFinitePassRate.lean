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

public import Papers.quantum_learning_and_measurement.CertFiniteTiming

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact sign cost, bounded uniformly even on singular output states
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

theorem measurement_bounds (hk : ∑ i, (K i)ᴴ * K i = 1) (hr : ‖r‖ = 1)
    (hv : Vᴴ * V = 1) (i : J) (j : ℕ) :
    0 ≤ rejectAt K r V i j ∧ rejectAt K r V i j ≤ 1 := by
  obtain ⟨hp,ht⟩ := output_state hk hr hv i j
  obtain ⟨hl,hu⟩ := sign_effect (by simp : (Sum.inl () : Lab J) ≠ .inr i)
  have hh := rp_nonneg hp hu
  rw [rp_complement _ ht,rp_comm] at hh
  exact ⟨rp_nonneg hl hp,sub_nonneg.mp hh⟩

theorem time_probability [Nonempty J] (hc : Channel C) (hr : ‖r‖ = 1)
    (hv : Vᴴ * V = 1) (ht : 0 < t) : timeMean (blockMatrix C r V) t ≤ 1 := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  rw [← time_law hk hr hv]
  have hp : 0 < (t:ℝ) * dim J := mul_pos (Nat.cast_pos.mpr ht) dim_pos
  rw [div_le_iff₀ hp,one_mul]
  refine (Finset.sum_le_sum (s := Finset.range t) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => (measurement_bounds hk hr hv i (j+1)).2).trans
        ?_
  simp [dim]

theorem time_good (hc : Channel C) (hr : ‖r‖ = 1)
    (hv : Vᴴ * V = 1) (ht : 0 < t) (hε : 0 < ε) (hp : ε ≤ echoHalfDiamond C (choiOp 1))
    (he : dim J / (9 * dim D) * ‖1 - deviceMatrix C r‖ ≤ ‖Vᴴ * (1 - deviceMatrix C r) * V‖) :
    min 1 (((t:ℝ)*dim J*ε/(18*dim D))^2)/(64 * dim J) ≤
      timeMean (blockMatrix C r V) t := by
  have h := mul_le_mul_of_nonneg_left (block_defect hc hr hv hp he)
    (Nat.cast_nonneg (α := ℝ) t)
  rw [← mul_div_assoc,← mul_assoc] at h
  refine le_trans ?_ (time_lower (block_contract hc hr hv) ht)
  exact div_le_div_of_nonneg_right (min_le_min le_rfl
    (pow_le_pow_left₀ (by unfold dim; positivity) h 2)) (by unfold dim; positivity)

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
