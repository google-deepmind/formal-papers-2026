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

public import Papers.quantum_learning_and_measurement.WordSpectralCopies

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The sharp overlap needs normalization only on repeated unitary assignments
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
    QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}

theorem OnUnits.compare (h : OnUnits A) (hu : Uᴴ * U = 1) (P : Pair U V) :
    cos (min (π/2) (m*P.b)) ≤ ‖⟪homogeneous A U,homogeneous A V⟫_ℂ‖ := by
  rcases Nat.eq_zero_or_pos m with h₀|hm
  · subst m
    have he : productKet 0 V = productKet 0 U := by funext s; simp [productKet]
    have hl : homogeneous A V = homogeneous A U := by rw [homogeneous,homogeneous,he]
    rw [hl,of_norm (h U hu),norm_one]
    exact Real.cos_le_one _
  rcases lt_or_ge ((m:ℝ)*P.b) (π/2) with hb|hb
  · have hl : P.b < π/2 :=
      lt_of_le_of_lt (le_mul_of_one_le_left P.pos (by exact_mod_cast hm)) hb
    obtain ⟨f,hs,he,hv,hx⟩ := P.traverse hu
    have hk := (homo_band (A:=A) hx).endpoint_bound hb.le
      (fun t => by rw [h (f t) (hv t),one_pow])
    rw [hs,he hl,homo_phase,inner_smul_right] at hk
    rw [min_eq_right hb.le]
    exact hk.trans ((Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_pow,P.norm_turn,one_pow,
        one_mul]))
  rw [min_eq_left hb,Real.cos_pi_div_two]
  exact norm_nonneg _

/-- Abbreviation for `Fin m → n`. -/
abbrev Batch (m : ℕ) (n : Type) := Fin m → n
/-- Abbreviation for `Probe (fun _ : Fin m => n)`. -/
abbrev Strategy (m : ℕ) (n : Type) [Fintype n] := Probe (fun _ : Fin m => n)

/-- `emitted` is given by `B.state (fun _ => U)`. -/
def emitted (B : Strategy m n) (U : Mat n) :=
  B.state (fun _ => U)

lemma emitted_unit (B : Strategy m n) (hu : Uᴴ * U = 1) : ‖emitted B U‖ = 1 :=
  B.state_unit (fun _ => hu)

theorem parallel_overlap [Nonempty n] (m : ℕ) (P : Pair U V) :
    ∃ B : Strategy m n, ‖⟪emitted B U,emitted B V⟫_ℂ‖ = cos (min (π/2) (m*P.b)) := by
  obtain ⟨B,hB⟩ := attain (n:=fun _ : Fin m => n) (U:=fun _ => U) (V:=fun _ => V) (fun _ => P)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hB
  exact ⟨B,hB⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
