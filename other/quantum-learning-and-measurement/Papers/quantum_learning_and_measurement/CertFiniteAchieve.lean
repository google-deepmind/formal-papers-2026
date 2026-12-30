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

public import Papers.quantum_learning_and_measurement.CertFiniteRecipe

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same prepared block attains the claimed exponent against every fault
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open Integrated.Cuts
open UnitaryMemory
open Real
open QuantumLearning.CombFactor (Ket)
variable {D : Type} [Fintype D] [DecidableEq D] {ε η S : ℝ} {k n L t : ℕ}
variable {C : Mat (D × D)}

variable [Nonempty D]
open QuantumLearning.CombFactor (basisKet basisKet_norm)

/-- `Performance` is given by `∃ P, Laboratory D n L k S P ∧ P (choiOp 1) = 1 ∧ ∀ C : Mat (D × D),
Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → P C ≤ exp (-v)`. -/
def Performance (D : Type) [Fintype D] [DecidableEq D] (n L k : ℕ) (S ε v : ℝ) :=
  ∃ P, Laboratory D n L k S P ∧ P (choiOp 1) = 1 ∧
    ∀ C : Mat (D × D), Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → P C ≤ exp (-v)

omit [Nonempty D] in
theorem Performance.lower {a b : ℝ} (h : Performance D n L k S ε a) (he : b ≤ a) :
    Performance D n L k S ε b := by
  obtain ⟨P,hp,hh,hu⟩ := h
  exact ⟨P,hp,hh,fun C hc hr => (hu C hc hr).trans (exp_le_exp.mpr (neg_le_neg he))⟩

theorem independent_rate (hn : 0 < n) (hl : 0 < L) (hs : 0 ≤ S) (he : 0 < ε) :
    Performance D n L k S ε (bellPrice (dim D) ε n) := by
  have h := Laboratory.independent (D := D) (k := k) hn hl hs
  exact ⟨_,h,h.perfect,fun _ hc hp => all_trials hc he hp n⟩

theorem coherent_rate (hd : k ≤ Fintype.card D) (hk : 0 < k)
    (ht : 0 < t) (hn : t ≤ n) (hl : t ≤ L) (hs : ((t - 1 : ℕ) : ℝ) * k ≤ S)
    (he : 0 < ε) :
    Performance D n L k S ε (coherentPrice (dim D) ε n k t) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨W,hw,hg⟩ := uniformity (D := D) (J := Fin k) (by simpa)
  obtain ⟨i⟩ := ‹Nonempty D›
  have h := Laboratory.coherent (basisKet i) W (basisKet_norm i) hw hk t ht hn hl hs
  refine ⟨_,h,h.perfect,fun C hc hp => ?_⟩
  have hp' := probability hc (basisKet_norm i) hw ht
  have hh := hg C (basisKet i) t ε hc (basisKet_norm i) ht he hp
  rw [show dim (Fin k) = k by simp [dim]] at hh
  exact repeat_bound (sub_nonneg.mpr hp'.2) (by rw [sub_sub_cancel]; exact hh) _

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
