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

public import Papers.quantum_learning_and_measurement.StopBridgeOrbit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

/-- Fields of `Pick` for the companion construction: `first`, `single`, `separated`, `fixed`. -/
structure Pick (τ : ι → ι) (κ η : Type) where
  /-- `Pick.first` has type `κ ↪ ι`. -/
  first : κ ↪ ι
  /-- `Pick.single` has type `η ↪ ι`. -/
  single : η ↪ ι
  /-- `Pick.separated` has type `∀ i j, first i ≠ τ (first j)`. -/
  separated : ∀ i j, first i ≠ τ (first j)
  /-- `Pick.fixed` has type `∀ j, τ (single j) = single j`. -/
  fixed : ∀ j, τ (single j) = single j

variable {W : ι → Mat n} {τ : ι → ι}

/-- `Pick.family` is given by `Sum.elim (fun i => sides (W (P.first i.1)) i.2) (fun i => W
(P.single i))`. -/
def Pick.family (P : Pick τ κ η) (W : ι → Mat n) : (κ × Bool) ⊕ η → Mat n :=
  Sum.elim (fun i => sides (W (P.first i.1)) i.2) (fun i => W (P.single i))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
theorem Pick.disjoint (P : Pick τ κ η) (i : κ) (j : η) :
    P.first i ≠ P.single j := by
  intro he
  apply P.separated i i
  rw [he,P.fixed]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
theorem Pick.hermitian (P : Pick τ κ η) (hw : Orbit W τ) (j : η) :
    (W (P.single j)).IsHermitian := (hw.dagger _).trans (congrArg W (P.fixed j))

omit [Fintype ι] [DecidableEq κ] [DecidableEq η] in
theorem Pick.energy (P : Pick τ κ η) (hw : Orbit W τ) :
    ∑ z, P.family W z * P.family W z =
      (Fintype.card ((κ × Bool) ⊕ η) : ℂ) • (1 : Mat n) := by
  have hp (j : η) : W (P.single j) * W (P.single j) = 1 := by
    simpa only [(P.hermitian hw j).eq] using hw.unitary (P.single j)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [family,Sum.elim_inl,Sum.elim_inr,fun i => sides_balanced (hw.unitary (P.first i)),
    hp,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,sum_const,card_univ]
  rw [add_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
theorem Pick.cross (P : Pick τ κ η) (hw : Orbit W τ) (i : κ × Bool) (j : η) :
    hs (sides (W (P.first i.1)) i.2) (W (P.single j)) = 0 :=
  hw.half (P.disjoint _ _) (by rw [P.fixed]; exact P.disjoint _ _) _

omit [Fintype ι] in
theorem Pick.valid (P : Pick τ κ η) (hw : Orbit W τ) : OffDiagonal (P.family W) := by
  refine ⟨?_,P.energy hw,?_,?_⟩
  · rintro (i|j)
    · exact sides_hermitian _ _
    exact P.hermitian hw j
  · rintro (i|j) x
    · exact sides_hollow (hw.hollow _) _ x
    exact hw.hollow _ x
  rintro (i|i) (j|j)
  · simpa [family,Prod.ext_iff] using hw.mutual (P.separated i.1 j.1) i.2 j.2
  · exact P.cross hw i j
  · rw [← hs_conj]
    simpa [family] using congrArg (starRingEnd ℂ) (P.cross hw j i)
  simp [family,hw.orthogonal]

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
