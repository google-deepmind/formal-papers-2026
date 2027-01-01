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

public import Papers.quantum_learning_and_measurement.StopBridgeOrbitCount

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

omit [Fintype ι] in
theorem Orbit.transport {W : ι → Mat n} {τ : ι → ι} (hw : Orbit W τ) (e : a ≃ n) :
    Orbit (fun i => (W i).submatrix e e) τ := by
  refine ⟨hw.involution,?_,?_,fun i x => hw.hollow _ _,?_⟩
  · intro i
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hw.unitary,
      Matrix.submatrix_one_equiv]
  · intro i
    rw [Matrix.conjTranspose_submatrix,hw.dagger]
  intro i j
  rw [hs,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have he : ∀ X : Mat n, (X.submatrix e e).trace = X.trace := fun X =>
    Equiv.sum_comp e (fun i => X i i)
  rw [he,Fintype.card_congr e]
  exact hw.orthogonal i j

theorem offDiagonal_exists (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (t : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (H : κ → Mat n),
      OffDiagonal H ∧
      Fintype.card κ = min (2*(t/2)) (Fintype.card n * (Fintype.card n - 1)) := by
  let : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  let e : n ≃ ZMod (Fintype.card n) := Fintype.equivOfCardEq (ZMod.card _).symm
  simpa only [Weyl.count] using (Weyl.orbit.transport e).collect t

theorem spare (hs : 0 < s) (ht : t ≤ s ^ 2 - 1) :
    ∃ v, min (2*(t/2)) (s*(s-1)) + v = t ∧ v < s := by
  have he : s*(s-1)+s = s^2 := by
    rw [← Nat.mul_succ,show (s-1).succ = s by omega,sq]
  refine ⟨t-min (2*(t/2)) (s*(s-1)),by omega,?_⟩
  by_cases h : s = 1
  · subst s
    simp at ht
    subst t
    simp
  omega

/-- Full rank, normalized purification, centered generators, exact sum
of squares, and both operator inequalities on the Gram. -/
theorem universal (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (ht : t ≤ Fintype.card n ^ 2 - 1) :
    ∃ (C : Mat n) (H : Fin t → Mat n), Suitable C H := by
  obtain ⟨κ,_,_,H,hh,he⟩ := offDiagonal_exists n t
  obtain ⟨v,hv,hl⟩ := spare Fintype.card_pos ht
  rw [← he] at hv
  exact hh.complete hv hl

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
