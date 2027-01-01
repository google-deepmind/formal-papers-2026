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

public import Papers.quantum_learning_and_measurement.StopBridgeTransformation
public import Papers.quantum_learning_and_measurement.EchoMemoryBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

open Phase.EchoMemory

variable {ω : Type} [Fintype ω] {B : ω → Matrix b a ℂ} {P : Matrix b a ℂ}

omit [Fintype b] [DecidableEq b] in
omit [DecidableEq a] in
theorem pure_output (ho : ∀ X : Mat a, ∑ x, B x * X * (B x)ᴴ = P * X * Pᴴ) :
    output B = outer P P := by
  classical
  ext ⟨i,u⟩ ⟨j,v⟩
  have he := Matrix.ext_iff.mpr (ho (Matrix.single u v 1)) i j
  simpa [output,outer_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,ite_and]
    using he

omit [DecidableEq b] in
/-- An isometric output forces every surviving path through any cut to retain
at least the dimension of the arbitrary external input. -/
theorem nominal_cut [Nonempty a] (hi : Pᴴ * P = 1) (ho : output B = outer P P) :
    (∃ h, B h ≠ 0) ∧
    ∀ h, B h ≠ 0 → ∀ (d : Type) [Fintype d] (C : Matrix b d ℂ) (L : Matrix d a ℂ),
      C * L = B h → Fintype.card a ≤ Fintype.card d := by
  have hp : hs P P ≠ 0 := by
    rw [hs,hi,Matrix.trace_one]
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  obtain ⟨c,hc,hb⟩ := pure_branches ho hp
  constructor
  · obtain ⟨x,hx⟩ := nonzero_branch hc
    refine ⟨x,?_⟩
    rw [hb]
    exact smul_ne_zero hx (fun he => hp (by simp [hs,he]))
  intro x hx d _ C L he
  have hn : c x ≠ 0 := fun h => hx (by rw [hb,h,zero_smul])
  have ht : ((c x)⁻¹ • (Pᴴ*C)) * L = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_assoc,he,hb,Matrix.mul_smul,hi,smul_smul,
      inv_mul_cancel₀ hn,one_smul]
  rw [← Matrix.rank_one (R:=ℂ) (n:=a),← ht]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

omit [DecidableEq b] in
theorem nominal_register [Nonempty a] {budget : ℕ} {K : Paths n a b ω m}
    (hk : Runs n b budget K) (j : Fin m) (hj : j.val + 1 < m)
    (hi : Pᴴ * P = 1) (ho : output (K (fun _ => 1)) = outer P P) :
    Fintype.card a ≤ budget := by
  obtain ⟨⟨x,hx⟩,hc⟩ := nominal_cut hi ho
  obtain ⟨d,_,hd,C,L,_,he,_⟩ := hk.cut (fun _ : Unit => 1) j hj x
  exact (hc x hx d C L he).trans hd

theorem identity_register [Nonempty a] {budget : ℕ} {K : Paths n a a ω m}
    (hk : Runs n a budget K) (j : Fin m) (hj : j.val + 1 < m)
    (ho : ∀ X : Mat a, ∑ x, K (fun _ => 1) x * X * (K (fun _ => 1) x)ᴴ = X) :
    Fintype.card a ≤ budget :=
  nominal_register hk j hj (P:=1) (by simp) (pure_output (by simpa using ho))

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
