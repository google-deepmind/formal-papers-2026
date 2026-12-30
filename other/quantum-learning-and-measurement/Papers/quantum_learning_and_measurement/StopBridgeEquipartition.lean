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

public import Papers.quantum_learning_and_measurement.StopBridgeSimplex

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

/-- Fields of `Groups` for the companion construction: `size`, `eqv`, `positive`, `equitable`,
`lower`, `upper`. -/
structure Groups (n ι : Type) [Fintype n] [Fintype ι] where
  /-- `Groups.size` has type `ι → ℕ`. -/
  size : ι → ℕ
  /-- `Groups.eqv` has type `n ≃ Σ i, Fin (size i)`. -/
  eqv : n ≃ Σ i, Fin (size i)
  /-- `Groups.positive` has type `∀ i, 0 < size i`. -/
  positive : ∀ i, 0 < size i
  /-- `Groups.equitable` has type `∀ i j, size i ≤ size j + 1`. -/
  equitable : ∀ i j, size i ≤ size j + 1
  /-- `Groups.lower` has type `∀ i, Fintype.card n ≤ 2 * (Fintype.card ι * size i)`. -/
  lower : ∀ i, Fintype.card n ≤ 2 * (Fintype.card ι * size i)
  /-- `Groups.upper` has type `∀ i, Fintype.card ι * size i ≤ 2 * Fintype.card n`. -/
  upper : ∀ i, Fintype.card ι * size i ≤ 2 * Fintype.card n

omit [DecidableEq n] in
omit [DecidableEq ι] in
theorem groups_exist [Nonempty ι] (hn : Fintype.card ι ≤ Fintype.card n) :
    Nonempty (Groups n ι) := by
  classical
  let s := Fintype.card n
  let q := Fintype.card ι
  let d := s / q
  let r := s % q
  have hq : 0 < q := Fintype.card_pos
  have hd : 0 < d := Nat.div_pos hn hq
  have hr : r < q := Nat.mod_lt s hq
  have he : q*d + r = s := Nat.div_add_mod s q
  obtain ⟨S,_,hc⟩ := Finset.exists_subset_card_eq (s:=univ (α:=ι)) (n:=r) (by
    rw [card_univ]; exact hr.le)
  let size := fun i => d + if i ∈ S then 1 else 0
  have ht : ∑ i, size i = s := by
    simp [size,Finset.sum_add_distrib,hc,show Fintype.card ι = q from rfl,he]
  have hl (i) : d ≤ size i := Nat.le_add_right _ _
  have hu (i) : size i ≤ d+1 := by unfold size; split <;> omega
  have eq : Fintype.card n = Fintype.card (Σ i, Fin (size i)) := by
    simp [Fintype.card_sigma,ht,s]
  refine ⟨⟨size,Fintype.equivOfCardEq eq,fun i => hd.trans_le (hl i),
    fun i j => (hu i).trans (Nat.add_le_add_right (hl j) _),?_,?_⟩⟩
  · intro i
    have hi := Nat.mul_le_mul_left q (hl i)
    change s ≤ 2 * (q * size i)
    nlinarith
  intro i
  have hi := Nat.mul_le_mul_left q (hu i)
  change q * size i ≤ 2 * s
  change q ≤ s at hn
  nlinarith

/-- `Groups.w` is given by `((Fintype.card ι : ℝ) * G.size (G.eqv x).1)⁻¹`. -/
def Groups.w (G : Groups n ι) (x : n) : ℝ :=
  ((Fintype.card ι : ℝ) * G.size (G.eqv x).1)⁻¹

omit [DecidableEq n] [DecidableEq ι] in
theorem Groups.bounds [Nonempty ι] (G : Groups n ι) (x : n) :
    1 / (2 * (Fintype.card n : ℝ)) ≤ G.w x ∧ G.w x ≤ 2 / (Fintype.card n : ℝ) := by
  have : Nonempty n := ⟨x⟩
  let i := (G.eqv x).1
  have hs : 0 < (Fintype.card n : ℝ) := by positivity
  have hi : 0 < (G.size i : ℝ) := by exact_mod_cast G.positive _
  have hl : (Fintype.card n : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) * G.size i) := by
    exact_mod_cast G.lower i
  have hu : (Fintype.card ι : ℝ) * G.size i ≤ 2 * (Fintype.card n : ℝ) := by
    exact_mod_cast G.upper i
  have hc : 0 < (Fintype.card ι : ℝ) * G.size i := by positivity
  unfold w
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le hc hu,
    (div_le_div_iff₀ hc hs).mpr (by rw [one_mul]; exact hl)⟩

omit [DecidableEq n] [DecidableEq ι] in
theorem Groups.integral [Nonempty ι] (G : Groups n ι) (f : ι → ℝ) :
    ∑ x, G.w x * f (G.eqv x).1 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i := by
  rw [← Equiv.sum_comp G.eqv.symm,Fintype.sum_sigma,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have hn : (G.size i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.positive i).ne'
  simp [w]
  field_simp

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
