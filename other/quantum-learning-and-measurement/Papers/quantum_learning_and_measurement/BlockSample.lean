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

public import Papers.quantum_learning_and_measurement.BlockScheme

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent-block sample lower bound

Start with a fixed adaptive scheme of finite-dimensional quantum laboratories.
A lower bound for uniform binary Choi tests already forces the order
D³ / (√R ε²), where D = |B × P| and R is the maximum block size.
The same estimate holds when the sample budget is only in expectation.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable {R : ℕ} {Ω : Type v} [Fintype Ω] {p : Mat (Half B × P) → Ω → ℝ} {c : Ω → ℕ}
  {ε : ℝ} {Y : Ω → Mat (B × P)}

omit [DecidableEq B] [Nonempty B] in
theorem half_nonempty (hb : 2 ≤ Fintype.card B) : Nonempty (Half B) :=
  Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega)

omit [DecidableEq B] [DecidableEq P] [Nonempty B] [Nonempty P] in
theorem real_dimension (P : Type u) [Fintype P] (hb : 2 ≤ Fintype.card B) :
    (Fintype.card (B × P) : ℝ) ≤ 3 * (Fintype.card (Half B × P) : ℝ) := by
  exact_mod_cast dimension P hb

theorem information_needed (hb : 2 ≤ Fintype.card B) {L : ℝ}
    {q : Coordinates (Half B × P) κ} (hp : Regular q p L)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 3 < 27 * L * (scale * ε) ^ 2 := by
  let : Nonempty (Half B) := half_nonempty hb
  have h := operational hp (doubles P (halves B)) (dimension P hb) he he' hs
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (real_dimension P hb) 3)
  rw [mul_pow]
  linarith only [h]

namespace Scheme

/-- Expected charge bound, allowing the number of specimens to depend on
outcomes both within each block and between blocks. -/
theorem lower_expected (h : Scheme B P R p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 3 <
      324 * scale ^ 2 * N * Real.sqrt R * ε ^ 2 := by
  have hi := information_needed hb (h.expected (Coordinates.canonical _) hc) he he' hs
  convert hi using 1
  ring

/-- The block-size-dependent lower bound for pathwise sample budgets. -/
theorem lower (h : Scheme B P R p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 3 <
      324 * scale ^ 2 * N * Real.sqrt R * ε ^ 2 := by
  have hi := information_needed hb (h.sample (Coordinates.canonical _) hc) he he' hs
  convert hi using 1
  ring

end Scheme
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
