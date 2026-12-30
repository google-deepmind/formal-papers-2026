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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorRegion

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

variable {k : ℕ}

namespace Criterion
variable (C : Criterion D) (s : Split D d) (q : Coordinates d κ)

theorem nearest_exists (hh : 0 < h) (Y : Mat D) :
    ∃ x ∈ region s q h, ∀ u ∈ region s q h,
      C.gap Y (matrix s q x) ≤ C.gap Y (matrix s q u) := by
  obtain ⟨x,hx,hm⟩ := (region_compact s q h).exists_isMinOn
    (region_nonempty s q hh) ((C.cont Y).comp (matrix_cont s q)).continuousOn
  exact ⟨x,hx,fun u hu => hm hu⟩

/-- `nearest` is given by `(C.nearest_exists s q hh Y).choose`. -/
def nearest (hh : 0 < h) (Y : Mat D) :=
  (C.nearest_exists s q hh Y).choose

theorem nearest_mem (hh : 0 < h) (Y : Mat D) :
    C.nearest s q hh Y ∈ region s q h := (C.nearest_exists s q hh Y).choose_spec.1

/-- `projected` is given by `C.nearest s q hh (C.pick Y ε w)`. -/
def projected (hh : 0 < h) (Y : Ω → Mat D) (ε : ℝ) (w : Fin k → Ω) :=
  C.nearest s q hh (C.pick Y ε w)

omit [Fintype Ω] in
theorem projected_bound (hh : 0 < h) {Y : Ω → Mat D} {S : Finset Ω}
    (hx : x ∈ region s q h) (hs : ∀ y ∈ S, C.gap (matrix s q x) (Y y) ≤ ε)
    {w : Fin k → Ω} (hw : k < 2 * (votes S w).card) :
    C.gap (matrix s q x) (matrix s q (C.projected s q hh Y ε w)) ≤ 6*ε := by
  have hg := C.majority Y hs hw
  have he := (C.nearest_exists s q hh (C.pick Y ε w)).choose_spec.2 x hx
  rw [C.symm _ (matrix s q x)] at he
  refine (C.triangle _ (C.pick Y ε w) _).trans ?_
  exact (add_le_add hg (he.trans hg)).trans_eq (by ring)

omit [Fintype Ω] in
theorem projected_trace (hh : 0 < h) {Y : Ω → Mat D} {S : Finset Ω}
    (hx : x ∈ region s q h) (hs : ∀ y ∈ S, C.gap (matrix s q x) (Y y) ≤ ε)
    {w : Fin k → Ω} (hw : k < 2 * (votes S w).card) :
    traceNorm (matrix s q (C.projected s q hh Y ε w) - matrix s q x) ≤
      12 * Fintype.card D * ε := by
  refine (C.choi _ _ ((matrix_self _ _ _).sub (matrix_self _ _ _))).trans ?_
  rw [C.symm]
  refine (mul_le_mul_of_nonneg_left (C.projected_bound s q hh hx hs hw)
    (by positivity : 0 ≤ (2 : ℝ) * Fintype.card D)).trans_eq ?_
  ring
end Criterion

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
