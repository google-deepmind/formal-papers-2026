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

public import Papers.quantum_learning_and_measurement.GatePairAngle
public import Papers.quantum_learning_and_measurement.GatePairTail
public import Papers.quantum_learning_and_measurement.StreamSlots

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive tests on prefixes of heterogeneous gates

All matrices use ordinary Choi units. Each ending may return a vector
in its own output space. The matrix B at that ending includes any
private purification registers. Its total effect is Bᴴ B.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- Abbreviation for `n j × n j`. -/
abbrev Site {L : ℕ} (n : Fin L → Type) (j : Fin L) := n j × n j

/-- Abbreviation for `∀ j : Finset.Iic t, Site n j`. -/
abbrev Prefix {L : ℕ} (n : Fin L → Type) (t : Fin L) :=
  ∀ j : Finset.Iic t, Site n j

variable {L : ℕ} {n m : Fin L → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Fintype (m i)]
    {U : ∀ i, Gate (n i)} {T : ∀ t, Mat (Prefix n t)}
    {B : ∀ t, Matrix (m t) (Prefix n t) ℂ} {allowed : Fin L → Prop}

/-- The ordered tensor product of the first t+1 slots. -/
def product (X : ∀ i, Mat (Site n i)) (t : Fin L) : Mat (Prefix n t) :=
  Stream.tensor (fun i : Finset.Iic t => X i)

/-- Fields of `Test` for positive tests on prefixes of heterogeneous gates: `positive`,
`normalized`, `forbidden`. -/
structure Test (allowed : Fin L → Prop) (T : ∀ t, Mat (Prefix n t)) : Prop where
  /-- `Test.positive` has type `∀ t, (T t).PosSemidef`. -/
  positive : ∀ t, (T t).PosSemidef
  /-- `Test.normalized` in positive tests on prefixes of heterogeneous gates. -/
  normalized : ∀ X : ∀ i, Mat (Site n i), (∀ i, Channel (X i)) →
    ∑ t, (T t * product X t).trace = 1
  /-- `Test.forbidden` has type `∀ t, ¬ allowed t → T t = 0`. -/
  forbidden : ∀ t, ¬ allowed t → T t = 0

/-- `seed` is given by `WithLp.toLp 2 (fun a => ∏ i : Finset.Iic t, choiKet (X i) (a i))`. -/
def seed (X : ∀ i, Mat (n i)) (t : Fin L) : Ket (Prefix n t) :=
  WithLp.toLp 2 (fun a => ∏ i : Finset.Iic t, choiKet (X i) (a i))

/-- `output` is given by `act (B t) (seed X t)`. -/
def output (B : ∀ t, Matrix (m t) (Prefix n t) ℂ) (X : ∀ i, Mat (n i)) (t : Fin L) :=
  act (B t) (seed X t)

/-- `dyad` is given by `vecMulVec (choiKet Y) (star (choiKet X))`. -/
def dyad {q : Type} (X Y : Mat q) := vecMulVec (choiKet Y) (star (choiKet X))

omit [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem seed_outer (X Y : ∀ i, Mat (n i)) (t : Fin L) :
    product (fun i => dyad (X i) (Y i)) t =
      vecMulVec (seed Y t).ofLp (star (seed X t).ofLp) := by
  ext x y
  simp only [product, Stream.tensor_apply, dyad, vecMulVec_apply, seed, WithLp.ofLp_toLp,
    Pi.star_apply, star_prod, Finset.prod_mul_distrib]

omit [∀ i, DecidableEq (n i)] in
theorem output_inner (hb : ∀ t, (B t)ᴴ * B t = T t) (X Y : ∀ i, Mat (n i)) (t : Fin L) :
    ⟪output B X t,output B Y t⟫_ℂ =
      (T t * product (fun i => dyad (X i) (Y i)) t).trace := by
  rw [output, output, act_inner, hb, seed_outer, trace_outer]

omit [∀ i, DecidableEq (n i)] in
theorem output_sq (hb : ∀ t, (B t)ᴴ * B t = T t) (X : ∀ i, Mat (n i)) (t : Fin L) :
    (↑(‖output B X t‖^2) : ℂ) = (T t * product (fun i => choiOp (X i)) t).trace := by
  rw [← self, output_inner hb]
  rfl

/-- The assignment with the first k choices switched to plus. -/
def mode (U : ∀ i, Gate (n i)) (k : Fin (L + 1)) (i : Fin L) :=
  if i.castSucc < k then (U i).plus else (U i).minus

theorem mode_channel (U : ∀ i, Gate (n i)) (k : Fin (L + 1)) (i : Fin L) :
    Channel (choiOp (mode U k i)) := by
  apply unitary_channel
  unfold mode
  split
  · exact (U i).right
  · exact (U i).left

theorem mode_minus (U : ∀ i, Gate (n i)) (i : Fin L) :
    mode U 0 i = (U i).minus := ite_eq_right (Fin.not_lt_zero _)

theorem mode_plus (U : ∀ i, Gate (n i)) (i : Fin L) :
    mode U (Fin.last L) i = (U i).plus := ite_eq_left (Fin.castSucc_lt_last i)

omit [∀ i, Fintype (m i)] in
theorem mode_frozen (U : ∀ i, Gate (n i)) (B : ∀ t, Matrix (m t) (Prefix n t) ℂ)
    (j : Fin L) : output B (mode U j.succ) j = output B (mode U (Fin.last L)) j := by
  unfold output
  apply congrArg (act _)
  ext x
  simp only [seed, WithLp.ofLp_toLp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mode_plus, mode, ite_eq_left (Fin.castSucc_lt_succ_iff.mpr (Finset.mem_Iic.mp i.property))]

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
