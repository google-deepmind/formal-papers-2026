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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite lists of independently sampled process instruments
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable {n : ℕ} [DecidableEq L]

/-- Abbreviation for `(Fin n → L) → Mat (Fin n → D)`. -/
abbrev Sheet (D L : Type) (n : ℕ) := (Fin n → L) → Mat (Fin n → D)

/-- The joint experiment must be normalized on every product of independent
deterministic substitutions. This definition imposes no particular order. -/
def valid (V : Submodule ℝ (Mat D)) (H : Sheet D L n) :=
  (∀ g, (H g).PosSemidef) ∧
  ∀ Y : Fin n → Mat D, (∀ i, proc V (Y i)) → (∑ g, rp (H g) (Stream.tensor Y)) = 1

/-- `copies` is given by `Stream.tensor (fun i => A (g i))`. -/
def copies (A : L → Mat D) (g : Fin n → L) :=
  Stream.tensor (fun i => A (g i))

/-- `errors` is given by `(Finset.univ.filter (fun i => g i ≠ k i)).card`. -/
def errors (g k : Fin n → L) := (Finset.univ.filter (fun i => g i ≠ k i)).card

/-- `tilt` is given by `if g = k then 1 else v`. -/
def tilt (v : ℝ) (g k : L) : ℝ := if g = k then 1 else v

/-- `tilted` is given by `∑ k, tilt v g k • A k`. -/
def tilted (A : L → Mat D) (v : ℝ) (g : L) := ∑ k, tilt v g k • A k

/-- `expected` is given by `∑ g, ∑ k, f (errors g k) * rp (H g) (copies A k)`. -/
def expected (A : L → Mat D) (H : Sheet D L n) (f : ℕ → ℝ) : ℝ :=
  ∑ g, ∑ k, f (errors g k) * rp (H g) (copies A k)

omit [Fintype L] in
lemma tilted_power (g k : Fin n → L) (v : ℝ) :
    (∏ i, tilt v (g i) (k i)) = v ^ errors g k := by
  rw [errors, ← Finset.prod_const, Finset.prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : g i = k i <;> simp [tilt,h]

omit [Fintype D] [DecidableEq D] in
lemma weighted_copies (A : L → Mat D) (v : ℝ) (g : Fin n → L) :
    copies (tilted A v) g = ∑ k : Fin n → L, v ^ errors g k • copies A k := by
  have hh (k : Fin n → L) : v ^ errors g k • copies A k =
      Stream.tensor (fun i => tilt v (g i) (k i) • A (k i)) := by
    rw [Stream.tensor_smul, tilted_power]
    rfl
  simp_rw [hh]
  ext x y
  simp only [copies, tilted, Matrix.sum_apply, Stream.tensor_apply]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => L)
    (fun i k => (tilt v (g i) k • A k) (x i) (y i))

omit [DecidableEq D] in
lemma expected_power (A : L → Mat D) (H : Sheet D L n) (v : ℝ) :
    expected A H (fun d => v^d) = ∑ g, rp (H g) (copies (tilted A v) g) := by
  simp only [expected, weighted_copies, pair_sum, rp_smul]

omit [Fintype D] [DecidableEq D] in
lemma split (A : L → Mat D) (v : ℝ) (g : L) :
    tilted A v g = v • (∑ k, A k) + (1-v) • A g := by
  have he (k : L) : tilt v g k • A k =
      v • A k + (if g = k then (1-v) • A k else 0) := by
    by_cases h : g = k
    · subst k; simp [tilt,← add_smul]
    · simp [tilt,h]
  simp [tilted,he,Finset.sum_add_distrib,smul_sum]

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
