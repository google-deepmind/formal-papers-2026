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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadOutput

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {ι : Type} [Fintype ι] {depth : ι → ℕ} {β : ι → Type}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {C : ∀ i, Operation (Fin (depth i) → A) (β i)}


variable {H : ∀ i, β i → Mat (β i)}

omit [DecidableEq A] [Nonempty A] [∀ i, DecidableEq (β i)] in
lemma measured_info (H : ∀ i, β i → Mat (β i)) (f : E → Mat A) (v : E) :
    earned (record (depth := fun z : Sigma β => depth z.1) (effects depth C H) f) v =
      ∑ i, StopFilter.information (read (H i) (line v (output depth C f i))) := by
  rw [earned,StopFilter.information,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  exact congrArg StopFilter.contribution (funext fun t =>
    measure_eq H (fun _ => f (t • v)) i y (C := C))

omit [DecidableEq A] [Nonempty A] in
lemma measured_cost (hh : ∀ i, POVM (H i)) (f : E → Mat A) (v : E) (J : ℕ → ℝ) :
    (∑ z : Sigma β, base (depth := fun z => depth z.1) (effects depth C H) (f 0) z *
        J (depth z.1)) =
      ∑ i, mass (line v (output depth C f i)) 0 * J (depth i) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.sum_mul]
  unfold mass line
  rw [zero_smul]
  exact congrArg (· * J (depth i)) (measure_total hh (fun _ => f 0) i (C := C))

omit [∀ i, DecidableEq (β i)] in
theorem Valid.quantum (h : Valid V depth C) (s : Surface V f D) (v : E)
    (hl : ∀ i, depth i ≤ m) :
    (∑ i, qfi (line v (output depth C f i))) ≤
      factor m * ∑ i, mass (line v (output depth C f i)) 0 * allInfo V f D v (depth i) := by
  classical
  choose H hh he using fun i => (output_regular s v i (C := C)).measured
  have hb := (h.measured hh).dyadic s v (fun z => hl z.1)
  rw [measured_info,measured_cost hh f v] at hb
  simpa only [he] using hb

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
