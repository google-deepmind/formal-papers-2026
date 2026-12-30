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

public import Papers.quantum_learning_and_measurement.PaperAuditNineSearch
public import Papers.quantum_learning_and_measurement.PaperAuditNinePhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A scheduled physical readout with one qubit of memory
-/

noncomputable section
open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

namespace QuantumLearning.RepeatedReadout
open CombFactor WordBinary WordFamily WordSelection

variable {ι Ω : Type} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    {P : ι → List Port} {D : ∀ i, Sq (P i) ℂ} {f : ℝ → ∀ i, Sq (P i) ℂ} {l t u : ℝ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (portSpace (P i)) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)

include ha ho ht hp hf

theorem scheduled_ninth {slots : Ω → Finset ι} {α : ℝ} (O : Scheduler slots α)
    {b : ℕ} (hm : ∀ w, (slots w).card ≤ b) :
    let S := spaces P
    ∃ V U, (∀ i, f t i = V i * (V i)ᴴ) ∧
      (∀ i, Base (S i) (f t i) (D i) (V i) (U i)) ∧
      let w := Nine.scheduleNine O S (f t) D V U b
      ∃ qs q J, Trace (Nine.testNine O S V U) (steps b)
        (initial O S (f t) D, initialWord O S (f t) D) qs (q,w) ∧
        qs.length + 1 = steps b + 1 ∧
        Frozen (fun i : slots w => P i) (fun x => onWord (slots w) (f x)) l t u J ∧
        J ∈ values slots S f t ∧ α^2 * optimum slots S f t / 9 ≤ J := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨V,U,hV,hU,d,hj⟩ := Nine.fisher_ninth (S := spaces P) (f := f) (fun i =>
      portSpace_traceless _)
    ht hp hf O hm
  let ask := Nine.testNine O (spaces P) V U
  let start := (initial O (spaces P) (f t) D,initialWord O (spaces P) (f t) D)
  obtain ⟨qs,hr,hq⟩ := schedule_calls ask (steps b) start
  exact ⟨V,U,hV,hU,qs,(search ask (steps b) start).1,d.earned,hr,
    congrArg (·+1) hq,design_frozen ha ho ht hp d,hj⟩

end QuantumLearning.RepeatedReadout
end

end Papers.quantum_learning_and_measurement
