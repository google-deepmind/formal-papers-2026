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

public import Papers.quantum_learning_and_measurement.ResetBridgeMeter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A preselected list and preselected settings retain one tenth
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


theorem Surface.record (h : Surface V f A) (v : E) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Run (Meter V f) l P ∧ Declared.cost (two V f A v) l ≤ earned P v := by
  induction l with
  | nil => exact ⟨_,_,_,Run.empty,by simp [Declared.cost,empty_earned]⟩
  | cons m l ih =>
    obtain ⟨ι,_,Q,hq,he⟩ := h.setting v (hl m List.mem_cons_self)
    obtain ⟨Ω,_,P,hp,hi⟩ := ih (fun i he => hl i (List.mem_cons_of_mem _ he))
    refine ⟨_,_,_,Run.cons hq hp,?_⟩
    rw [independent_info (h.meter hq) (h.fixed (hp.tests_of_meter h.valid))]
    exact add_le_add he hi

theorem Surface.chosen (h : Surface V f A) (hl : Schedules M L)
    (hs : l ∈ L) (hp : Run (Meter V f) l P) (v : E) :
    Laboratory V f L P ∧ earned P v ≤ optimum V f L v := by
  have hr := (hp.tests_of_meter h.valid).laboratory h.valid hs
  exact ⟨hr,le_csSup ⟨_,upper h hl v⟩ ⟨_,_,_,hr,rfl⟩⟩

theorem Surface.reset_ten (h : Surface V f A) (hl : Schedules M L) (v : E) :
    ∃ l ∈ L, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Run (Meter V f) l P ∧ Laboratory V f L P ∧
      Declared.cost (two V f A v) l = best L (two V f A v) ∧
      optimum V f L v / 10 ≤ best L (two V f A v) ∧
      best L (two V f A v) ≤ earned P v ∧ earned P v ≤ optimum V f L v := by
  obtain ⟨l,hs,he⟩ := (greatest hl (two V f A v)).1
  obtain ⟨Ω,_,P,hp,hb⟩ := h.record v l (hl.positive l hs)
  obtain ⟨hr,hi⟩ := h.chosen hl hs hp v
  exact ⟨l,hs,Ω,_,P,hp,hr,he,by linarith only [(h.optimal_bound hl v).2],he.symm.trans_le hb,hi⟩

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
