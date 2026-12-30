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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiContribution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Enclosure of the total slope change for a partition
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- `acceptedAll` in enclosure of the total slope change for a partition. -/
def acceptedAll : List Limits → List (List Frame) → Bool
  | [], [] => true
  | z::zs, fs::ls => checkOne z fs && acceptedAll zs ls
  | _, _ => false

/-- `sumAll` is given by `(List.zipWith f rs zs).sum`. -/
def sumAll (f : Row → Limits → ℝ) (rs : List Row) (zs : List Limits) :=
  (List.zipWith f rs zs).sum

variable {w : Fit} {rs : List Row} {ls : List (List Frame)} {v : ℝ} {zs : List Limits}

theorem offset_bounds (hw : Window storeFit.center storedRadius w)
    (hc : acceptedAll zs ls = true)
    (h : List.Forall₂ (Envelope w) rs (grouped (experiment v ls))) :
    sumAll lo rs zs * reference^2 ≤ offset w (experiment v ls) ∧
    offset w (experiment v ls) ≤ sumAll hi rs zs * reference^2 := by
  induction ls generalizing rs zs with
  | nil =>
    cases h
    simp [sumAll,offset,experiment]
  | cons fs ls ih =>
    cases zs with
    | nil => simp [acceptedAll] at hc
    | cons z zs =>
      simp only [acceptedAll,Bool.and_eq_true] at hc
      cases h with
      | @cons r _ rs _ ha hb =>
        obtain ⟨a,b⟩ := block_gain (v:=v) hw hc.1 ha
        obtain ⟨c,d⟩ := ih hc.2 hb
        have hh : offset w (experiment v (fs::ls)) =
            gain w (series v fs) + offset w (experiment v ls) := rfl
        rw [hh,sumAll,sumAll,List.zipWith_cons_cons,List.zipWith_cons_cons,List.sum_cons,
          List.sum_cons,add_mul,add_mul]
        exact ⟨add_le_add a c,add_le_add b d⟩

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
