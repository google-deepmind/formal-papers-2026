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

public import Papers.quantum_learning_and_measurement.ListCertificate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # One fifth of the benchmark times the certified optimization factor
The selected list, the scalar in its score and the schedule of queries
are computed before a device is called. Both possible device assignments
are realized by physical circuits. -/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


open CombFactor
variable {ι Ω : Type} {P : ι → List Port} {X Y : ∀ i, Sq (P i) ℂ}
  [DecidableEq ι] [Fintype Ω] [Nonempty Ω] {α : ℝ} {m l : ℕ}
  {slots : Ω → Finset ι}

theorem scale_search (O : Scheduler slots α) (hα : 0 < α)
    (hm : ∀ w, (slots w).card ≤ m) (h : (m : ℝ) ≤ α * l)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    letI : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
    let hV : ∀ i, traceless (spaces P i) := fun i => portSpace_traceless (P i)
    ∀ F : ∀ j, Local (menu (X:=X) (Y:=Y) hV hx hy j),
      (∀ j, ∃ qs, Trace ((F j).solve O) α (depth l) 0 qs (level (F j) O (depth l)) ∧
        (0 :: qs).length = depth l + 1) ∧
      ∃ j : Fin 32,
      (∀ k, achieved hV hx hy O F (depth l) k ≤ achieved hV hx hy O F (depth l) j) ∧
      let w := word (F j) O (depth l)
      let t := mark hV hx hy O F (depth l) j
      (familyT slots (spaces P) X Y ≤ t ∧ t ≤ 1) ∧
      PhysicalFifth (fun i : slots w => P i) (onWord (slots w) X) (onWord (slots w) Y)
        (α*t) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) X) c z) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) Y) c z) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  intro hV F
  refine ⟨fun j => total ((F j).solve O) (depth l),?_⟩
  obtain ⟨j,hj⟩ := best_score hV hx hy O F (depth l)
  obtain ⟨Z,u,H,K,hc⟩ := implement_mark hV hx hy O F hα hm h j
  let w := word (F j) O (depth l)
  let t := mark hV hx hy O F (depth l) j
  have hr : Certificate (spaces (fun i : slots w => P i)) (onWord (slots w) X)
      (onWord (slots w) Y) (6*(α*t/5)) Z u H K := hc
  have hp := hr.physical (fun i => ha i) (fun i => ho i)
  unfold Physical at hp
  simp only [mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] at hp
  exact ⟨j,hj,mark_bounds hV hx hy O F hα hm h hj,hp,
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hx i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hy i)⟩

theorem broad_range (n : ℕ) (hn : n ≤ 715827882) :
    32 * (depth n + 1) ≤ 512 := by
  have h : Nat.clog 2 (1 + 6*n) ≤ 32 := by
    apply Nat.clog_le_of_le_pow
    norm_num
    omega
  have hr : rounds n ≤ 12 := by
    apply Nat.clog_le_of_le_pow
    norm_num
    omega
  unfold depth
  omega

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
