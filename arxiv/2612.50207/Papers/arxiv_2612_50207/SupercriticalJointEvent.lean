/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # A simultaneous spectral event for the two centering conventions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private theorem union_tendsto_zero {P : ∀ n, Measure (Ω n)} {A B : ∀ n, Set (Ω n)}
    (hA : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ P n (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P n (A n ∪ B n)) atTop (𝓝 0) := by
  have h := hA.add hB
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun n ↦ measure_union_le (A n) (B n))

/-- Both centering conventions satisfy all three spectral bounds on a common event
whose probability tends to one under a probability law. The same gap threshold is used
for both and no independence between them is required. -/
theorem supercritical_joint_spectral_event (P : ∀ n, Measure (Ω n))
    (κ : Bool → ∀ n, Ω n → ℝ × ℝ) {m : ℝ}
    (hκ : ∀ c, TendsToZeroInProbability P (fun n ω ↦ (κ c n ω).1) ∧
      ∀ s < m, Tendsto (fun n ↦ P n {ω | (κ c n ω).2 < s}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ P n {ω | (κ c n ω).2 - (κ c n ω).1 < s}) atTop (𝓝 0))
    {ε s : ℝ} (hε : 0 < ε) (hs : s < m) :
    Tendsto (fun n ↦ P n {ω | ∀ c : Bool, |(κ c n ω).1| < ε ∧
      s ≤ (κ c n ω).2 ∧ s ≤ (κ c n ω).2 - (κ c n ω).1}ᶜ) atTop (𝓝 0) := by
  let A c n := {ω : Ω n | ε ≤ |(κ c n ω).1|}
  let B c n := {ω : Ω n | (κ c n ω).2 < s}
  let C c n := {ω : Ω n | (κ c n ω).2 - (κ c n ω).1 < s}
  let bad c n := A c n ∪ (B c n ∪ C c n)
  have hbad (c : Bool) : Tendsto (fun n ↦ P n (bad c n)) atTop (𝓝 0) :=
    union_tendsto_zero (A := A c) (B := fun n ↦ B c n ∪ C c n) ((hκ c).1 ε hε)
      (union_tendsto_zero (A := B c) (B := C c) ((hκ c).2 s hs).1 ((hκ c).2 s hs).2)
  apply (union_tendsto_zero (A := bad false) (B := bad true) (hbad false) (hbad true)).congr
  intro n
  congr 1
  ext ω
  simp only [bad, A, B, C, mem_union, mem_ofPred_eq, mem_compl_iff, Bool.forall_bool,
    not_and_or, not_lt, not_le]

end Papers.arxiv_2612_50207
