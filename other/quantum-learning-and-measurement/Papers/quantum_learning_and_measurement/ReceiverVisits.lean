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

public import Papers.quantum_learning_and_measurement.ReceiverFiveBest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Marking a branch of positive probability in the adaptive experiment
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- A specified finite sequence of reads has strictly positive probability
at the operating point. Every sign is balanced there. An unused suffix is
permitted after the last read. -/
inductive Visits : List Panel → (Direction → ℝ → ℝ) → ℝ → List (List Panel) → Prop
  | done (ps : List Panel) (c : ℝ) : Visits ps (fun _ _ => c) (c^2) []
  | left {ps : List Panel} {f g : Direction → ℝ → ℝ} {s t p : ℝ}
      {gs : List (List Panel)} (hp : 0 < p) (hp' : p ≤ 1)
      (l : Visits ps f s gs) (r : Report ps g t) :
      Visits ps (fun d => mix p (f d) (g d)) (p*s+(1-p)*t) gs
  | right {ps : List Panel} {f g : Direction → ℝ → ℝ} {s t p : ℝ}
      {gs : List (List Panel)} (hp : 0 ≤ p) (hp' : p < 1)
      (l : Report ps f s) (r : Visits ps g t gs) :
      Visits ps (fun d => mix p (f d) (g d)) (p*s+(1-p)*t) gs
  | plus {pre ps : List Panel} {y : Direction → ℝ}
      {f g : Direction → ℝ → ℝ} {s t : ℝ} {gs : List (List Panel)}
      (hn : pre ≠ []) (h : Settings pre y)
      (l : Visits ps f s gs) (r : Report ps g t) :
      Visits (pre ++ ps) (fun d => signMean (visibility pre.length) (y d) (f d) (g d))
        ((s+t)/2) (pre::gs)
  | minus {pre ps : List Panel} {y : Direction → ℝ}
      {f g : Direction → ℝ → ℝ} {s t : ℝ} {gs : List (List Panel)}
      (hn : pre ≠ []) (h : Settings pre y)
      (l : Report ps f s) (r : Visits ps g t gs) :
      Visits (pre ++ ps) (fun d => signMean (visibility pre.length) (y d) (f d) (g d))
        ((s+t)/2) (pre::gs)

variable {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ} {gs : List (List Panel)}

theorem Visits.report (h : Visits ps f s gs) : Report ps f s := by
  induction h with
  | done => exact .done _ _
  | left h0 h1 _ r ih => exact .coin h0.le h1 ih r
  | right h0 h1 l _ ih => exact .coin h0 h1.le l ih
  | plus hn hz _ r ih => exact .read hn hz ih r
  | minus hn hz l _ ih => exact .read hn hz l ih

theorem Visits.extend (h : Visits ps f s gs) :
    ∃ us, Proper (gs++us) ∧ (gs++us).flatten = ps := by
  induction h with
  | done ps => simpa using complete_path ps
  | left _ _ _ _ ih | right _ _ _ _ ih => exact ih
  | plus hn _ _ _ ih | minus hn _ _ _ ih =>
    obtain ⟨us,hu,he⟩ := ih
    exact ⟨us,by rw [List.cons_append,Proper,List.forall_mem_cons]; exact ⟨hn,hu⟩,
      by rw [List.cons_append,List.flatten_cons,he]⟩

theorem Report.has_path (h : Report ps f s) : ∃ gs, Visits ps f s gs := by
  induction h with
  | done => exact ⟨_,.done _ _⟩
  | coin hp hp' l r il ir =>
    rcases hp.eq_or_lt with he|ht
    · obtain ⟨_,hi⟩ := ir
      exact ⟨_,.right hp (he ▸ zero_lt_one) l hi⟩
    · obtain ⟨_,hi⟩ := il
      exact ⟨_,.left ht hp' hi r⟩
  | read hn hz _ r ih _ =>
    obtain ⟨_,hi⟩ := ih
    exact ⟨_,.plus hn hz hi r⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
