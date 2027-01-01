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

public import Papers.quantum_learning_and_measurement.ReceiverDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single fit bounds all orientations and all subsequent sublists
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Covers in A single fit bounds all orientations and all subsequent sublists. -/
inductive Covers (fit : Point) : List Panel → List ℕ → Prop
  | nil : Covers fit [] []
  | cons {ps ds p x} (h : ∀ z : Orientation, |z.rate p (residual fit)| ≤ (x:ℕ))
      (tail : Covers fit ps ds) : Covers fit (p::ps) (x::ds)

/-- `enclosed` in A single fit bounds all orientations and all subsequent sublists. -/
def enclosed (fit : Point) : List Panel → List ℕ → List Radii → Bool
  | [],[],[] => true
  | p::ps, x::ds, r::rs => r.covers fit p && decide (r.total = x) && enclosed fit ps ds rs
  | _,_,_ => false

variable {ps u v : List Panel} {ds : List ℕ} {fit : Point}

theorem enclosed_sound {rs : List Radii} (h : enclosed fit ps ds rs = true) :
    Covers fit ps ds := by
  induction ps generalizing ds rs with
  | nil =>
    cases ds <;> cases rs <;> simp only [enclosed,Bool.false_eq_true] at h
    · exact .nil
  | cons p ps ih =>
    cases ds with
    | nil => cases rs <;> simp [enclosed] at h
    | cons x xs =>
      cases rs with
      | nil => simp [enclosed] at h
      | cons r rs =>
        simp only [enclosed,Bool.and_eq_true,decide_eq_true_eq] at h
        rw [← h.1.2]
        exact .cons (fun z => z.bound h.1.1) (ih h.2)

theorem Covers.length (h : Covers fit ps ds) : ps.length = ds.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Covers.divide (h : Covers fit (u ++ v) ds) :
    ∃ x y, ds = x ++ y ∧ Covers fit u x ∧ Covers fit v y := by
  induction u generalizing ds with
  | nil => exact ⟨[],ds,rfl,.nil,h⟩
  | cons p u ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hb ht =>
      obtain ⟨x,y,rfl,hx,hy⟩ := ih ht
      exact ⟨_::x,y,rfl,.cons hb hx,hy⟩

theorem Covers.rate {n : ℕ} {p : Fin n → Panel} {x : Fin n → ℕ}
    (h : Covers fit (List.ofFn p) (List.ofFn x)) (i : Fin n) (z : Orientation) :
    |z.rate (p i) (residual fit)| ≤ x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at h
    cases h with
    | cons hb ht => exact Fin.cases (hb z) (fun j => ih ht j) i

theorem enclosed_template : enclosed protectedFit template distances protectedRadii = true := by
  decide +kernel

theorem protected_cover : Covers protectedFit template distances := enclosed_sound enclosed_template

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
