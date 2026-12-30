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

public import Papers.quantum_learning_and_measurement.PulseCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reduction to one register direction per pulse

Expand each projection in an orthonormal basis. The order within a block
does not affect the transfer or reference cost.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Submodule InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Abbreviation for `List (Pole × {v : E // ‖v‖ = 1})`. -/
abbrev SimpleTrain (E : Type*) [NormedAddCommGroup E] :=
  List (Pole × {v : E // ‖v‖ = 1})

/-- `expand` is given by `l.map fun y => (y.1, ℂ ∙ y.2.val)`. -/
def expand (l : SimpleTrain E) : Train E :=
  l.map fun y => (y.1, ℂ ∙ y.2.val)

lemma expand_cons (a : Pole) (v : {v : E // ‖v‖ = 1}) (l : SimpleTrain E) :
    expand ((a, v) :: l) = (a, ℂ ∙ v.val) :: expand l := rfl

variable [FiniteDimensional ℂ E]

lemma run_append (p q : Train E) (z : ℂ) (x : E) :
    run (p ++ q) z x = run p z (run q z x) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    obtain ⟨a, K⟩ := b
    rw [List.cons_append, run, run, ih]

lemma energy_append (p q : Train E) (x : E) :
    energy (p ++ q) x = energy p x + energy q x := by
  induction p with
  | nil => simp [energy]
  | cons b p ih =>
    obtain ⟨a, K⟩ := b
    rw [List.cons_append, energy_cons, energy_cons, ih, add_assoc]

variable {ι : Type*} [DecidableEq ι] {v : ι → E}

/-- `block` is given by `l.map fun i => (a, ⟨v i, hv.norm_eq_one i⟩)`. -/
def block (a : Pole) (hv : Orthonormal ℂ v) (l : List ι) : SimpleTrain E :=
  l.map fun i => (a, ⟨v i, hv.norm_eq_one i⟩)

lemma run_block (a : Pole) (hv : Orthonormal ℂ v) (l : List ι) (hl : l.Nodup)
    (z : ℂ) (x : E) :
    run (expand (block a hv l)) z x =
      x + (allpass a z - 1) • ∑ i ∈ l.toFinset, ⟪v i, x⟫_ℂ • v i := by
  induction l with
  | nil => simp [block, expand, run]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa using hi
    have he : ⟪v i, ∑ j ∈ l.toFinset, ⟪v j, x⟫_ℂ • v j⟫_ℂ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [inner_smul_right, hv.inner_eq_zero (by rintro rfl; contradiction), mul_zero]
    change gate (ℂ ∙ v i) (allpass a z) (run (expand (block a hv l)) z x) = _
    rw [ih ht, gate, starProjection_unit_singleton ℂ (hv.norm_eq_one i), inner_add_right,
      inner_smul_right, he, mul_zero, add_zero, List.toFinset_cons, Finset.sum_insert hn, smul_add]
    abel

lemma energy_block (a : Pole) (hv : Orthonormal ℂ v) (l : List ι) (hl : l.Nodup)
    (x : E) :
    energy (expand (block a hv l)) x =
      2 * a.val.im * ∑ i ∈ l.toFinset, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  induction l with
  | nil => simp [block, expand, energy]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa using hi
    change energy ((a, ℂ ∙ v i) :: expand (block a hv l)) x = _
    rw [energy_cons, ih ht, starProjection_unit_singleton ℂ (hv.norm_eq_one i),
      norm_smul, hv.norm_eq_one, mul_one, List.toFinset_cons, Finset.sum_insert hn, mul_add]

theorem simple_gate (a : Pole) (K : Submodule ℂ E) :
    ∃ l : SimpleTrain E,
      (∀ z x, run (expand l) z x = gate K (allpass a z) x) ∧
      (∀ x, energy (expand l) x = 2 * a.val.im * ‖K.starProjection x‖ ^ 2) := by
  classical
  let e := stdOrthonormalBasis ℂ K
  let w := fun i => (e i : E)
  have hw : Orthonormal ℂ w := ⟨fun i => e.orthonormal.norm_eq_one i,
    fun _ _ hij => e.orthonormal.inner_eq_zero hij⟩
  refine ⟨block a hw Finset.univ.toList, ?_, ?_⟩
  · intro z x
    rw [run_block a hw _ (Finset.nodup_toList _), Finset.toList_toFinset,
      gate, e.starProjection_eq_sum_rankOne]
    simp [w, rankOne_apply]
  · intro x
    rw [energy_block a hw _ (Finset.nodup_toList _), Finset.toList_toFinset]
    have h := e.sum_sq_norm_inner_right (K.orthogonalProjectionOnto x)
    simp only [inner_orthogonalProjectionOnto_eq_of_mem_left] at h
    exact congrArg (fun r => 2 * a.val.im * r) h

theorem simple_train (p : Train E) :
    ∃ l : SimpleTrain E, (∀ z x, run (expand l) z x = run p z x) ∧
      (∀ x, energy (expand l) x = energy p x) := by
  induction p with
  | nil => exact ⟨[], fun _ _ => rfl, fun _ => rfl⟩
  | cons b p ih =>
    obtain ⟨a, K⟩ := b
    obtain ⟨l, h₁, h₂⟩ := simple_gate a K
    obtain ⟨r, h₃, h₄⟩ := ih
    have he : expand (l ++ r) = expand l ++ expand r := List.map_append
    refine ⟨l ++ r, fun z x => ?_, fun x => ?_⟩
    · rw [he, run_append, h₁, h₃, run]
    · rw [he, energy_append, h₂, h₄, energy_cons]

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
