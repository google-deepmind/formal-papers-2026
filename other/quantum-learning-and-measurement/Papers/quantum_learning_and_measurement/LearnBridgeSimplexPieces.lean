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

public import Papers.quantum_learning_and_measurement.LearnBridgeTwoSimplexes
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Disjoint permuted copies of the ordered time simplex
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}

/-- Abbreviation for `Equiv.Perm (Fin n)`. -/
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- `reorder` is given by `MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm`. -/
def reorder (e : Perm n) : Times n ≃ᵐ Times n :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm

theorem reorder_eval (e : Perm n) (x : Times n) (i : Fin n) :
    reorder e x i = x (e i) := by
  simpa [reorder] using MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => ℝ) e.symm x (e i)

theorem reorder_preserving (e : Perm n) : MeasurePreserving (reorder e) volume volume :=
  volume_measurePreserving_piCongrLeft _ _

theorem increasing_unique {e f : Perm n} {x : Times n}
    (he : StrictMono (reorder e x)) (hf : StrictMono (reorder f x)) : e = f := by
  let g := e.trans f.symm
  have hg : StrictMono g := by
    intro i j hij
    rw [← hf.lt_iff_lt]
    simpa only [reorder_eval, g, Equiv.trans_apply, Equiv.apply_symm_apply] using he hij
  have hh : StrictMono.orderIsoOfSurjective g hg g.surjective = OrderIso.refl _ :=
    Subsingleton.elim _ _
  apply Equiv.ext
  intro i
  have hi : g i = i := congrArg (fun L : Fin n ≃o Fin n => L i) hh
  exact f.symm_apply_eq.mp hi

theorem ordered_disjoint {s : Set (Times n)} (hs : ∀ x ∈ s, StrictMono x) :
    (↑(univ : Finset (Perm n)) : Set (Perm n)).PairwiseDisjoint
      (fun e => reorder e ⁻¹' s) := by
  intro e _ f _ hne
  exact Set.disjoint_left.mpr (fun _ he hf => hne
    (increasing_unique (hs _ he) (hs _ hf)))

theorem sorted_volume {s b : Set (Times n)} (hs : ∀ x ∈ s, StrictMono x)
    (hm : MeasurableSet s) (hb : volume b ≠ ∞)
    (h : ∀ e : Perm n, reorder e ⁻¹' s ⊆ b) :
    volume.real s ≤ volume.real b / n.factorial := by
  let U := fun e : Perm n => reorder e ⁻¹' s
  have hu : (⋃ e ∈ univ, U e) ⊆ b := by
    intro x hx
    obtain ⟨e, _,he⟩ := Set.mem_iUnion₂.mp hx
    exact h e he
  have h₀ := measureReal_mono hu hb
  have he (e : Perm n) : volume.real (U e) = volume.real s := by
    unfold Measure.real U
    rw [(reorder_preserving e).measure_preimage hm.nullMeasurableSet]
  rw [measureReal_biUnion_finset (ordered_disjoint hs)
    (fun e _ => hm.preimage (reorder e).measurable)
    (fun e _ => measure_ne_top_of_subset (h e) hb)] at h₀
  change ∑ e ∈ univ, volume.real (U e) ≤ _ at h₀
  simp_rw [he] at h₀
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h₀
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h₀


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
