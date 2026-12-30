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

public import Papers.quantum_learning_and_measurement.LearnBridgeTensors
public import Mathlib.Data.Set.Monotone

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A chain coloring for short decreasing subsequences

Positions are labelled by a longest preceding decreasing sequence.
The labels split a word into weakly increasing subwords.  A discrete
convex function for each label will single out the word in a polynomial
test of the block support.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] {t l : ℕ}

/-- `letter` is given by `(Fintype.equivFin D a).val`. -/
def letter (a : D) : ℕ := (Fintype.equivFin D a).val

theorem letter_inj : Function.Injective (letter : D → ℕ) :=
  fun _ _ h => (Fintype.equivFin D).injective (Fin.ext h)

/-- `Bad` is given by `∃ u : Finset (Fin t), u.card = q ∧ StrictAntiOn (letter ∘ w) (u : Set (Fin
t))`. -/
def Bad (q : ℕ) (w : Fin t → D) : Prop :=
  ∃ u : Finset (Fin t), u.card = q ∧ StrictAntiOn (letter ∘ w) (u : Set (Fin t))

/-- `Sorted` is given by `∀ i j, i < j → b i = b j → letter (w i) ≤ letter (w j)`. -/
def Sorted (w : Fin t → D) (b : Fin t → Fin l) : Prop :=
  ∀ i j, i < j → b i = b j → letter (w i) ≤ letter (w j)

theorem color {w : Fin t → D} (hg : ¬Bad (l + 1) w) :
    ∃ b : Fin t → Fin l, Sorted w b := by
  classical
  let C := fun (i : Fin t) => univ.filter fun u : Finset (Fin t) =>
    StrictAntiOn (letter ∘ w) (u : Set (Fin t)) ∧
    (∀ j ∈ u, j < i ∧ letter (w i) < letter (w j))
  have ne (i : Fin t) : (C i).Nonempty :=
    ⟨∅, by simp [C, StrictAntiOn]⟩
  choose s hs hm using fun i => exists_max_image (C i) Finset.card (ne i)
  have here (i : Fin t) := (mem_filter.mp (hs i)).2
  have hn (i : Fin t) : i ∉ s i := fun hi => lt_irrefl _ ((here i).2 i hi).1
  have ha (i : Fin t) : StrictAntiOn (letter ∘ w) (↑(insert i (s i)) : Set (Fin t)) := by
    rw [coe_insert, strictAntiOn_insert_iff_of_forall_le (fun j hj => ((here i).2 j hj).1.le)]
    exact ⟨fun j hj _ => ((here i).2 j hj).2, (here i).1⟩
  have small (i : Fin t) : (s i).card < l := by
    by_contra! h
    obtain ⟨u, hu, hcard⟩ := exists_subset_card_eq
      (show l + 1 ≤ (insert i (s i)).card by rw [card_insert_of_notMem (hn i)]; omega)
    exact hg ⟨u, hcard, (ha i).mono (coe_subset.mpr hu)⟩
  refine ⟨fun i => ⟨(s i).card, small i⟩, ?_⟩
  intro i j hij he
  by_contra! h
  have hin : insert i (s i) ∈ C j := by
    refine mem_filter.mpr ⟨mem_univ _, ha i, ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨hij, h⟩
    · exact ⟨((here i).2 k hk).1.trans hij, h.trans ((here i).2 k hk).2⟩
  have hle := hm j _ hin
  rw [card_insert_of_notMem (hn i)] at hle
  have he' : (s i).card = (s j).card := congrArg Fin.val he
  omega

/-- `slope` is given by `2 * (univ.filter (fun i => b i = r ∧ letter (w i) ≤ a)).sup (fun i =>
i.val + 1)`. -/
def slope (w : Fin t → D) (b : Fin t → Fin l) (r : Fin l) (a : ℕ) :=
  2 * (univ.filter (fun i => b i = r ∧ letter (w i) ≤ a)).sup (fun i => i.val + 1)

/-- `height` is given by `∑ x ∈ range a, slope w b r x`. -/
def height (w : Fin t → D) (b : Fin t → Fin l) (r : Fin l) (a : ℕ) : ℕ :=
  ∑ x ∈ range a, slope w b r x

/-- `weight` is given by `2 * i.val + 1`. -/
def weight (i : Fin t) := 2 * i.val + 1

theorem slope_low {w : Fin t → D} {b : Fin t → Fin l} (hb : Sorted w b)
    (i : Fin t) {a : ℕ} (ha : a < letter (w i)) :
    slope w b (b i) a < weight i := by
  have le : (univ.filter (fun j => b j = b i ∧ letter (w j) ≤ a)).sup
      (fun j => j.val + 1) ≤ i.val := by
    refine Finset.sup_le_iff.mpr fun j hj => ?_
    obtain ⟨he, hj'⟩ := (mem_filter.mp hj).2
    have hji : j < i := by
      by_contra! h
      rcases h.eq_or_lt with rfl | h
      · exact ha.not_ge hj'
      · exact ha.not_ge ((hb _ _ h he.symm).trans hj')
    exact hji
  unfold slope weight
  omega

theorem slope_high {w : Fin t → D} (b : Fin t → Fin l)
    (i : Fin t) {a : ℕ} (ha : letter (w i) ≤ a) :
    weight i < slope w b (b i) a := by
  have le := Finset.le_sup (f := fun j : Fin t => j.val + 1)
    (s := univ.filter (fun j => b j = b i ∧ letter (w j) ≤ a))
    (b := i) (mem_filter.mpr ⟨mem_univ _, rfl, ha⟩)
  unfold slope weight
  omega


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
