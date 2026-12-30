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

public import Papers.quantum_learning_and_measurement.LearnBridgeTriangleCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact subdivisions of the positive-lag triangle and corner rectangles
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {l h r₁ r₂ : ℝ}
variable {D D₁ D₂ D₃ : Set (ℝ × ℝ)}

/-- `triangle` is given by `(Set.Ico x y ×ˢ Set.Ico x y) ∩ {z : ℝ × ℝ | z.2 < z.1}`. -/
def triangle (x y : ℝ) :=
  (Set.Ico x y ×ˢ Set.Ico x y) ∩ {z : ℝ × ℝ | z.2 < z.1}

/-- `corner` is given by `Set.Ico (1-r) 1 ×ˢ Set.Ico (0:ℝ) r`. -/
def corner (r : ℝ) := Set.Ico (1-r) 1 ×ˢ Set.Ico (0:ℝ) r

theorem triangle_measurable (x y : ℝ) : MeasurableSet (triangle x y) :=
  (measurableSet_Ico.prod measurableSet_Ico).inter
    (measurableSet_lt measurable_snd measurable_fst)

theorem triangle_sub (hx : 0 ≤ x) (hy : y ≤ 1) : triangle x y ⊆ time ×ˢ time :=
  Set.inter_subset_left.trans (Set.prod_mono (Set.Ico_subset_Ico hx hy) (Set.Ico_subset_Ico hx hy))

theorem triangle_split (hF : Expansion F q M) (hf : Test time f 1) (hg : Test time g 1)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hl : l ∈ Set.Icc x y) :
    cost F f g (triangle x y) ≤ cost F f g (triangle x l) + cost F f g (triangle l y) +
      cost F f g (Set.Ico l y ×ˢ Set.Ico x l) := by
  refine cost_split hF hf hg (triangle_sub hx hy) ?_ (triangle_measurable _ _)
    (measurableSet_Ico.prod measurableSet_Ico) ?_ ?_ ?_
  · ext z
    simp only [triangle,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_union,Set.mem_prod,
      Set.mem_Ico,Set.mem_Icc] at *
    grind
  all_goals
    rw [Set.disjoint_left]
    simp only [triangle,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_Ico]
    grind

theorem corner_split (hF : Expansion F q M) (hf : Test time f 1) (hg : Test time g 1)
    (_hr : 0 ≤ r) (hr' : r ≤ 1) :
    cost F f g (corner r) ≤ cost F f g (corner (r/2)) +
      cost F f g (Set.Ico (1-r) (1-r/2) ×ˢ Set.Ico 0 r) +
      cost F f g (Set.Ico (1-r/2) 1 ×ˢ Set.Ico (r/2) r) := by
  have hs : corner r ⊆ time ×ˢ time :=
    Set.prod_mono (Set.Ico_subset_Ico (sub_nonneg.mpr hr') le_rfl)
      (Set.Ico_subset_Ico le_rfl hr')
  refine cost_split hF hf hg hs ?_ (measurableSet_Ico.prod measurableSet_Ico)
    (measurableSet_Ico.prod measurableSet_Ico) ?_ ?_ ?_
  · ext z
    simp only [corner,Set.mem_union,Set.mem_prod,Set.mem_Ico]
    grind
  all_goals
    rw [Set.disjoint_left]
    simp only [corner,Set.mem_prod,Set.mem_Ico]
    grind


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
