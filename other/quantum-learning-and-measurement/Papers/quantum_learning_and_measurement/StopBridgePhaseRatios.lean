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

public import Papers.quantum_learning_and_measurement.StopBridgePhaseLaboratory

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
/-- `gain` is given by `sSup (continuing F) / sSup (predeclared F)`. -/
def gain (F : Set (List ℕ)) := sSup (continuing F) / sSup (predeclared F)
/-- `permutations` is given by `{l : List ℕ | (l : Multiset ℕ) = B}`. -/
def permutations (B : Multiset ℕ) := {l : List ℕ | (l : Multiset ℕ) = B}

theorem gain_tree (t : Tree) : gain t.allowed = t.ratio := by
  rw [gain,(stopped t).csSup_eq,(declared t).csSup_eq]
  rfl

theorem stock_eq (h : Stock B t) : permutations B = t.allowed :=
  Set.ext fun l => (h l).symm

/-- `inventory` is given by `{x | ∃ B : Multiset ℕ, B.sum = m ∧ Positive B ∧ gain (permutations B)
= x}`. -/
def inventory (m : ℕ) :=
  {x | ∃ B : Multiset ℕ, B.sum = m ∧ Positive B ∧ gain (permutations B) = x}

/-- `varying` is given by `{x | ∃ F : Set (List ℕ), Family m F ∧ gain F = x}`. -/
def varying (m : ℕ) :=
  {x | ∃ F : Set (List ℕ), Family m F ∧ gain F = x}

theorem fixed_ratios (m : ℕ) : inventory m = fixedRatios m := by
  ext x
  constructor
  · rintro ⟨B,hb,hp,rfl⟩
    obtain ⟨t,ht⟩ := hp.tree
    exact ⟨B,t,hb,ht,by rw [stock_eq ht,gain_tree]⟩
  rintro ⟨B,t,hb,ht,rfl⟩
  exact ⟨B,hb,ht.positive,by rw [stock_eq ht,gain_tree]⟩

theorem all_ratios (m : ℕ) : varying m = allRatios m := by
  ext x
  constructor
  · rintro ⟨F,hf,rfl⟩
    obtain ⟨t,rfl⟩ := hf.realized
    exact ⟨t,hf.total,(gain_tree t).symm⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨_,Tree.family ht,gain_tree t⟩

theorem maxima (m : ℕ) :
    IsGreatest (inventory m) (rho m) ∧ IsGreatest (varying m) (rhoAll m) := by
  rw [fixed_ratios,all_ratios]
  exact ⟨fixed_max m,all_max m⟩

end QuantumLearning.StopBridge.Prices.Labs
end

end Papers.quantum_learning_and_measurement
