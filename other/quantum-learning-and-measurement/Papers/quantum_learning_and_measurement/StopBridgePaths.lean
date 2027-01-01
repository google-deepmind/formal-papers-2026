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

public import Papers.quantum_learning_and_measurement.StopBridgeFront
public import Papers.quantum_learning_and_measurement.StopBridgeDeclared

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Declared

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (σ : I → Segment E)

/-- `price` is given by `(σ i).width v ^ 2`. -/
def price (v : E) (i : I) := (σ i).width v ^ 2

/-- Fits in the companion construction. -/
inductive Fits : List I → Layout E → Prop
  | nil : Fits [] .done
  | cons {l : List I} {T : Layout E} (i : I) {a : ℕ → Gate E}
      (ha : (σ i).Permitted a) (ht : Fits l T) :
      Fits (i :: l) (Layout.fixed (σ i).length (σ i).positive a T)

/-- `path` is given by `{z | ∃ T, Fits σ l T ∧ Design T z}`. -/
def path (l : List I) := {z | ∃ T, Fits σ l T ∧ Design T z}

theorem path_cons (i : I) (l : List I) : path σ (i :: l) = (σ i).front (path σ l) := by
  ext z
  have he := (σ i).front_iff (K := {T | Fits σ l T}) (z := z)
  refine Iff.trans ?_ he.symm
  constructor
  · rintro ⟨_,ht,hd⟩
    cases ht with
    | @cons _ T _ a ha hh => exact ⟨a,ha,T,hh,hd⟩
  · rintro ⟨a,ha,T,hh,hd⟩
    exact ⟨_,.cons i ha hh,hd⟩

theorem path_compact (l : List I) : IsCompact (path σ l) := by
  induction l with
  | nil =>
    have he : path σ [] = {z | Design .done z} := by
      ext z
      constructor
      · rintro ⟨T,ht,hd⟩
        cases ht; exact hd
      · intro hd
        exact ⟨_,.nil,hd⟩
    rw [he]
    exact Design.compact _
  | cons i l ih =>
    rw [path_cons]
    exact (σ i).front_compact ih

theorem path_best (v : E) (l : List I) :
    ∃ T, Fits σ l T ∧ T.value v = cost (price σ v) l := by
  induction l with
  | nil => exact ⟨.done,.nil,by simp [Layout.value,cost]⟩
  | cons i l ih =>
    obtain ⟨T,ht,he⟩ := ih
    refine ⟨_,.cons i ((σ i).best_permitted v) ht,?_⟩
    rw [(σ i).value_best,he]
    rfl

variable {σ}

theorem Fits.upper {T : Layout E} {l : List I} (h : Fits σ l T) (v : E) :
    T.value v ≤ cost (price σ v) l := by
  induction h with
  | nil => exact le_rfl
  | cons i ha _ ih =>
    exact ((σ i).value_le ha _ v).trans (add_le_add_right ih _)

variable (σ)

theorem path_supports (l : List I) : Supports (path σ l) (fun v => cost (price σ v) l) := by
  refine ⟨path_compact σ l,?_,?_⟩
  · rintro z ⟨T,ht,hd⟩ v
    exact (hd.bound v).trans (ht.upper v)
  · intro v
    obtain ⟨T,ht,he⟩ := path_best σ v l
    obtain ⟨z,hd,hz⟩ := Design.support T v
    exact ⟨z,⟨T,ht,hd⟩,hz.trans (congrArg Real.sqrt he)⟩

/-- Fields of `Schedules` for the companion construction: `paths`, `finite`, `inhabited`. -/
structure Schedules (I : Type) where
  /-- `Schedules.paths` has type `Set (List I)`. -/
  paths : Set (List I)
  /-- `Schedules.finite` has type `paths.Finite`. -/
  finite : paths.Finite
  /-- `Schedules.inhabited` has type `paths.Nonempty`. -/
  inhabited : paths.Nonempty

namespace Schedules
variable (S : Schedules I)

theorem maximum (v : E) :
    ∃ l ∈ S.paths, ∀ k ∈ S.paths, cost (price σ v) k ≤ cost (price σ v) l := by
  obtain ⟨l, hl⟩ := S.inhabited
  have hn : S.finite.toFinset.Nonempty := ⟨l, S.finite.mem_toFinset.mpr hl⟩
  simpa only [Set.Finite.mem_toFinset] using S.finite.toFinset.exists_max_image (cost (price σ v))
      hn

/-- `best` is given by `Classical.choose (S.maximum σ v)`. -/
def best (v : E) := Classical.choose (S.maximum σ v)
/-- `value` is given by `cost (price σ v) (S.best σ v)`. -/
def value (v : E) := cost (price σ v) (S.best σ v)
/-- `attainable` is given by `⋃ l ∈ S.paths, path σ l`. -/
def attainable := ⋃ l ∈ S.paths, path σ l

theorem best_mem (v : E) : S.best σ v ∈ S.paths := (Classical.choose_spec (S.maximum σ v)).1

theorem dominates (v : E) : ∀ l ∈ S.paths, cost (price σ v) l ≤ S.value σ v :=
  (Classical.choose_spec (S.maximum σ v)).2

theorem supports : Supports (S.attainable σ) (S.value σ) := by
  refine ⟨S.finite.isCompact_biUnion (fun l _ => path_compact σ l),?_,?_⟩
  · intro z hz v
    obtain ⟨l,hl,hd⟩ := Set.mem_iUnion₂.mp hz
    exact ((path_supports σ l).upper z hd v).trans (S.dominates σ v l hl)
  · intro v
    obtain ⟨z,hd,he⟩ := (path_supports σ (S.best σ v)).attained v
    exact ⟨z,Set.mem_iUnion₂.mpr ⟨_,S.best_mem σ v,hd⟩,he⟩

end Schedules

end Declared
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
