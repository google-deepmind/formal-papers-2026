module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.PathStatistic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Sequential uniform path colorings

Every proper coloring of a prefix has the same number of extensions to the next vertex.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators

variable {C : Type*} {n : ℕ}

/-- Restrict a coloring to the path with its last vertex removed. -/
@[expose] def pathRestrictColoring (σ : (pathGraph (n + 2)).Coloring C) :
    (pathGraph (n + 1)).Coloring C :=
  Coloring.mk (fun i ↦ σ i.castSucc) <| by
    intro _ _ h
    have he := pathGraph_adj.mp h
    exact σ.valid (pathGraph_adj.mpr he)

/-- Append a color different from the final color of the prefix. -/
@[expose] def pathAppendColoring (σ : (pathGraph (n + 1)).Coloring C)
    (c : {c : C // c ≠ σ (Fin.last n)}) : (pathGraph (n + 2)).Coloring C :=
  Coloring.mk (Fin.snoc σ c.val) <| by
    intro i j h
    cases i using Fin.lastCases with
    | cast i =>
      cases j using Fin.lastCases with
      | cast j =>
        simp only [Fin.snoc_castSucc]
        have he := pathGraph_adj.mp h
        exact σ.valid (pathGraph_adj.mpr he)
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hi : i = Fin.last n := by
          have he := pathGraph_adj.mp h
          simp only [Fin.val_last, Fin.val_castSucc] at he
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [hi]
        exact c.property.symm
    | last =>
      cases j using Fin.lastCases with
      | cast j =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hj : j = Fin.last n := by
          have he := pathGraph_adj.mp h
          simp only [Fin.val_last, Fin.val_castSucc] at he
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [hj]
        exact c.property
      | last => exact (SimpleGraph.irrefl _ h).elim

@[simp] theorem pathAppendColoring_apply_castSucc (σ : (pathGraph (n + 1)).Coloring C)
    (c : {c : C // c ≠ σ (Fin.last n)}) (i : Fin (n + 1)) :
    pathAppendColoring σ c i.castSucc = σ i := by
  change Fin.snoc (α := fun _ : Fin (n + 2) ↦ C) (fun j ↦ σ j) c.val i.castSucc = σ i
  simp only [Fin.snoc_castSucc]

@[simp] theorem pathAppendColoring_apply_last (σ : (pathGraph (n + 1)).Coloring C)
    (c : {c : C // c ≠ σ (Fin.last n)}) :
    pathAppendColoring σ c (Fin.last (n + 1)) = c.val := by
  change Fin.snoc (α := fun _ : Fin (n + 2) ↦ C) (fun j ↦ σ j) c.val (Fin.last (n + 1)) = c.val
  simp only [Fin.snoc_last]

private noncomputable def pathAppendColoringEquiv (n : ℕ) :
    (Σ σ : (pathGraph (n + 1)).Coloring C, {c : C // c ≠ σ (Fin.last n)}) ≃
      (pathGraph (n + 2)).Coloring C := by
  refine Equiv.ofBijective (fun p ↦ pathAppendColoring p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨σ, c⟩ ⟨τ, d⟩ he
    have hστ : σ = τ := by
      apply RelHom.ext
      intro i
      simpa only [pathAppendColoring_apply_castSucc] using
        congrArg (fun (ρ : (pathGraph (n + 2)).Coloring C) ↦ ρ i.castSucc) he
    subst τ
    have hcd : c = d := by
      apply Subtype.ext
      simpa only [pathAppendColoring_apply_last] using
        congrArg (fun (ρ : (pathGraph (n + 2)).Coloring C) ↦ ρ (Fin.last (n + 1))) he
    subst d
    rfl
  · intro τ
    let p := pathRestrictColoring τ
    have hlast : τ (Fin.last (n + 1)) ≠ p (Fin.last n) := by
      have h : (pathGraph (n + 2)).Adj (Fin.last n).castSucc (Fin.last (n + 1)) :=
        pathGraph_adj.mpr (Or.inl rfl)
      exact (τ.valid h).symm
    refine ⟨⟨p, ⟨τ (Fin.last (n + 1)), hlast⟩⟩, ?_⟩
    apply RelHom.ext
    intro i
    cases i using Fin.lastCases with
    | cast i => rw [pathAppendColoring_apply_castSucc]; rfl
    | last => rw [pathAppendColoring_apply_last]

variable [Fintype C]

/-- Every path has a proper coloring when at least two colors are available. -/
theorem pathColoring_nonempty (m : ℕ) (hq : 2 ≤ Fintype.card C) :
    Nonempty ((pathGraph m).Coloring C) :=
  ⟨(pathGraph m).recolorOfCardLE (by simpa using hq) (pathGraph.bicoloring m)⟩

variable [DecidableEq C]

theorem card_pathAvailableColors (c : C) :
    Fintype.card {d : C // d ≠ c} = Fintype.card C - 1 := by
  rw [Fintype.card_subtype_compl (fun d : C ↦ d = c), Fintype.card_subtype_eq]

/-- The next color is uniform among the colors different from the current terminal one,
and the proper coloring of the prefix is uniform. -/
theorem expectation_uniform_pathColoring_extend
    [Nonempty ((pathGraph (n + 1)).Coloring C)] [Nonempty ((pathGraph (n + 2)).Coloring C)]
    (f : (pathGraph (n + 2)).Coloring C → ℝ) :
    expectation (uniformOfFintype ((pathGraph (n + 2)).Coloring C)) f =
      expectation (uniformOfFintype ((pathGraph (n + 1)).Coloring C)) (fun σ ↦
        (∑ c : {c : C // c ≠ σ (Fin.last n)}, f (pathAppendColoring σ c)) /
          ((Fintype.card C - 1 : ℕ) : ℝ)) := by
  classical
  let P := (pathGraph (n + 1)).Coloring C
  let A (σ : P) := {c : C // c ≠ σ (Fin.last n)}
  let e : (Σ σ : P, A σ) ≃ (pathGraph (n + 2)).Coloring C := pathAppendColoringEquiv n
  let : Nonempty (Σ σ : P, A σ) := Nonempty.map e.symm inferInstance
  have hc : Fintype.card (Σ σ : P, A σ) = Fintype.card P * (Fintype.card C - 1) := by
    rw [Fintype.card_sigma]
    simp only [A, card_pathAvailableColors, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id]
  rw [← uniformOfFintype_map_equiv e, expectation_map_equiv]
  change expectation (uniformOfFintype (Σ σ : P, A σ)) (fun p ↦ f (pathAppendColoring p.1 p.2)) =
    expectation (uniformOfFintype P) (fun σ ↦
      (∑ c : A σ, f (pathAppendColoring σ c)) / ((Fintype.card C - 1 : ℕ) : ℝ))
  simp only [expectation, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    hc, Nat.cast_mul, ENNReal.toReal_mul, mul_inv, Fintype.sum_sigma, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro c _
  ring

end

end Papers.arxiv_2607_10119
