module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Main
public import Mathlib.Data.ZMod.Basic

/-!
# Sharpness: the rotational tournament

The example of Section 1 of `arXiv:2612.09406v1`: on the residues modulo `2d + 1` draw arcs from
`x` to `x + 1, ..., x + d`. This is a tournament, regular of outdegree `d`, and its longest path
has exactly `2d` arcs, so the bound of Theorem 1.1 is sharp.

* `rot d`: the rotational tournament on `ZMod (2d + 1)`.
* `rot_isOriented`, `rot_adj_or_adj`, `rot_outDegree`: it is an oriented graph, a tournament,
  and regular of outdegree `d`.
* `rot_length_le`, `rot_not_long`: no path has more than `2d + 1` vertices, so there is no path
  of length `2d + 1`.
* `rot_hypotheses`, `rot_exists_path`: non-vacuity: the hypotheses of `thomasse` hold for every
  `d ≥ 1`, and the conclusion is attained with equality.
-/

public section

namespace Papers.arxiv_2612_09406

private instance rot_neZero (d : ℕ) : NeZero (2 * d + 1) := ⟨by omega⟩

private lemma rot_diff_ne_zero {d : ℕ} {x y : ZMod (2 * d + 1)}
    (hxy : x ≠ y) : y - x ≠ 0 := by
  intro h
  apply hxy
  have hz := congrArg (fun z : ZMod (2 * d + 1) => z + x) h
  simpa [sub_add_cancel] using hz.symm

private lemma rot_neg_val {d : ℕ} {x y : ZMod (2 * d + 1)}
    (h : y - x ≠ 0) :
    (x - y).val = (2 * d + 1) - (y - x).val := by
  rw [show x - y = -(y - x) by ring, ZMod.neg_val]
  simp only [h, ↓reduceIte]

/-- The rotational tournament on `ZMod (2d + 1)`: an arc `x → y` iff `y - x ∈ {1, ..., d}`. -/
@[expose] def rot (d : ℕ) : Digraph (ZMod (2 * d + 1)) where
  Adj x y := 1 ≤ (y - x).val ∧ (y - x).val ≤ d

theorem rot_isOriented (d : ℕ) : (rot d).IsOriented := by
  intro x y hxy hyx
  change 1 ≤ (y - x).val ∧ (y - x).val ≤ d at hxy
  change 1 ≤ (x - y).val ∧ (x - y).val ≤ d at hyx
  have hne : y - x ≠ 0 := by
    intro h
    have hz : (y - x).val = 0 := by rw [h]; simp
    omega
  have hneg := rot_neg_val hne
  omega

theorem rot_adj_or_adj (d : ℕ) {x y : ZMod (2 * d + 1)} (hxy : x ≠ y) :
    (rot d).Adj x y ∨ (rot d).Adj y x := by
  have hne : y - x ≠ 0 := rot_diff_ne_zero hxy
  have hvalne : (y - x).val ≠ 0 := by
    intro hv
    exact hne ((ZMod.val_eq_zero (y - x)).mp hv)
  have hlt : (y - x).val < 2 * d + 1 := (y - x).val_lt
  by_cases ha : (y - x).val ≤ d
  · left
    change 1 ≤ (y - x).val ∧ (y - x).val ≤ d
    have hpos : 1 ≤ (y - x).val := by omega
    exact ⟨hpos, ha⟩
  · right
    change 1 ≤ (x - y).val ∧ (x - y).val ≤ d
    rw [rot_neg_val hne]
    omega

theorem rot_outDegree (d : ℕ) (x : ZMod (2 * d + 1)) : (rot d).outDegree x = d := by
  classical
  rw [(rot d).outDegree_eq_card_filter]
  have hcount :
      (Finset.univ.filter ((rot d).Adj x)).card = (Finset.Icc 1 d).card := by
    refine Finset.card_bij (fun y _ => (y - x).val) ?_ ?_ ?_
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      change 1 ≤ (y - x).val ∧ (y - x).val ≤ d at hy'
      exact Finset.mem_Icc.mpr hy'
    · intro y₁ _ y₂ _ heq
      have hdiff : y₁ - x = y₂ - x := by
        calc
          y₁ - x = ((y₁ - x).val : ZMod (2 * d + 1)) :=
            (ZMod.natCast_zmod_val (y₁ - x)).symm
          _ = ((y₂ - x).val : ZMod (2 * d + 1)) := by rw [heq]
          _ = y₂ - x := ZMod.natCast_zmod_val (y₂ - x)
      have hz := congrArg (fun z : ZMod (2 * d + 1) => z + x) hdiff
      simpa [sub_add_cancel] using hz
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hklt : k < 2 * d + 1 := by omega
      have hsub :
          x + (k : ZMod (2 * d + 1)) - x = (k : ZMod (2 * d + 1)) := by
        ring
      refine ⟨x + (k : ZMod (2 * d + 1)), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change
          1 ≤ (x + (k : ZMod (2 * d + 1)) - x).val ∧
            (x + (k : ZMod (2 * d + 1)) - x).val ≤ d
        rw [hsub, ZMod.val_cast_of_lt hklt]
        exact hk'
      · rw [hsub, ZMod.val_cast_of_lt hklt]
  rw [hcount, Nat.card_Icc]
  omega

theorem rot_length_le (d : ℕ) {P : List (ZMod (2 * d + 1))} (hP : (rot d).IsDirectedPath P) :
    P.length ≤ 2 * d + 1 := by
  have hlen := List.Nodup.length_le_card hP.2.1
  simpa [ZMod.card] using hlen

/-- Sharpness: the rotational tournament has no directed path of length `2d + 1`. -/
theorem rot_not_long (d : ℕ) :
    ¬ ∃ P : List (ZMod (2 * d + 1)), (rot d).IsDirectedPath P ∧ 2 * d + 2 ≤ P.length := by
  rintro ⟨P, hP, hlong⟩
  have hle := rot_length_le d hP
  omega

/-- Non-vacuity: for every `d ≥ 1` the hypotheses of `thomasse` are satisfiable. -/
theorem rot_hypotheses (d : ℕ) :
    (rot d).IsOriented ∧ ∀ v, d ≤ (rot d).outDegree v := by
  refine ⟨rot_isOriented d, ?_⟩
  intro v
  rw [rot_outDegree]

/-- The conclusion of `thomasse` on the rotational tournament: a path of length exactly `2d`
exists and none is longer. -/
theorem rot_exists_path {d : ℕ} (hd : 0 < d) :
    ∃ P : List (ZMod (2 * d + 1)), (rot d).IsDirectedPath P ∧ P.length = 2 * d + 1 := by
  obtain ⟨P, hP, hlong⟩ :=
    thomasse (rot d) (rot_isOriented d) hd (fun v => by
      rw [rot_outDegree])
  refine ⟨P, hP, ?_⟩
  have hle := rot_length_le d hP
  omega

end Papers.arxiv_2612_09406
