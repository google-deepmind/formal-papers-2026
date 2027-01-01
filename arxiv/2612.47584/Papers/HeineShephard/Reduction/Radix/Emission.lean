/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Reduction.Radix.Recovery

/-! # Exact rational output for (6.13), including the dimensional lift -/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding

private theorem abs_digit (a b : Digit) :
    Exact fun _ : Tiles × Tiles => |(a.val : ℝ) - b.val| :=
  ⟨_, RationalPrimrec.const |(a.val : ℚ) - b.val|, fun _ => by simp⟩

private theorem table_exact (i j k : Label (Fin 6) Digit) :
    Exact fun x : Tiles × Tiles => (target x.1 x.2).table i j k := by
  have h (i) := (computable_data 0 i 0).1
  have g (i j) := (computable_data 0 i j).2.2.1
  have w (a i) := (computable_data a i 0).2.1
  have t (a i j) := (computable_data a i j).2.2.2
  have e : Exact fun _ : Tiles × Tiles => (4:ℝ) - 1 :=
    Exact.three.of_eq fun _ => by norm_num
  cases i <;> cases j <;> cases k <;> simp only [Diagram.table, target] <;> with_reducible first
    | exact Exact.zero
    | exact g _ _
    | exact t _ _ _
    | exact w _ _
    | exact (g _ _).mul (h _)
    | exact Exact.four.mul (g _ _)
    | exact (abs_digit _ _).mul (h _)
    | exact (abs_digit _ _).mul (Exact.four.mul (h _))
    | exact e.mul (abs_digit _ _)

/-- Every ordinary coefficient of (6.13) has a primitive recursive rational code. -/
theorem T_exact (β : MultiIndex 17 3) : Exact fun x : Tiles × Tiles => T x.1 x.2 β := by
  unfold T cubic
  apply Exact.sum
  intro p
  by_cases hp : counts p = β
  · simp only [ite_eq_left hp]
    obtain ⟨g, hg, he⟩ := table_exact (coordinates (p 0)) (coordinates (p 1)) (coordinates (p 2))
    exact ⟨_, hg.div (RationalPrimrec.const 6), fun x => by simp [he]⟩
  · simp only [ite_eq_right hp]
    exact Exact.zero

/-- Multiplication by the extra power of I and adjoining point variables
gives the same equivalence in every dimension and arity above the threshold. -/
theorem codes (b k : ℕ) :
    ∃ emit : Tiles × Tiles → ArrayCode (17+b) (3+k), Primrec emit ∧
      (∀ x, realDecode (emit x) = pad b (shifted (coordinates.symm .I) k (T x.1 x.2))) ∧
      ∀ x, Realizable (emit x) ↔ ¬ Match x.1 x.2 := by
  choose q hq he using T_exact
  let Q : Tiles × Tiles → RationalArray 17 3 := fun x β => q β x
  have hc (x : Tiles × Tiles) : realArray (Q x) = T x.1 x.2 := funext fun β => (he β x).symm
  obtain ⟨emit, hd, ht⟩ := output_program (pad_primrec
    (shifted_primrec (c := Q) hq (coordinates.symm .I) k) b)
  have hf (x) : realDecode (emit x) = pad b (shifted (coordinates.symm .I) k (T x.1 x.2)) := by
    change realArray (rationalDecode (emit x)) = _
    rw [ht, pad_cast, shifted_cast, hc]
  refine ⟨emit, hd, hf, fun x => ?_⟩
  change realDecode (emit x) ∈ _ ↔ _
  rw [hf, section_iff b k (by norm_num) _ (squarefree _ _), T_iff]

end Papers.HeineShephard.Arithmetic.Radix

end
