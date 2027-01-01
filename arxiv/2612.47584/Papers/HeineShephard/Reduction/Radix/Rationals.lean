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

public import Papers.HeineShephard.Reduction.Radix.Basis
public import Papers.HeineShephard.Reduction.Radix.Equations
public import Papers.HeineShephard.Reduction.Radix.FixedPoint

/-!
# Computability of the mixed areas in (6.10)

The rational codes are obtained directly from the four pairs of binary words.
The sixth signed state can have negative atoms. None of the computations
require a test for this.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open Binary MixedVolume

variable {α : Type} [Primcodable α] {u v : α → Tiles}
variable (hu : ∀ a, Primrec fun x => u x a) (hv : ∀ a, Primrec fun x => v x a)
include hu hv

open RationalPrimrec in
private theorem initial (i : Fin 6) :
    RationalPrimrec fun x => mass (u x) (v x) [] i := by
  simp only [mass, List.length_nil, pow_zero, one_smul, List.reverse_nil, state, List.foldl_nil]
  have hx := nat_cast (value_primrec.comp (Primrec.list_cons.comp (Primrec.const true) (hu 1)))
  have hy := nat_cast (value_primrec.comp (Primrec.list_cons.comp (Primrec.const true) (hv 1)))
  fin_cases i
  · exact const 1
  · exact hx
  · exact hy
  · exact hx.pow 2
  · exact hy.pow 2
  · exact ((const 2).mul ((hx.sub hy).pow 2)).sub (const 1)

open RationalPrimrec in
theorem q_exact (i : Fin 6) : Exact fun x => (q (u x) (v x) i : ℝ) :=
  Exact.cast ((initial hu hv i).sub (((const 4).mul (r_primrec hu hv)).mul
    (finite_sum fun j => (transition_primrec (hu 0) (hv 0) i j).mul (initial hu hv j))))

theorem coeff_exact (a : Digit) (i j : Fin 6) :
    Exact fun x => coeff (u x) (v x) a i j :=
  (Exact.cast (r_primrec hu hv)).mul (Exact.cast (transition_primrec (hu a) (hv a) i j))

theorem step_exact (i j : Fin 6) :
    Exact fun x => step (u x) (v x) i j :=
  Exact.sum fun a => coeff_exact hu hv a i j

theorem height_exact (i : Fin 6) :
    Exact fun x => height (u x) (v x) i :=
  Exact.solve (A := fun x => Matrix.of fun j k => 4 * step (u x) (v x) j k)
    (b := fun x j => (q (u x) (v x) j : ℝ)) (x := fun x => height (u x) (v x))
    (fun j k => Exact.four.mul (step_exact hu hv j k)) (fun _ => height_bound _ _)
    (q_exact hu hv) (fun _ => height_eq _ _) i

theorem displacement_exact (i : Fin 6) :
    Exact fun x => displacement (u x) (v x) i :=
  Exact.solve (A := fun x => Matrix.of (step (u x) (v x)))
    (b := fun x => offset (u x) (v x)) (x := fun x => displacement (u x) (v x))
    (step_exact hu hv) (fun x k => (step_bound (u x) (v x) k).trans (by norm_num))
    (fun j => Exact.sum fun a => Exact.sum fun k =>
      (coeff_exact hu hv a j k).mul ((Exact.nat a.val).mul (height_exact hu hv k)))
    (fun _ => displacement_eq _ _) i

private theorem outside_exact (a b : Digit) (i : Fin 6) :
    Exact fun x => outside a b (K (u x) (v x) i) := by
  have he := (Exact.three.mul (displacement_exact hu hv i)).add
    (((Exact.three.mul (Exact.nat b.val)).sub (Exact.four.mul (Exact.nat a.val))).mul
      (height_exact hu hv i))
  by_cases hab : a < b
  · simp only [outside, hab, ite_true]
    exact he
  by_cases hba : b < a
  · simp only [outside, hba, hab, ite_false, ite_true]
    exact he.neg
  simp only [outside, hba, hab, ite_false]
  exact Exact.zero

theorem width_exact (a : Digit) (i : Fin 6) :
    Exact fun x => breadthAt (u x) (v x) a i :=
  Exact.solve (A := fun x => Matrix.of (coeff (u x) (v x) a))
    (b := fun x => widthOffset (u x) (v x) a) (x := fun x => breadthAt (u x) (v x) a)
    (coeff_exact hu hv a) (fun x k => (coeff_bound (u x) (v x) a k).trans (by norm_num))
    (fun j => ((q_exact hu hv j).mul (Exact.nat a.val)).add (Exact.sum fun b =>
      Exact.sum fun k => (coeff_exact hu hv b j k).mul (outside_exact hu hv a b k)))
    (fun _ => width_eq _ _ a) i

private theorem ordered_exact (a b : Digit) (i j : Fin 6) :
    Exact fun x => orderedArea a b (K (u x) (v x) i) (K (u x) (v x) j) :=
  Exact.four.mul (((((Exact.nat b.val).sub (Exact.nat a.val)).mul (height_exact hu hv i)).mul
    (height_exact hu hv j)).add ((height_exact hu hv i).mul (displacement_exact hu hv j)) |>.sub
      ((height_exact hu hv j).mul (displacement_exact hu hv i)))

private theorem separated_exact (a b : Digit) (i j : Fin 6) :
    Exact fun x => separatedArea a b (K (u x) (v x) i) (K (u x) (v x) j) := by
  by_cases hab : a < b
  · simp only [separatedArea, hab, ite_true]
    exact ordered_exact hu hv a b i j
  by_cases hba : b < a
  · simp only [separatedArea, hba, hab, ite_false, ite_true]
    exact ordered_exact hu hv b a j i
  simp only [separatedArea, hba, hab, ite_false]
  exact Exact.zero

private theorem crossOffset_exact (a : Digit) (i j : Fin 6) :
    Exact fun x => crossOffset (u x) (v x) a i j :=
  ((q_exact hu hv i).mul ((displacement_exact hu hv j).add
    ((Exact.nat a.val).mul (height_exact hu hv j)))).add (Exact.sum fun b => Exact.sum fun k =>
      (coeff_exact hu hv b i k).mul (separated_exact hu hv b a k j))

theorem gram_exact (i j : Fin 6) : Exact fun x => gram (u x) (v x) i j :=
  Exact.solve (A := fun x => Matrix.of (gramMatrix (u x) (v x)))
    (b := fun x => gramOffset (u x) (v x)) (x := fun x t => gram (u x) (v x) t.1 t.2)
    (fun p t => Exact.sum fun a => (coeff_exact hu hv a p.1 t.1).mul
      ((coeff_exact hu hv a p.2 t.2).mul Exact.four))
    (fun x t => (gram_bound (u x) (v x) t).trans (by norm_num))
    (fun p => ((q_exact hu hv p.1).mul (displacement_exact hu hv p.2)).add
      (Exact.sum fun a => Exact.sum fun k =>
        (coeff_exact hu hv a p.1 k).mul (crossOffset_exact hu hv a p.2 k)))
    (fun _ => gram_eq _ _) (i, j)

theorem cross_exact (a : Digit) (i j : Fin 6) :
    Exact fun x => cross (u x) (v x) a i j :=
  ((crossOffset_exact hu hv a i j).add (Exact.sum fun k =>
    (coeff_exact hu hv a i k).mul (Exact.four.mul (gram_exact hu hv k j)))).of_eq
      fun _ => (cross_eq _ _ _ _ _).symm

omit hu hv in
/-- Lemma 6.4. Every entry of each of the four arrays (6.10) is a rational
with a primitive recursive code in the four arbitrary word pairs. -/
theorem computable_data (a : Digit) (i j : Fin 6) :
    (Exact fun x : Tiles × Tiles => height x.1 x.2 i) ∧
    (Exact fun x : Tiles × Tiles => breadthAt x.1 x.2 a i) ∧
    (Exact fun x : Tiles × Tiles => gram x.1 x.2 i j) ∧
    (Exact fun x : Tiles × Tiles => cross x.1 x.2 a i j) := by
  have h₁ (k : Digit) : Primrec fun x : Tiles × Tiles => x.1 k :=
    Primrec.fin_app.comp Primrec.fst (Primrec.const k)
  have h₂ (k : Digit) : Primrec fun x : Tiles × Tiles => x.2 k :=
    Primrec.fin_app.comp Primrec.snd (Primrec.const k)
  exact ⟨height_exact h₁ h₂ i, width_exact h₁ h₂ a i,
    gram_exact h₁ h₂ i j, cross_exact h₁ h₂ a i j⟩

end Papers.HeineShephard.Arithmetic.Radix

end
