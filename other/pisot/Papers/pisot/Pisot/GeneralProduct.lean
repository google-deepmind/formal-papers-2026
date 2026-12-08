/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraArithmetic
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

/-! Arbitrary-degree omitted-conjugate obstruction.
No alphabet-specific definition or ternary theorem is imported. -/

namespace Papers.pisot.Pisot.GeneralAlgebra

open Polynomial
open scoped BigOperators

variable {K I : Type*} [Field K] [CharZero K] [Algebra ℚ K] [Normal ℚ K]
variable [Fintype I] [Nonempty I]

/-- A power of the expanding Pisot conjugate times fewer than d-1 conjugates
cannot be rational. Repeated conjugates are permitted in the finite family. -/
theorem power_mul_conjugateProduct_ne_rat
    (emb : K →ₐ[ℚ] ℂ) {β : K}
    (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0)
    (hdeg : Fintype.card I + 1 < (minpoly ℚ β).natDegree)
    (hcontract : ∀ x : K, aeval x (minpoly ℚ β) = 0 → x ≠ β → ‖emb x‖ < 1)
    (roots : I → K) (hroots : ∀ i, aeval (roots i) (minpoly ℚ β) = 0)
    (k : ℕ) (q : ℚ) : β ^ k * ∏ i, roots i ≠ (q : K) := by
  classical
  have hint : IsIntegral ℚ β := hβ.tower_top
  let V := (minpoly ℚ β).rootSet K
  let a : V := ⟨β, (minpoly.monic hint).mem_rootSet.mpr (minpoly.aeval ℚ β)⟩
  let b : I → V := fun i =>
    ⟨roots i, (minpoly.monic hint).mem_rootSet.mpr (hroots i)⟩
  have hcard : Fintype.card V = (minpoly ℚ β).natDegree :=
    card_rootSet_eq_natDegree (minpoly.irreducible hint).separable (Normal.splits' β)
  let used : Finset V := insert a (Finset.univ.image b)
  have hused : used.card ≤ Fintype.card I + 1 := by
    calc
      used.card ≤ (Finset.univ.image b).card + 1 := Finset.card_insert_le _ _
      _ ≤ Fintype.card I + 1 := Nat.add_le_add_right
        ((Finset.card_image_le).trans_eq (Finset.card_univ)) 1
  have hlt : used.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, hcard]
    exact lt_of_le_of_lt hused hdeg
  obtain ⟨omitted, _, homitted⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hmissβ : β ≠ (omitted : K) := by
    intro h
    apply homitted
    have : omitted = a := Subtype.ext h.symm
    simp [used, this]
  have hmissroots (i : I) : roots i ≠ (omitted : K) := by
    intro h
    apply homitted
    have he : b i = omitted := Subtype.ext h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he⟩)
  let family : I ⊕ Fin k → K := Sum.elim roots (fun _ => β)
  have hfroot (j : I ⊕ Fin k) : aeval (family j) (minpoly ℚ β) = 0 := by
    cases j with
    | inl i => exact hroots i
    | inr i => exact minpoly.aeval ℚ β
  have hfmiss (j : I ⊕ Fin k) : family j ≠ (omitted : K) := by
    cases j with
    | inl i => exact hmissroots i
    | inr i => exact hmissβ
  have hout := Papers.pisot.Pisot.Algebra.conjugateProduct_ne_rat_of_omitted emb hβ hβ0
    hcontract (aeval_eq_zero_of_mem_rootSet omitted.property)
    Finset.univ Finset.univ_nonempty family
    (fun i _ => hfroot i) (fun i _ => hfmiss i) q
  simpa [family, Fintype.prod_sum_type, mul_comm] using hout

/-- The same obstruction over the actual complex numbers. Normality is used
only in the subfield of algebraic numbers, not asserted for all of ℂ. -/
theorem complex_power_mul_conjugateProduct_ne_rat {β : ℂ}
    (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0)
    (hdeg : Fintype.card I + 1 < (minpoly ℚ β).natDegree)
    (hcontract : ∀ x : ℂ, aeval x (minpoly ℚ β) = 0 → x ≠ β → ‖x‖ < 1)
    (roots : I → ℂ) (hroots : ∀ i, aeval (roots i) (minpoly ℚ β) = 0)
    (k : ℕ) (q : ℚ) : β ^ k * ∏ i, roots i ≠ (q : ℂ) := by
  let A := algebraicClosure ℚ ℂ
  let _ : Normal ℚ A := by
    exact @IsAlgClosure.normal ℚ (algebraicClosure ℚ ℂ) _ _ _
      (algebraicClosure.isAlgClosure ℚ ℂ)
  let b : A := ⟨β, mem_algebraicClosure_iff'.mpr (hβ.tower_top (A := ℚ))⟩
  have hint : IsIntegral ℚ β := hβ.tower_top
  let z : I → A := fun i =>
    ⟨roots i, mem_algebraicClosure_iff.mpr
      ⟨minpoly ℚ β, minpoly.ne_zero hint, hroots i⟩⟩
  have hmin : minpoly ℚ β = minpoly ℚ b := minpoly.algHom_eq A.val A.val.injective b
  have hbint : IsIntegral ℤ b :=
    (isIntegral_algHom_iff (A.val.restrictScalars ℤ) A.val.injective).mp hβ
  have hb0 : b ≠ 0 := fun h => hβ0 (congrArg Subtype.val h)
  have hp (x : A) (hx : aeval x (minpoly ℚ b) = 0) :
      aeval (A.val x) (minpoly ℚ β) = 0 := by
    rw [hmin, aeval_algHom_apply, hx, map_zero]
  have hz (i : I) : aeval (z i) (minpoly ℚ b) = 0 := by
    apply A.val.injective
    calc
      A.val (aeval (z i) (minpoly ℚ b)) = aeval (A.val (z i)) (minpoly ℚ b) :=
        (aeval_algHom_apply A.val (z i) _).symm
      _ = 0 := hmin ▸ hroots i
      _ = A.val 0 := (map_zero A.val).symm
  have hres := power_mul_conjugateProduct_ne_rat A.val hbint hb0 (hmin ▸ hdeg)
    (fun x hx hn => hcontract (A.val x) (hp x hx)
      (fun he => hn (A.val.injective he))) z hz k q
  intro he
  apply hres
  apply A.val.injective
  simpa [map_mul, map_pow, map_prod, b, z] using he


end Papers.pisot.Pisot.GeneralAlgebra
