/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Asgharzadeh, Elham Mahdavi,
   "Eggert's formula", arXiv:2612.28571 (v1), https://arxiv.org/abs/2612.28571. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_28571.Step
public import Papers.arxiv_2612_28571.GenericElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The induction on `dim A`

This file assembles the proof of Theorem 1.1 for an ideal `A` of a finite-dimensional commutative
`K`-algebra `R = K + A` whose elements are nilpotent ("simultaneously over all fields of
characteristic `p`", as in the paper).

* `exists_reduction`: base change to `L = K(t_1, …, t_n)` (`n = dim A`), pass to the generic
  element `u` and the derivations `D_x` (`exists_admissible_of_span`), and apply the reduction step
  `exists_step` over `L`: the image `N'` of `A ⊗ L` in a quotient of `L ⊗ R` has smaller dimension,
  and the bound for `N'` implies the bound for `A`.
* `bound_of_ih` / `bound_core`: the strong induction on `n`.
* `theorem_1_1_ideal`: Theorem 1.1 for `A`.
-/

public section

namespace Papers.arxiv_2612_28571

open Module Submodule TensorProduct

/-- The rational function field `K(t_1, …, t_n)`. -/
abbrev genField (K : Type*) [Field K] (n : ℕ) : Type _ :=
  FractionRing (MvPolynomial (Fin n) K)

section Helpers

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- A subspace of positive dimension forces the ambient ring to be nontrivial. -/
theorem nontrivial_of_finrank_pos {V : Submodule K R} (h : 0 < finrank K V) : Nontrivial R := by
  have := Module.nontrivial_of_finrank_pos h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact nontrivial_of_ne (x : R) 0 (by rwa [ne_eq, ZeroMemClass.coe_eq_zero])

/-- A basis of `V` spans `V` inside `R`. -/
theorem span_range_finBasis (V : Submodule K R) [FiniteDimensional K V] :
    span K (Set.range (V.subtype ∘ Module.finBasis K V)) = V := by
  rw [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]

/-- `R = K + B` passes to quotients. -/
theorem exists_sub_algebraMap_mem_map {B : Ideal R}
    (hB : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ B) (J : Ideal R) (q : R ⧸ J) :
    ∃ c : K, q - algebraMap K (R ⧸ J) c ∈ B.map (Ideal.Quotient.mk J) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨c, hc⟩ := hB r
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← map_sub]
  exact Ideal.mem_map_of_mem _ hc

omit [Algebra K R] in
/-- Nil ideals map to nil ideals in quotients. -/
theorem isNilpotent_of_mem_map {B : Ideal R} (hB : ∀ b ∈ B, IsNilpotent b) (J : Ideal R)
    {q : R ⧸ J} (hq : q ∈ B.map (Ideal.Quotient.mk J)) : IsNilpotent q := by
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hq
  obtain ⟨n, hn⟩ := hB x hx
  exact ⟨n, by rw [← map_pow, hn, map_zero]⟩

end Helpers

section Reduction

variable (p : ℕ) [hp : Fact p.Prime]
variable {K R : Type*} [Field K] [CharP K p] [CommRing R] [Algebra K R] [FiniteDimensional K R]

omit [CharP K p] [FiniteDimensional K R] in
theorem frobSpan_le_ideal (A : Ideal R) :
    frobSpan p (A.restrictScalars K) ≤ A.restrictScalars K :=
  (frobSpan_le_iff p).mpr fun _ ha => A.pow_mem_of_mem ha p hp.out.pos

/-- **The reduction step over `K(t)`.** If `e` spans `A` and `L = Frac K[t_σ]`, there is an ideal
`J` of `L ⊗[K] R` such that the image `N'` of `A ⊗ L` in `(L ⊗[K] R)/J` has
`dim_L N' < dim_K A`, and `p dim F(N') ≤ dim N'` implies `p dim F(A) ≤ dim A`. -/
theorem exists_reduction {σ : Type*} [Finite σ] {L : Type*} [Field L] [Algebra K L]
    [Algebra (MvPolynomial σ K) L] [IsScalarTower K (MvPolynomial σ K) L]
    [IsFractionRing (MvPolynomial σ K) L] (A : Ideal R) (e : σ → R)
    (he : span K (Set.range e) = A.restrictScalars K)
    (hR : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ A) (hA : ∀ a ∈ A, IsNilpotent a)
    (hn : 0 < finrank K (A.restrictScalars K)) :
    ∃ J : Ideal (L ⊗[K] R),
      finrank L (((bcIdeal K L A).map (Ideal.Quotient.mk J)).restrictScalars L) <
          finrank K (A.restrictScalars K) ∧
        (p * finrank L (frobSpan p (((bcIdeal K L A).map (Ideal.Quotient.mk J)).restrictScalars L))
            ≤ finrank L (((bcIdeal K L A).map (Ideal.Quotient.mk J)).restrictScalars L) →
          p * finrank K (frobSpan p (A.restrictScalars K)) ≤ finrank K (A.restrictScalars K)) := by
  have hn' : 0 < finrank L ((bcIdeal K L A).restrictScalars L) := by rwa [finrank_bcIdeal]
  have := nontrivial_of_finrank_pos hn
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  have := nontrivial_of_finrank_pos hn'
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP (L ⊗[K] R) p :=
    charP_of_injective_algebraMap (algebraMap L (L ⊗[K] R)).injective p
  obtain ⟨u, hu, hD⟩ := exists_admissible_of_span (L := L) p A e he
  obtain ⟨J, hlt, himp⟩ := exists_step L (k₀ := K) p (bcIdeal K L A)
    (exists_sub_algebraMap_mem_bcIdeal L hR) hu (isNilpotent_of_mem_bcIdeal L hA hu) hn' hD
  rw [finrank_bcIdeal] at hlt himp
  exact ⟨J, hlt, fun h => (Nat.mul_le_mul_left p (finrank_frobSpan_le_bcIdeal L p A)).trans
    (himp h)⟩

universe u v

/-- The induction step: the bound for `A` follows from the bound for all ideals of smaller
dimension over all fields of characteristic `p` (in the universe of `K(t)`). -/
theorem bound_of_ih {K : Type u} {R : Type v} [Field K] [CharP K p] [CommRing R] [Algebra K R]
    [FiniteDimensional K R] (A : Ideal R) (hR : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ A)
    (hA : ∀ a ∈ A, IsNilpotent a)
    (ih : ∀ m < finrank K (A.restrictScalars K), ∀ (K' : Type u) [Field K'] [CharP K' p]
      (Q : Type (max u v)) [CommRing Q] [Algebra K' Q] [FiniteDimensional K' Q] (B : Ideal Q),
      (∀ q : Q, ∃ c : K', q - algebraMap K' Q c ∈ B) → (∀ b ∈ B, IsNilpotent b) →
        finrank K' (B.restrictScalars K') = m →
          p * finrank K' (frobSpan p (B.restrictScalars K')) ≤ m) :
    p * finrank K (frobSpan p (A.restrictScalars K)) ≤ finrank K (A.restrictScalars K) := by
  rcases Nat.eq_zero_or_pos (finrank K (A.restrictScalars K)) with h0 | hpos
  · have h := Submodule.finrank_mono (frobSpan_le_ideal (K := K) p A)
    rw [h0] at h ⊢
    rw [Nat.le_zero.mp h, mul_zero]
  · have : CharP (genField K (finrank K (A.restrictScalars K))) p :=
      charP_of_injective_algebraMap (algebraMap K _).injective p
    obtain ⟨J, hlt, himp⟩ := exists_reduction p (L := genField K (finrank K (A.restrictScalars K)))
      A _ (span_range_finBasis (A.restrictScalars K)) hR hA hpos
    exact himp (ih _ hlt _ _ _ (exists_sub_algebraMap_mem_map
      (exists_sub_algebraMap_mem_bcIdeal _ hR) J) (fun _ hq => isNilpotent_of_mem_map
        (fun _ hx => isNilpotent_of_mem_bcIdeal _ hA hx) J hq) rfl)

/-- Theorem 1.1 for ideals `A` of algebras `R = K + A` with `R` in the universe of `K(t)`, proved
by strong induction on `n = dim A` simultaneously over all fields of characteristic `p`. -/
theorem bound_core (n : ℕ) : ∀ (K : Type u) [Field K] [CharP K p] (R : Type (max u v))
    [CommRing R] [Algebra K R] [FiniteDimensional K R] (A : Ideal R),
    (∀ r : R, ∃ c : K, r - algebraMap K R c ∈ A) → (∀ a ∈ A, IsNilpotent a) →
      finrank K (A.restrictScalars K) = n →
        p * finrank K (frobSpan p (A.restrictScalars K)) ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K _ _ R _ _ _ A hR hA hn
    subst hn
    exact bound_of_ih p A hR hA ih

/-- **Theorem 1.1 (ideal form).** Let `R` be a finite-dimensional commutative algebra over a field
`K` of characteristic `p` with `R = K + A` for an ideal `A` all of whose elements are nilpotent.
Then `dim_K A ≥ p · dim_K F(A)`, where `F(A) = span_K {aᵖ : a ∈ A}`. -/
theorem theorem_1_1_ideal {K : Type u} {R : Type v} [Field K] [CharP K p] [CommRing R]
    [Algebra K R] [FiniteDimensional K R] (A : Ideal R)
    (hR : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ A) (hA : ∀ a ∈ A, IsNilpotent a) :
    p * finrank K (frobSpan p (A.restrictScalars K)) ≤ finrank K (A.restrictScalars K) :=
  bound_of_ih p A hR hA fun m _ => bound_core.{u, v} p m

end Reduction

end Papers.arxiv_2612_28571
