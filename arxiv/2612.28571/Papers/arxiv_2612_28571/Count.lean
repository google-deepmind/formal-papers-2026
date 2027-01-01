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

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Frobenius spans and the elementary count `(∗)`

Throughout, `R` is a commutative algebra over a field `K`; all subspaces are `K`-subspaces of
`R`.

* `frobSpan p V`: the span `F(V) = span_K {xᵖ : x ∈ V}`.
* `relDim X Y`: the dimension of `X / (X ∩ Y)` (the paper's `dim (X/Y)` when `Y ⊆ X`).
* `finrank_map_add_finrank_inf_ker`: rank–nullity for a linear map restricted to a subspace.
* `mulSub x V`: the subspace `xV`.
* `exists_compl_within`: a complement of `G` inside `H` for `G ≤ H`.
* `count`: the count `(∗)` of the proof of Lemma 1.4, in the form
  `dim (F(X) + W) + dim V ≤ dim X + dim W` whenever `V ⊆ X` and `vᵖ ∈ W` for all `v ∈ V`.
  With `X = A` and `W ⊆ B = F(A)` this is the paper's `dim (A/V) ≥ dim (B/W)`.
-/

public section

namespace Papers.arxiv_2612_28571

open Module Submodule

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- `F(V) = span_K {xᵖ : x ∈ V}`, the Frobenius span of a subspace `V`. -/
def frobSpan (p : ℕ) (V : Submodule K R) : Submodule K R :=
  span K ((fun x => x ^ p) '' V)

theorem frobSpan_eq_span (p : ℕ) (V : Submodule K R) :
    frobSpan p V = span K ((fun x => x ^ p) '' V) := by
  rw [frobSpan]

theorem pow_mem_frobSpan (p : ℕ) {V : Submodule K R} {x : R} (hx : x ∈ V) :
    x ^ p ∈ frobSpan p V :=
  subset_span ⟨x, hx, rfl⟩

theorem frobSpan_mono (p : ℕ) {V W : Submodule K R} (h : V ≤ W) :
    frobSpan p V ≤ frobSpan p W :=
  span_mono (Set.image_mono h)

theorem frobSpan_le_iff (p : ℕ) {V W : Submodule K R} :
    frobSpan p V ≤ W ↔ ∀ v ∈ V, v ^ p ∈ W := by
  constructor
  · intro h v hv
    exact h (pow_mem_frobSpan p hv)
  · intro h
    rw [frobSpan, span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv

/-- An algebra map carries `F(V)` onto `F(f(V))`. -/
theorem map_frobSpan (p : ℕ) {R₂ : Type*} [CommRing R₂] [Algebra K R₂] (f : R →ₐ[K] R₂)
    (V : Submodule K R) :
    (frobSpan p V).map f.toLinearMap = frobSpan p (V.map f.toLinearMap) := by
  rw [frobSpan, frobSpan, map_span, map_coe, Set.image_image, Set.image_image]
  simp only [AlgHom.toLinearMap_apply, map_pow]

/-- `dim (X / (X ∩ Y))`; for `Y ⊆ X` this is the paper's `dim (X/Y)`. -/
noncomputable def relDim (X Y : Submodule K R) : ℕ :=
  finrank K (X ⧸ Y.comap X.subtype)

theorem finrank_comap_subtype (X Y : Submodule K R) :
    finrank K (Y.comap X.subtype) = finrank K ↥(X ⊓ Y) := by
  have h : Y.comap X.subtype = (X ⊓ Y).comap X.subtype := by
    rw [comap_inf, comap_subtype_self, top_inf_eq]
  rw [h]
  exact (comapSubtypeEquivOfLe inf_le_left).finrank_eq

/-- `xV = {xv : v ∈ V}`, the image of `V` under multiplication by `x`. -/
def mulSub (x : R) (V : Submodule K R) : Submodule K R :=
  V.map (LinearMap.mulLeft K x)

theorem mulSub_eq_map (x : R) (V : Submodule K R) :
    mulSub x V = V.map (LinearMap.mulLeft K x) := by
  rw [mulSub]

theorem mem_mulSub {x y : R} {V : Submodule K R} : y ∈ mulSub x V ↔ ∃ v ∈ V, x * v = y := by
  simp only [mulSub, mem_map, LinearMap.mulLeft_apply]

theorem mul_mem_mulSub (x : R) {V : Submodule K R} {v : R} (hv : v ∈ V) : x * v ∈ mulSub x V :=
  mem_mulSub.mpr ⟨v, hv, rfl⟩

theorem mulSub_mono (x : R) {V W : Submodule K R} (h : V ≤ W) : mulSub x V ≤ mulSub x W :=
  map_mono h
variable [FiniteDimensional K R]

theorem relDim_add_finrank_inf (X Y : Submodule K R) :
    relDim X Y + finrank K ↥(X ⊓ Y) = finrank K X := by
  rw [relDim, ← finrank_comap_subtype, finrank_quotient_add_finrank]

theorem relDim_add_finrank_of_le {X Y : Submodule K R} (h : Y ≤ X) :
    relDim X Y + finrank K Y = finrank K X := by
  rw [← relDim_add_finrank_inf X Y, inf_eq_right.mpr h]

/-- Rank–nullity for the restriction of a linear map to a subspace. -/
theorem finrank_map_add_finrank_inf_ker {M : Type*} [AddCommGroup M] [Module K M]
    (f : R →ₗ[K] M) (V : Submodule K R) :
    finrank K (V.map f) + finrank K ↥(V ⊓ LinearMap.ker f) = finrank K V := by
  rw [← LinearMap.range_domRestrict, ← finrank_comap_subtype, ← LinearMap.ker_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- The inequality form of rank–nullity: if `Y ⊆ f(V)` and `N ⊆ V ∩ ker f`, then
`dim Y + dim N ≤ dim V`. -/
theorem finrank_add_finrank_le_of_map {M : Type*} [AddCommGroup M] [Module K M]
    (f : R →ₗ[K] M) {V : Submodule K R} {Y : Submodule K M}
    {N : Submodule K R} (hY : Y ≤ V.map f) (hN : N ≤ V ⊓ LinearMap.ker f) :
    finrank K Y + finrank K N ≤ finrank K V := by
  have h1 := finrank_mono hY
  have h2 := finrank_mono hN
  have h3 := finrank_map_add_finrank_inf_ker f V
  omega

/-- If `X ⊆ E`, then `dim X - dim (X ∩ Y) ≤ dim E - dim (E ∩ Y)`, in additive form. -/
theorem finrank_add_finrank_inf_le {X E : Submodule K R} (Y : Submodule K R) (h : X ≤ E) :
    finrank K X + finrank K ↥(E ⊓ Y) ≤ finrank K E + finrank K ↥(X ⊓ Y) := by
  have h1 := finrank_sup_add_finrank_inf_eq X (E ⊓ Y)
  rw [← inf_assoc, inf_eq_left.mpr h] at h1
  have h2 : finrank K ↥(X ⊔ E ⊓ Y) ≤ finrank K E := finrank_mono (sup_le h inf_le_left)
  omega

omit [FiniteDimensional K R] in
/-- A complement of `G` inside `H`, for `G ≤ H`. -/
theorem exists_compl_within {G H : Submodule K R} (h : G ≤ H) :
    ∃ C ≤ H, C ⊓ G = ⊥ ∧ C ⊔ G = H := by
  obtain ⟨⟨C, hC⟩, hcompl⟩ := exists_isCompl (⟨G, h⟩ : Set.Iic H)
  refine ⟨C, hC, ?_, ?_⟩
  · rw [inf_comm]
    simpa only [Set.Iic.coe_inf, Set.Iic.coe_bot] using
      congrArg Subtype.val hcompl.inf_eq_bot
  · rw [sup_comm]
    simpa only [Set.Iic.coe_sup, Set.Iic.coe_top] using
      congrArg Subtype.val hcompl.sup_eq_top

variable (p : ℕ) [Fact p.Prime] [CharP R p]

omit [FiniteDimensional K R] in
/-- The `p`-th power of an element of `C` lies in the span of the `p`-th powers of a basis of
`C`. -/
theorem pow_mem_span_pow_basis {ι : Type*} [Finite ι] {C : Submodule K R} (b : Basis ι K C)
    {c : R} (hc : c ∈ C) : c ^ p ∈ span K (Set.range fun i => ((b i : C) : R) ^ p) := by
  have := Fintype.ofFinite ι
  have hsum : c = ∑ i, b.repr ⟨c, hc⟩ i • ((b i : C) : R) := by
    have h := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm
  rw [hsum, sum_pow_char p]
  refine sum_mem fun i _ => ?_
  rw [smul_pow]
  exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- The count `(∗)` of the proof of Lemma 1.4: if `V ⊆ X` and `vᵖ ∈ W` for all `v ∈ V`, then
`dim (F(X) + W) + dim V ≤ dim X + dim W`. For `X = A` and `W ⊆ F(A)` this is
`dim (A/V) ≥ dim (F(A)/W)`. -/
theorem count {X V W : Submodule K R} (hVX : V ≤ X) (hV : ∀ v ∈ V, v ^ p ∈ W) :
    finrank K ↥(frobSpan p X ⊔ W) + finrank K V ≤ finrank K X + finrank K W := by
  obtain ⟨C, -, hCV, hCVX⟩ := exists_compl_within hVX
  let b := Module.finBasis K C
  set G := span K (Set.range fun i => ((b i : C) : R) ^ p) with hG
  have hGC : finrank K G ≤ finrank K C :=
    (finrank_range_le_card _).trans (Fintype.card_fin _).le
  have hX : frobSpan p X ≤ G ⊔ W := by
    refine span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← hCVX] at hx
    obtain ⟨c, hc, v, hv, rfl⟩ := mem_sup.mp hx
    rw [SetLike.mem_coe]
    beta_reduce
    rw [add_pow_char]
    exact add_mem_sup (pow_mem_span_pow_basis p b hc) (hV v hv)
  have hdim := finrank_sup_add_finrank_inf_eq C V
  rw [hCV, hCVX, finrank_bot] at hdim
  have h1 : finrank K ↥(frobSpan p X ⊔ W) ≤ finrank K ↥(G ⊔ W) :=
    finrank_mono (sup_le hX le_sup_right)
  have h2 := finrank_add_le_finrank_add_finrank G W
  omega

end Papers.arxiv_2612_28571
