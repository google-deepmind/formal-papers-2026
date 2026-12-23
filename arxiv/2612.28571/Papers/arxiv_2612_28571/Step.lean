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

public import Papers.arxiv_2612_28571.Counts
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The reduction step in the proof of Theorem 1.1 (abstract form)

Let `I = Ann_A(s)` with `s = uᵖ`, `E = F(A) ∩ Soc(A) ∩ sA` and `e = dim (E/(E ∩ sB))`. The
paper passes to `Q = A/I`, takes `H = θ⁻¹(E) ⊆ Soc(Q)`, splits `H = (H ∩ F(Q)) ⊕ J` and
applies the induction hypothesis to `Q/J`. Here we work with the preimage `J₀ ⊆ A` of `J`
(so `Q/J = A/J₀`): `J₀ = C ⊕ I`, where `C` is a complement of
`G = A ∩ s⁻¹(E ∩ sB)` (the preimage of `H ∩ F(Q)`) inside `H = A ∩ s⁻¹(E)`.

* `exists_sub_step`: `J₀` is stable under multiplication by `A`, has dimension
  `n - dim sA + e`, and meets `B = F(A)` exactly in `B ∩ I`.
* `exists_step`: there is an ideal `J` of the ambient algebra such that the image `N'` of `A`
  in the quotient by `J` has `dim N' < n`, and `p dim F(N') ≤ dim N'` implies
  `p dim F(A) ≤ n`. This combines `(+,+)` with the paper's `(∗,∗)`.
-/

public section

namespace Papers.arxiv_2612_28571

open Module Submodule

section Linear

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] [FiniteDimensional K R]

/-- For `E ⊆ f(V)`: `dim E + dim (V ∩ ker f) = dim (V ∩ f⁻¹(E))`. -/
theorem finrank_add_finrank_inf_ker_eq (f : R →ₗ[K] R) {V E : Submodule K R}
    (hE : E ≤ V.map f) :
    finrank K E + finrank K ↥(V ⊓ LinearMap.ker f) = finrank K ↥(V ⊓ E.comap f) := by
  have hmap : (V ⊓ E.comap f).map f = E := by
    refine le_antisymm (map_le_iff_le_comap.mpr inf_le_right) fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := mem_map.mp (hE hy)
    exact mem_map.mpr ⟨v, mem_inf.mpr ⟨hv, mem_comap.mpr hy⟩, rfl⟩
  have hker : V ⊓ E.comap f ⊓ LinearMap.ker f = V ⊓ LinearMap.ker f := by
    refine le_antisymm (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (le_inf inf_le_left fun x hx => ?_) inf_le_right)
    obtain ⟨-, hk⟩ := mem_inf.mp hx
    rw [mem_comap, LinearMap.mem_ker.mp hk]
    exact zero_mem E
  have h := finrank_map_add_finrank_inf_ker f (V ⊓ E.comap f)
  rw [hmap, hker] at h
  exact h

omit [FiniteDimensional K R] in
theorem inf_ker_le_inf_comap (f : R →ₗ[K] R) (V F : Submodule K R) :
    V ⊓ LinearMap.ker f ≤ V ⊓ F.comap f :=
  inf_le_inf_left V fun x hx => by
    rw [mem_comap, LinearMap.mem_ker.mp hx]
    exact zero_mem F

omit [FiniteDimensional K R] in
/-- If `C` is a complement of `G = V ∩ f⁻¹(E ∩ f(B))` inside `V ∩ f⁻¹(E)`, then
`B ∩ (C + (V ∩ ker f)) = B ∩ ker f`. -/
theorem inf_sup_ker_eq (f : R →ₗ[K] R) {V E B C : Submodule K R} (hBV : B ≤ V)
    (hCH : C ≤ V ⊓ E.comap f) (hCG : C ⊓ (V ⊓ (E ⊓ B.map f).comap f) = ⊥) :
    B ⊓ (C ⊔ V ⊓ LinearMap.ker f) = B ⊓ LinearMap.ker f := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨hxB, hxJ⟩ := mem_inf.mp hx
    obtain ⟨c, hc, i, hi, rfl⟩ := mem_sup.mp hxJ
    obtain ⟨-, hik⟩ := mem_inf.mp hi
    obtain ⟨hcV, hcE⟩ := mem_inf.mp (hCH hc)
    have hfc : f c = f (c + i) := by rw [map_add, LinearMap.mem_ker.mp hik, add_zero]
    have hcG : c ∈ V ⊓ (E ⊓ B.map f).comap f :=
      mem_inf.mpr ⟨hcV, mem_comap.mpr (mem_inf.mpr ⟨mem_comap.mp hcE,
        mem_map.mpr ⟨c + i, hxB, hfc.symm⟩⟩)⟩
    have hc0 : c = 0 := by
      rw [← mem_bot K, ← hCG]
      exact mem_inf.mpr ⟨hc, hcG⟩
    rw [hc0, zero_add] at hxB ⊢
    exact mem_inf.mpr ⟨hxB, hik⟩
  · obtain ⟨hxB, hxk⟩ := mem_inf.mp hx
    exact mem_inf.mpr ⟨hxB, mem_sup_right (mem_inf.mpr ⟨hBV hxB, hxk⟩)⟩

/-- The linear-algebra core of the construction of `J`: for `E ⊆ f(V)` and `B ⊆ V` there is
`J₀` with `V ∩ ker f ⊆ J₀ ⊆ V ∩ f⁻¹(E)`,
`dim J₀ + dim (E ∩ f(B)) = dim E + dim (V ∩ ker f)` and `B ∩ J₀ = B ∩ ker f`. -/
theorem exists_compl_step (f : R →ₗ[K] R) {V E B : Submodule K R} (hE : E ≤ V.map f)
    (hBV : B ≤ V) :
    ∃ J₀ : Submodule K R, V ⊓ LinearMap.ker f ≤ J₀ ∧ J₀ ≤ V ⊓ E.comap f ∧
      finrank K J₀ + finrank K ↥(E ⊓ B.map f) =
        finrank K E + finrank K ↥(V ⊓ LinearMap.ker f) ∧
      B ⊓ J₀ = B ⊓ LinearMap.ker f := by
  have hGH : V ⊓ (E ⊓ B.map f).comap f ≤ V ⊓ E.comap f :=
    inf_le_inf_left V (comap_mono inf_le_left)
  obtain ⟨C, hCH, hCG, hCGH⟩ := exists_compl_within hGH
  refine ⟨C ⊔ V ⊓ LinearMap.ker f, le_sup_right, sup_le hCH (inf_ker_le_inf_comap f V E), ?_,
    inf_sup_ker_eq f hBV hCH hCG⟩
  have h1 := finrank_add_finrank_inf_ker_eq f hE
  have h2 := finrank_add_finrank_inf_ker_eq f (inf_le_left.trans hE : E ⊓ B.map f ≤ V.map f)
  have h3 := finrank_sup_add_finrank_inf_eq C (V ⊓ (E ⊓ B.map f).comap f)
  have h4 := finrank_sup_add_finrank_inf_eq C (V ⊓ LinearMap.ker f)
  rw [hCG, hCGH, finrank_bot] at h3
  rw [eq_bot_iff.mpr ((inf_le_inf_left C (inf_ker_le_inf_comap f V _)).trans hCG.le),
    finrank_bot] at h4
  omega

end Linear

section Quotient

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The image of `A` in `R/J`, as a `K`-subspace, is the image of `A` under the quotient map. -/
theorem restrictScalars_map_mk (A J : Ideal R) :
    (A.map (Ideal.Quotient.mk J)).restrictScalars K =
      (A.restrictScalars K).map (Ideal.Quotient.mkₐ K J).toLinearMap := by
  ext x
  rw [restrictScalars_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
    mem_map]
  simp only [restrictScalars_mem, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]

theorem ker_mkₐ_toLinearMap (J : Ideal R) :
    LinearMap.ker (Ideal.Quotient.mkₐ K J).toLinearMap = J.restrictScalars K := by
  ext x
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, restrictScalars_mem]

theorem finrank_map_mkₐ_add [FiniteDimensional K R] (V : Submodule K R) (J : Ideal R) :
    finrank K ↥(V.map (Ideal.Quotient.mkₐ K J).toLinearMap) +
      finrank K ↥(V ⊓ J.restrictScalars K) = finrank K V := by
  rw [← ker_mkₐ_toLinearMap]
  exact finrank_map_add_finrank_inf_ker _ V

/-- A `K`-subspace closed under multiplication by `R` is an ideal. -/
theorem exists_ideal_restrictScalars_eq {J₀ : Submodule K R}
    (h : ∀ r : R, ∀ j ∈ J₀, r * j ∈ J₀) : ∃ J : Ideal R, J.restrictScalars K = J₀ :=
  ⟨{ carrier := J₀
     add_mem' := J₀.add_mem
     zero_mem' := J₀.zero_mem
     smul_mem' := fun r j hj => h r j hj }, Submodule.ext fun _ => Iff.rfl⟩

/-- If `s` is nilpotent and `A ≠ 0`, then `sA ≠ A`, so `dim sA < dim A`. -/
theorem finrank_mulSub_lt [FiniteDimensional K R] (A : Ideal R) {s : R} (hs : IsNilpotent s)
    (hn : 0 < finrank K ↥(A.restrictScalars K)) :
    finrank K ↥(mulSub s (A.restrictScalars K)) < finrank K ↥(A.restrictScalars K) := by
  have hle : mulSub s (A.restrictScalars K) ≤ A.restrictScalars K := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
    exact A.mul_mem_left s ha
  by_contra hlt
  have heq := eq_of_le_of_finrank_le hle (not_lt.mp hlt)
  have hk : ∀ k : ℕ, ∀ a ∈ A.restrictScalars K, ∃ b ∈ A.restrictScalars K, s ^ k * b = a := by
    intro k
    induction k with
    | zero => exact fun a ha => ⟨a, ha, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      intro a ha
      rw [← heq] at ha
      obtain ⟨b, hb, rfl⟩ := mem_mulSub.mp ha
      obtain ⟨c, hc, rfl⟩ := ih b hb
      exact ⟨c, hc, by rw [pow_succ', mul_assoc]⟩
  obtain ⟨m, hm⟩ := hs
  have hbot : A.restrictScalars K = ⊥ := eq_bot_iff.mpr fun a ha => by
    obtain ⟨b, -, rfl⟩ := hk m a ha
    rw [hm, zero_mul]
    exact zero_mem _
  rw [hbot, finrank_bot] at hn
  exact lt_irrefl 0 hn

end Quotient

section Step

variable (K : Type*) {k₀ R : Type*} [Field K] [CommRing k₀] [CommRing R] [Algebra K R]
variable [Algebra k₀ R] [FiniteDimensional K R]

omit [FiniteDimensional K R] in
/-- If `sj ∈ Soc(A)` and `a ∈ A`, then `aj ∈ Ann_A(s)`. -/
theorem mul_mem_inf_ker {A : Ideal R} {s a j : R} {E : Submodule K R} (hES : E ≤ soc K A)
    (ha : a ∈ A) (hj : j ∈ A.restrictScalars K ⊓ E.comap (LinearMap.mulLeft K s)) :
    a * j ∈ A.restrictScalars K ⊓ LinearMap.ker (LinearMap.mulLeft K s) := by
  obtain ⟨hjA, hjE⟩ := mem_inf.mp hj
  rw [mem_comap, LinearMap.mulLeft_apply] at hjE
  obtain ⟨-, hsoc⟩ := (mem_soc K).mp (hES hjE)
  refine mem_inf.mpr ⟨A.mul_mem_left a hjA, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_left_comm, mul_comm a, hsoc a ha]

/-- The subspace `J₀ ⊆ A` (the preimage of the paper's `J ⊆ Q = A/I`): it is stable under
multiplication by `A`, `dim J₀ + dim sA = n + e` (i.e. `dim (Q/J) = dim sA - e`), and
`B ∩ J₀ = B ∩ Ann(s)` (i.e. `J ∩ F(Q) = 0`). -/
theorem exists_sub_step (A : Ideal R) (s : R) {B : Submodule K R}
    (hBA : B ≤ A.restrictScalars K) :
    ∃ J₀ ≤ A.restrictScalars K, (∀ a ∈ A, ∀ j ∈ J₀, a * j ∈ J₀) ∧
      finrank K J₀ + finrank K ↥(mulSub s (A.restrictScalars K)) =
        finrank K ↥(A.restrictScalars K) +
          relDim (B ⊓ soc K A ⊓ mulSub s (A.restrictScalars K)) (mulSub s B) ∧
      B ⊓ J₀ = B ⊓ LinearMap.ker (LinearMap.mulLeft K s) := by
  have hE : B ⊓ soc K A ⊓ mulSub s (A.restrictScalars K) ≤
      (A.restrictScalars K).map (LinearMap.mulLeft K s) := by
    rw [← mulSub_eq_map]
    exact inf_le_right
  obtain ⟨J₀, hIJ, hJH, hdim, hBJ⟩ := exists_compl_step (LinearMap.mulLeft K s) hE hBA
  refine ⟨J₀, hJH.trans inf_le_left, fun a ha j hj => hIJ (mul_mem_inf_ker K
    (inf_le_left.trans inf_le_right) ha (hJH hj)), ?_, hBJ⟩
  have h1 := relDim_add_finrank_inf (B ⊓ soc K A ⊓ mulSub s (A.restrictScalars K)) (mulSub s B)
  have h2 := finrank_map_add_finrank_inf_ker (LinearMap.mulLeft K s) (A.restrictScalars K)
  rw [← mulSub_eq_map] at h2
  rw [← mulSub_eq_map] at hdim
  omega

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p] (A : Ideal R) {u : R}

/-- The reduction step: there is an ideal `J` such that the image `N'` of `A` in `R/J` satisfies
`dim N' < dim A`, and the inequality `p dim F(N') ≤ dim N'` for `N'` (the paper's `(∗,∗)`
obtained from the induction hypothesis) implies `p dim F(A) ≤ dim A`. -/
theorem exists_step (hR : ∀ r : R, ∃ c : K, r - algebraMap K R c ∈ A) (hu : u ∈ A)
    (hnil : IsNilpotent u) (hn : 0 < finrank K ↥(A.restrictScalars K))
    (hD : ∀ x ∈ A, ∃ D : Derivation k₀ R R, Admissible K p A u x D) :
    ∃ J : Ideal R,
      finrank K ↥((A.map (Ideal.Quotient.mk J)).restrictScalars K) <
          finrank K ↥(A.restrictScalars K) ∧
        (p * finrank K ↥(frobSpan p ((A.map (Ideal.Quotient.mk J)).restrictScalars K)) ≤
            finrank K ↥((A.map (Ideal.Quotient.mk J)).restrictScalars K) →
          p * finrank K ↥(frobSpan p (A.restrictScalars K)) ≤
            finrank K ↥(A.restrictScalars K)) := by
  have hBA : frobSpan p (A.restrictScalars K) ≤ A.restrictScalars K :=
    (frobSpan_le_iff p).mpr fun a ha => A.pow_mem_of_mem ha p hp.out.pos
  obtain ⟨J₀, hJA, hmul, hdim, hBJ⟩ := exists_sub_step K A (u ^ p) hBA
  obtain ⟨J, hJ⟩ := exists_ideal_restrictScalars_eq (K := K) (J₀ := J₀) fun r j hj => by
    obtain ⟨c, hc⟩ := hR r
    have h : r * j = c • j + (r - algebraMap K R c) * j := by
      rw [Algebra.smul_def]
      ring
    rw [h]
    exact add_mem (smul_mem _ c hj) (hmul _ hc j hj)
  have hN := finrank_map_mkₐ_add (A.restrictScalars K) J
  rw [hJ, inf_eq_right.mpr hJA, ← restrictScalars_map_mk] at hN
  have hF := finrank_map_mkₐ_add (frobSpan p (A.restrictScalars K)) J
  rw [hJ, hBJ, map_frobSpan, ← restrictScalars_map_mk] at hF
  have hBk := finrank_map_add_finrank_inf_ker (LinearMap.mulLeft K (u ^ p))
    (frobSpan p (A.restrictScalars K))
  rw [← mulSub_eq_map] at hBk
  have hrel := relDim_add_finrank_of_le
    (mulSub_pow_frobSpan_le (u := u) (V := A.restrictScalars K) p fun v hv => A.mul_mem_left u hv)
  have hpp := plus_plus K p A hu hD
  have hlt := finrank_mulSub_lt A (hnil.pow_of_pos hp.out.ne_zero) hn
  refine ⟨J, by omega, fun hJp => ?_⟩
  have hmul' : p * finrank K ↥(frobSpan p (A.restrictScalars K)) =
      p * relDim (frobSpan p (A.restrictScalars K))
          (mulSub (u ^ p) (frobSpan p (A.restrictScalars K))) +
        p * finrank K ↥(frobSpan p ((A.map (Ideal.Quotient.mk J)).restrictScalars K)) := by
    rw [← mul_add]
    congr 1
    omega
  omega

end Step

end Papers.arxiv_2612_28571
