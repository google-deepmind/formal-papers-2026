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

public import Papers.arxiv_2612_28571.BaseChange
public import Papers.arxiv_2612_28571.FracDerivation
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The generic element and the derivations `D_x`

Let `k` be a field of characteristic `p`, `R` a commutative `k`-algebra with ideal `A`, and
`e_1, …, e_n` a spanning family of `A` over `k`. Over `L = k(t_1, …, t_n)` the paper considers the
generic element `u = ∑ tᵢ eᵢ` of `A ⊗ L` and, for every `x = ∑ aᵢ eᵢ ∈ A ⊗ L`, the derivation
`D_x = ∑ aᵢ ∂/∂tᵢ` with `D_x(u) = x`.

* `zSub_bcIdeal`: `Z(A ⊗ L) = Z(A) ⊗ L`. The inclusion `⊆` is the paper's coefficient argument:
  after clearing denominators an element of `Z(A ⊗ L)` is a polynomial in `t` with coefficients in
  `A`, and comparing the coefficients of `t^{pα}` in `zᵖ a = 0` shows that its coefficients lie in
  `Z(A)`.
* `exists_admissible`: the generic element `u` and the derivations `D_x` satisfy the hypotheses
  `Admissible` of Lemmas 1.3 and 1.4.
-/

public section

namespace Papers.arxiv_2612_28571

open Module Submodule TensorProduct MvPolynomial

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
variable {σ : Type*} {L : Type*} [Field L] [Algebra k L] [Algebra (MvPolynomial σ k) L]
variable [IsScalarTower k (MvPolynomial σ k) L]

section PolyMap

variable (k L) in
/-- The `k`-algebra map `R[t] → L ⊗[k] R`, `∑ r_α t^α ↦ ∑ t^α ⊗ r_α`. -/
noncomputable def polyMap : MvPolynomial σ R →ₐ[k] L ⊗[k] R :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (MvPolynomial σ k) L)
    (AlgHom.id k R)).comp ((Algebra.TensorProduct.comm k R (MvPolynomial σ k)).toAlgHom.comp
      ((MvPolynomial.algebraTensorAlgEquiv k R).symm.toAlgHom.restrictScalars k))

theorem polyMap_map (d : MvPolynomial σ k) :
    polyMap k L (map (algebraMap k R) d) = algebraMap (MvPolynomial σ k) L d ⊗ₜ 1 := by
  simp [polyMap]

theorem polyMap_C (r : R) : polyMap k L (C r : MvPolynomial σ R) = 1 ⊗ₜ r := by
  have h : (algebraTensorAlgEquiv k R).symm (C r : MvPolynomial σ R) = r ⊗ₜ 1 := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  simp [polyMap, h]

theorem polyMap_map_mul (d : MvPolynomial σ k) (f : MvPolynomial σ R) :
    polyMap k L (map (algebraMap k R) d * f) =
      algebraMap (MvPolynomial σ k) L d • polyMap k L f := by
  rw [map_mul, polyMap_map, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- A polynomial with coefficients in `V` is mapped into `V ⊗ L`. -/
theorem polyMap_mem_baseChange (V : Submodule k R) {f : MvPolynomial σ R}
    (hf : ∀ m, f.coeff m ∈ V) : polyMap k L f ∈ V.baseChange L := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have h : monomial m (f.coeff m) = map (algebraMap k R) (monomial m 1) * C (f.coeff m) := by
    rw [map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]
  rw [h, polyMap_map_mul, polyMap_C]
  exact Submodule.smul_mem _ _ (tmul_mem_baseChange_of_mem 1 (hf m))

variable [IsFractionRing (MvPolynomial σ k) L]

theorem polyMap_injective : Function.Injective (polyMap (R := R) (σ := σ) k L) := by
  have hmap : ⇑(Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (MvPolynomial σ k) L)
      (AlgHom.id k R)) =
      ⇑((IsScalarTower.toAlgHom k (MvPolynomial σ k) L).toLinearMap.rTensor R) := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, AlgHom.id_apply,
        AlgHom.toLinearMap_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h₁ : Function.Injective (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k (MvPolynomial σ k) L) (AlgHom.id k R)) := by
    rw [hmap]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (MvPolynomial σ k) L)
  rw [polyMap, AlgHom.coe_comp, AlgHom.coe_comp]
  exact h₁.comp ((Algebra.TensorProduct.comm k R _).injective.comp
    (MvPolynomial.algebraTensorAlgEquiv k R).symm.injective)

/-- Clearing denominators: every element `z` of `A ⊗ L` has a nonzero multiple `d z`, `d ∈ k[t]`,
which is the image of a polynomial with coefficients in `A`. -/
theorem exists_smul_eq_polyMap (A : Ideal R) {z : L ⊗[k] R}
    (hz : z ∈ (A.restrictScalars k).baseChange L) :
    ∃ d : MvPolynomial σ k, algebraMap (MvPolynomial σ k) L d ≠ 0 ∧
      ∃ f ∈ Ideal.map (C : R →+* MvPolynomial σ R) A,
        algebraMap (MvPolynomial σ k) L d • z = polyMap k L f := by
  rw [Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨1, by rw [map_one]; exact one_ne_zero, C a, Ideal.mem_map_of_mem _ ha, ?_⟩
    rw [map_one, one_smul, polyMap_C, TensorProduct.mk_apply]
  | zero =>
    exact ⟨1, by rw [map_one]; exact one_ne_zero, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, f₁, hf₁, e₁⟩ := hx
    obtain ⟨d₂, hd₂, f₂, hf₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂,
      map (algebraMap k R) d₂ * f₁ + map (algebraMap k R) d₁ * f₂,
      add_mem (Ideal.mul_mem_left _ _ hf₁) (Ideal.mul_mem_left _ _ hf₂), ?_⟩
    rw [map_add, polyMap_map_mul, polyMap_map_mul, ← e₁, ← e₂, smul_smul, smul_smul, map_mul,
      smul_add, mul_comm (algebraMap (MvPolynomial σ k) L d₂)]
  | smul c x _ hx =>
    obtain ⟨d, hd, f, hf, e⟩ := hx
    obtain ⟨n, m, hm, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) c
    have hm' : algebraMap (MvPolynomial σ k) L m ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hm
    refine ⟨m * d, by rw [map_mul]; exact mul_ne_zero hm' hd, map (algebraMap k R) n * f,
      Ideal.mul_mem_left _ _ hf, ?_⟩
    rw [polyMap_map_mul, ← e, smul_smul, smul_smul, map_mul]
    congr 1
    field_simp

end PolyMap

section ZTransfer

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

omit [Algebra k L] [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L] in
/-- The coefficient argument: if `f ∈ A[t]` and `a fᵖ = 0` for all `a ∈ A`, then every
coefficient of `f` lies in `Z(A)` (compare the coefficients of `t^{pα}`). -/
theorem coeff_mem_zSub (A : Ideal R) {f : MvPolynomial σ R}
    (hf : f ∈ Ideal.map (C : R →+* MvPolynomial σ R) A) (h : ∀ a ∈ A, C a * f ^ p = 0)
    (m : σ →₀ ℕ) : f.coeff m ∈ zSub k p A := by
  have hA : ∀ n, f.coeff n ∈ A := mem_map_C_iff.mp hf
  rw [mem_zSub, mem_soc]
  refine ⟨hA m, A.pow_mem_of_mem (hA m) p hp.out.pos, fun b hb => ?_⟩
  have h₁ := congrArg (fun g : MvPolynomial σ R => g.coeff (p • m)) (h b hb)
  rw [coeff_C_mul, ← map_frobenius_expand p, coeff_map, coeff_expand_smul p hp.out.ne_zero,
    frobenius_def] at h₁
  rw [mul_comm, h₁]
  rfl

omit [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L] in
theorem baseChange_zSub_le [CharP (L ⊗[k] R) p] (A : Ideal R) :
    (zSub k p A).baseChange L ≤ zSub L p (bcIdeal k L A) := by
  rw [Submodule.baseChange_le_iff_le_comap]
  intro z hz
  obtain ⟨hzA, hzs⟩ := (mem_zSub k p).mp hz
  obtain ⟨hzpA, hsoc⟩ := (mem_soc k).mp hzs
  have hpow : ((1 : L) ⊗ₜ[k] z) ^ p = 1 ⊗ₜ (z ^ p) := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply, mem_zSub L p,
    mem_soc L, hpow]
  refine ⟨tmul_mem_bcIdeal 1 hzA, tmul_mem_bcIdeal 1 hzpA, fun b hb => ?_⟩
  refine baseChange_induction (P := fun b => ((1 : L) ⊗ₜ[k] (z ^ p)) * b = 0) (fun c a ha => ?_)
    (fun x y hx hy => by rw [mul_add, hx, hy, add_zero]) (mem_bcIdeal.mp hb)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hsoc a ha, tmul_zero]

variable [IsFractionRing (MvPolynomial σ k) L]

include σ in
theorem zSub_le_baseChange [CharP (L ⊗[k] R) p] (A : Ideal R) :
    zSub L p (bcIdeal k L A) ≤ (zSub k p A).baseChange L := by
  intro z hz
  obtain ⟨hzA, hzs⟩ := (mem_zSub L p).mp hz
  obtain ⟨-, hsoc⟩ := (mem_soc L).mp hzs
  obtain ⟨d, hd, f, hf, e⟩ := exists_smul_eq_polyMap (σ := σ) A (mem_bcIdeal.mp hzA)
  have hkey : ∀ a ∈ A, C a * f ^ p = 0 := fun a ha => polyMap_injective (k := k) (L := L) (by
    rw [map_mul, map_pow, map_zero, polyMap_C, ← e, smul_pow, mul_smul_comm,
      mul_comm ((1 : L) ⊗ₜ[k] a), hsoc _ (tmul_mem_bcIdeal (1 : L) ha), smul_zero])
  have hmem := polyMap_mem_baseChange (L := L) (zSub k p A) (coeff_mem_zSub p A hf hkey)
  rw [← e] at hmem
  have h := Submodule.smul_mem _ (algebraMap (MvPolynomial σ k) L d)⁻¹ hmem
  rwa [inv_smul_smul₀ hd] at h

include σ in
/-- `Z(A ⊗ L) = Z(A) ⊗ L`. -/
theorem zSub_bcIdeal [CharP (L ⊗[k] R) p] (A : Ideal R) :
    zSub L p (bcIdeal k L A) = (zSub k p A).baseChange L :=
  le_antisymm (zSub_le_baseChange (σ := σ) p A) (baseChange_zSub_le p A)

end ZTransfer

section Generic

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p] [CharP (L ⊗[k] R) p] [Fintype σ]

variable (L) in
/-- The derivation `D = ∑ aᵢ (∂ᵢ ⊗ id)` of `L ⊗[k] R`. -/
noncomputable def sumDeriv (D : σ → Derivation k L L) (a : σ → L) :
    Derivation k (L ⊗[k] R) (L ⊗[k] R) :=
  ∑ i, algebraMap L (L ⊗[k] R) (a i) • tensorDeriv (D i)

omit [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L] in
theorem sumDeriv_apply (D : σ → Derivation k L L) (a : σ → L) (z : L ⊗[k] R) :
    sumDeriv L D a z = ∑ i, algebraMap L (L ⊗[k] R) (a i) * tensorDeriv (D i) z := by
  simp [sumDeriv]

omit [IsScalarTower k (MvPolynomial σ k) L] in
theorem tensorDeriv_generic [DecidableEq σ] (e : σ → R) {D : σ → Derivation k L L}
    (hD : ∀ i j, D i (algebraMap (MvPolynomial σ k) L (X j)) = if j = i then 1 else 0) (i : σ) :
    tensorDeriv (D i) (∑ j, algebraMap (MvPolynomial σ k) L (X j) ⊗ₜ[k] e j) = 1 ⊗ₜ e i := by
  rw [map_sum, Finset.sum_eq_single i
      (fun j _ hj => by rw [tensorDeriv_tmul, hD, ite_eq_right hj, zero_tmul])
      (fun h => absurd (Finset.mem_univ i) h), tensorDeriv_tmul, hD, ite_eq_left rfl]

omit [IsScalarTower k (MvPolynomial σ k) L] in
theorem sumDeriv_generic [DecidableEq σ] (e : σ → R) {D : σ → Derivation k L L}
    (hD : ∀ i j, D i (algebraMap (MvPolynomial σ k) L (X j)) = if j = i then 1 else 0)
    (a : σ → L) :
    sumDeriv L D a (∑ j, algebraMap (MvPolynomial σ k) L (X j) ⊗ₜ[k] e j) =
      ∑ i, a i • ((1 : L) ⊗ₜ[k] e i) := by
  rw [sumDeriv_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [tensorDeriv_generic e hD, Algebra.smul_def]

omit [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L] hp [CharP R p]
  [CharP (L ⊗[k] R) p] in
theorem sumDeriv_mem_bcIdeal (A : Ideal R) (D : σ → Derivation k L L) (a : σ → L)
    {z : L ⊗[k] R} (hz : z ∈ bcIdeal k L A) : sumDeriv L D a z ∈ bcIdeal k L A := by
  rw [sumDeriv_apply]
  exact sum_mem fun i _ =>
    Ideal.mul_mem_left _ _ (mem_bcIdeal.mpr (tensorDeriv_mem _ (mem_bcIdeal.mp hz)))

omit [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L] in
theorem sumDeriv_algebraMap (D : σ → Derivation k L L) (a : σ → L) (c : L) :
    sumDeriv L D a (algebraMap L (L ⊗[k] R) c) =
      algebraMap L (L ⊗[k] R) (∑ i, a i * D i c) := by
  rw [sumDeriv_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [tensorDeriv_algebraMap, map_mul]

variable [IsFractionRing (MvPolynomial σ k) L]

theorem sumDeriv_mem_zSub (A : Ideal R) (D : σ → Derivation k L L) (a : σ → L)
    {z : L ⊗[k] R} (hz : z ∈ zSub L p (bcIdeal k L A)) :
    sumDeriv L D a z ∈ zSub L p (bcIdeal k L A) := by
  rw [zSub_bcIdeal (σ := σ)] at hz ⊢
  rw [sumDeriv_apply]
  exact sum_mem fun i _ => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (tensorDeriv_mem _ hz)

omit [Fintype σ] in
/-- **The generic element** (for a general rational function field `L = Frac k[t_σ]`). If the
`e_i` span `A`, then `u = ∑ tᵢ ⊗ eᵢ ∈ A ⊗ L`, and every `x ∈ A ⊗ L` has an admissible derivation
`D_x` with `D_x(u) = x`. -/
theorem exists_admissible_of_span [Finite σ] (A : Ideal R) (e : σ → R)
    (he : span k (Set.range e) = A.restrictScalars k) :
    ∃ u ∈ bcIdeal k L A, ∀ x ∈ bcIdeal k L A,
      ∃ D : Derivation k (L ⊗[k] R) (L ⊗[k] R), Admissible L p (bcIdeal k L A) u x D := by
  classical
  have := Fintype.ofFinite σ
  choose D hD using fun i : σ => exists_derivation_X (k := k) (L := L) i
  have heA : ∀ i, e i ∈ A := fun i => by
    have h := subset_span (R := k) (Set.mem_range_self (f := e) i)
    rwa [he] at h
  have hspan : (bcIdeal k L A).restrictScalars L =
      span L (Set.range fun i => (1 : L) ⊗ₜ[k] e i) := by
    rw [restrictScalars_bcIdeal, ← he, Submodule.baseChange_span, ← Set.range_comp]
    rfl
  refine ⟨∑ i, algebraMap (MvPolynomial σ k) L (X i) ⊗ₜ[k] e i,
    sum_mem fun i _ => tmul_mem_bcIdeal _ (heA i), fun x hx => ?_⟩
  have hx' : x ∈ span L (Set.range fun i => (1 : L) ⊗ₜ[k] e i) := by
    rw [← hspan]
    exact hx
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hx'
  refine ⟨sumDeriv L D a, ⟨by rw [sumDeriv_generic e (fun i j => hD i j), ha],
    fun z hz => sumDeriv_mem_bcIdeal A D a hz, fun c => ⟨_, sumDeriv_algebraMap D a c⟩,
    fun z hz => sumDeriv_mem_zSub p A D a hz⟩⟩

end Generic
end Papers.arxiv_2612_28571
