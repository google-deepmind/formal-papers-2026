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

public import Papers.arxiv_2612_28571.KerLemma
public import Papers.arxiv_2612_28571.Count
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Lemmas

/-!
# Extension of scalars

For a field extension `L / k` and a `k`-algebra `R` with ideal `A`, the paper passes to
`R ⊗_k L` with the ideal `A ⊗_k L`. This file collects the facts about this base change that the
proof of Theorem 1.1 uses (we write the tensor product as `L ⊗[k] R`).

* `finrank_baseChange_eq`: `dim_L (V ⊗ L) = dim_k V`.
* `bcIdeal k L A`: the ideal `A ⊗ L` of `L ⊗[k] R`, with
  `restrictScalars_bcIdeal`:
  `(bcIdeal k L A).restrictScalars L = (A.restrictScalars k).baseChange L`.
* `isNilpotent_of_mem_bcIdeal`, `exists_sub_algebraMap_mem_bcIdeal`: `A ⊗ L` is again nil and
  `L ⊗ R = L + A ⊗ L` when `R = k + A`.
* `finrank_frobSpan_le_bcIdeal`: `dim_k F(A) ≤ dim_L F(A ⊗ L)`; in characteristic `p`,
  `frobSpan_bcIdeal`: `F(A ⊗ L) = F(A) ⊗ L`, so the dimensions agree.
* `tensorDeriv D`: the derivation `D ⊗ id` of `L ⊗[k] R` induced by a derivation `D` of `L`.
-/

public section

namespace Papers.arxiv_2612_28571

open Module Submodule TensorProduct

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
variable (L : Type*) [Field L] [Algebra k L]

section Generic

variable {L} in
/-- Induction principle for elements of the base change `V ⊗ L`. -/
theorem baseChange_induction {V : Submodule k R} {P : L ⊗[k] R → Prop}
    (htmul : ∀ (c : L), ∀ v ∈ V, P (c ⊗ₜ v)) (hadd : ∀ x y, P x → P y → P (x + y))
    {z : L ⊗[k] R} (hz : z ∈ V.baseChange L) : P z := by
  rw [Submodule.baseChange, LinearMap.mem_range] at hz
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul c v => exact htmul c v v.property
  | add x y hx hy =>
    rw [map_add]
    exact hadd _ _ hx hy

/-- Extension of scalars preserves dimension: `dim_L (V ⊗ L) = dim_k V`. -/
theorem finrank_baseChange_eq (V : Submodule k R) :
    finrank L (V.baseChange L) = finrank k V := by
  have hinj : Function.Injective (V.subtype.baseChange L) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ V.injective_subtype
  rw [Submodule.baseChange, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]

end Generic

section Ideal

variable {L} in
theorem mul_mem_baseChange (A : Ideal R) (r : L ⊗[k] R) {x : L ⊗[k] R}
    (hx : x ∈ (A.restrictScalars k).baseChange L) :
    r * x ∈ (A.restrictScalars k).baseChange L := by
  refine baseChange_induction (P := fun x => r * x ∈ (A.restrictScalars k).baseChange L)
    (fun c a ha => ?_)
    (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy) hx
  induction r using TensorProduct.inductionOn with
  | tmul c' y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_baseChange_of_mem _ (A.mul_mem_left y ha)
  | add x y hx hy => rw [add_mul]; exact add_mem hx hy

variable (k) in
/-- The ideal `A ⊗ L` of `L ⊗[k] R`. -/
def bcIdeal (A : Ideal R) : Ideal (L ⊗[k] R) :=
  { ((A.restrictScalars k).baseChange L).toAddSubmonoid with
    smul_mem' := fun r _ hx => mul_mem_baseChange A r hx }

variable {L} in
theorem mem_bcIdeal {A : Ideal R} {x : L ⊗[k] R} :
    x ∈ bcIdeal k L A ↔ x ∈ (A.restrictScalars k).baseChange L :=
  Iff.rfl

theorem restrictScalars_bcIdeal (A : Ideal R) :
    (bcIdeal k L A).restrictScalars L = (A.restrictScalars k).baseChange L :=
  Submodule.ext fun _ => Iff.rfl

variable {L} in
theorem tmul_mem_bcIdeal {A : Ideal R} (c : L) {a : R} (ha : a ∈ A) : c ⊗ₜ[k] a ∈ bcIdeal k L A :=
  tmul_mem_baseChange_of_mem c (p := A.restrictScalars k) ha

theorem finrank_bcIdeal (A : Ideal R) :
    finrank L ((bcIdeal k L A).restrictScalars L) = finrank k (A.restrictScalars k) := by
  rw [restrictScalars_bcIdeal L A, finrank_baseChange_eq]

/-- If every element of `A` is nilpotent, so is every element of `A ⊗ L`. -/
theorem isNilpotent_of_mem_bcIdeal {A : Ideal R} (hA : ∀ a ∈ A, IsNilpotent a) {x : L ⊗[k] R}
    (hx : x ∈ bcIdeal k L A) : IsNilpotent x := by
  refine baseChange_induction (P := IsNilpotent) (fun c a ha => ?_)
    (fun x y hx hy => Commute.isNilpotent_add (Commute.all x y) hx hy) (mem_bcIdeal.mp hx)
  obtain ⟨n, hn⟩ := hA a ha
  exact ⟨n, by rw [Algebra.TensorProduct.tmul_pow, hn, tmul_zero]⟩

theorem tmul_algebraMap (c : L) (c₀ : k) :
    c ⊗ₜ[k] algebraMap k R c₀ = algebraMap L (L ⊗[k] R) (c * algebraMap k L c₀) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.algebraMap_eq_smul_one c₀, tmul_smul, smul_tmul', Algebra.smul_def, mul_comm]

/-- If `R = k + A`, then `L ⊗[k] R = L + A ⊗ L`. -/
theorem exists_sub_algebraMap_mem_bcIdeal {A : Ideal R}
    (hR : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ A) (r : L ⊗[k] R) :
    ∃ c : L, r - algebraMap L (L ⊗[k] R) c ∈ bcIdeal k L A := by
  induction r using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨c₀, hc₀⟩ := hR y
    refine ⟨c * algebraMap k L c₀, ?_⟩
    rw [← tmul_algebraMap, ← tmul_sub]
    exact tmul_mem_bcIdeal c hc₀
  | add x y hx hy =>
    obtain ⟨c₁, h₁⟩ := hx
    obtain ⟨c₂, h₂⟩ := hy
    refine ⟨c₁ + c₂, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem h₁ h₂

variable [FiniteDimensional k R]

/-- `dim_k F(A) ≤ dim_L F(A ⊗ L)`. -/
theorem finrank_frobSpan_le_bcIdeal (p : ℕ) (A : Ideal R) :
    finrank k (frobSpan p (A.restrictScalars k)) ≤
      finrank L (frobSpan p ((bcIdeal k L A).restrictScalars L)) := by
  rw [← finrank_baseChange_eq L (frobSpan p (A.restrictScalars k))]
  refine Submodule.finrank_mono ?_
  rw [Submodule.baseChange_le_iff_le_comap, frobSpan_le_iff]
  intro a ha
  have h : (1 : L) ⊗ₜ[k] (a ^ p) = ((1 : L) ⊗ₜ[k] a) ^ p := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply, h]
  exact pow_mem_frobSpan p (tmul_mem_bcIdeal 1 ha)

omit [FiniteDimensional k R] in
/-- `F(A ⊗ L) = F(A) ⊗ L` (the paper's `B = K ⊗_k F(N)`), as `(∑ cᵢ ⊗ aᵢ)ᵖ = ∑ cᵢᵖ ⊗ aᵢᵖ`. -/
theorem frobSpan_bcIdeal (p : ℕ) [Fact p.Prime] [CharP (L ⊗[k] R) p] (A : Ideal R) :
    frobSpan p ((bcIdeal k L A).restrictScalars L) =
      (frobSpan p (A.restrictScalars k)).baseChange L := by
  refine le_antisymm ((frobSpan_le_iff p).mpr fun x hx => ?_) ?_
  · refine baseChange_induction
      (P := fun x => x ^ p ∈ (frobSpan p (A.restrictScalars k)).baseChange L)
      (fun c a ha => ?_) (fun x y hx hy => ?_) (mem_bcIdeal.mp hx)
    · rw [Algebra.TensorProduct.tmul_pow]
      exact tmul_mem_baseChange_of_mem _ (pow_mem_frobSpan p ha)
    · rw [add_pow_char]
      exact add_mem hx hy
  · rw [Submodule.baseChange_le_iff_le_comap, frobSpan_le_iff]
    intro a ha
    have h : (1 : L) ⊗ₜ[k] (a ^ p) = ((1 : L) ⊗ₜ[k] a) ^ p := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow]
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply, h]
    exact pow_mem_frobSpan p (tmul_mem_bcIdeal 1 ha)

omit [FiniteDimensional k R] in
/-- `dim_L F(A ⊗ L) = dim_k F(A)` (the paper's `dim B = dim_k F(N)`). -/
theorem finrank_frobSpan_bcIdeal (p : ℕ) [Fact p.Prime] [CharP (L ⊗[k] R) p] (A : Ideal R) :
    finrank L (frobSpan p ((bcIdeal k L A).restrictScalars L)) =
      finrank k (frobSpan p (A.restrictScalars k)) := by
  rw [frobSpan_bcIdeal, finrank_baseChange_eq]

end Ideal

section Derivation

variable {L}

theorem rTensor_leibniz (D : Derivation k L L) (x y : L ⊗[k] R) :
    D.toLinearMap.rTensor R (x * y) =
      x • D.toLinearMap.rTensor R y + y • D.toLinearMap.rTensor R x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, map_add, add_smul, smul_add]
    abel
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      rw [mul_add, map_add, h₁, h₂, map_add, smul_add, add_smul]
      abel
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,
        add_tmul, mul_comm d b]

/-- The derivation `D ⊗ id` of `L ⊗[k] R` induced by a derivation `D` of `L`. -/
noncomputable def tensorDeriv (D : Derivation k L L) : Derivation k (L ⊗[k] R) (L ⊗[k] R) :=
  Derivation.mk' (D.toLinearMap.rTensor R) (rTensor_leibniz D)

theorem tensorDeriv_tmul (D : Derivation k L L) (c : L) (x : R) :
    tensorDeriv D (c ⊗ₜ[k] x) = D c ⊗ₜ x := by
  rw [tensorDeriv, Derivation.coe_mk', LinearMap.rTensor_tmul, Derivation.coeFn_coe]

theorem tensorDeriv_algebraMap (D : Derivation k L L) (c : L) :
    tensorDeriv (R := R) D (algebraMap L (L ⊗[k] R) c) = algebraMap L (L ⊗[k] R) (D c) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, tensorDeriv_tmul]

theorem tensorDeriv_mem (D : Derivation k L L) {V : Submodule k R} {z : L ⊗[k] R}
    (hz : z ∈ V.baseChange L) : tensorDeriv D z ∈ V.baseChange L :=
  baseChange_induction (P := fun z => tensorDeriv D z ∈ V.baseChange L)
    (fun c v hv => by rw [tensorDeriv_tmul]; exact tmul_mem_baseChange_of_mem _ hv)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) hz

end Derivation

end Papers.arxiv_2612_28571
