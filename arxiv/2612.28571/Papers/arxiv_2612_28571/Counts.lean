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

public import Papers.arxiv_2612_28571.Count
public import Papers.arxiv_2612_28571.KerLemma
import Mathlib.Algebra.CharP.Lemmas

/-!
# Lemma 1.4 and the inequality `(+,+)` (abstract form)

Notation of the paper, for an ideal `A` of a finite-dimensional commutative `K`-algebra `R` of
characteristic `p` and `u ∈ A`: `T` is multiplication by `u`, `U = T^{p-1}`, `s = uᵖ`,
`B = F(A)`, `S = Soc(A)`, `Z = {z ∈ A : zᵖ ∈ S}`, `E = B ∩ S ∩ sA`,
`d = dim (B/sB)`, `e = dim (E/(E ∩ sB))` and `h_j = dim (T^j A / T^{j+1} A)`.

* `lemma_1_4_le`: `h_j ≥ d` for `0 ≤ j ≤ p - 2`.
* `finrank_frobSpan_sup_le`: the inequality `(+)`, `dim (L/sA) ≥ dim ((F(Z) + sA)/sA)` with
  `L = UZ + sA`, in the equivalent form `dim (F(Z) + sA) ≤ dim L`.
* `lemma_1_4_last`: `h_{p-1} ≥ d - e`, stated additively as `d ≤ h_{p-1} + e`.
* `plus_plus`: the inequality `(+,+)`, `n - dim sA ≥ pd - e`, stated additively as
  `pd + dim sA ≤ n + e`.

The derivations `D_x` are abstracted by the hypothesis that every `x ∈ A` admits an
`Admissible` derivation `D` with `D u = x`.
-/

public section

namespace Papers.arxiv_2612_28571

open Module Submodule

section Helpers

variable {K k₀ R : Type*} [Field K] [CommRing k₀] [CommRing R] [Algebra K R] [Algebra k₀ R]
variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

omit hp [CharP R p] in
/-- If `uV ⊆ V`, then `uᵖ F(V) ⊆ F(V)`. -/
theorem mulSub_pow_frobSpan_le {u : R} {V : Submodule K R} (hu : ∀ v ∈ V, u * v ∈ V) :
    mulSub (u ^ p) (frobSpan p V) ≤ frobSpan p V := by
  rw [mulSub_eq_map, frobSpan_eq_span, map_span_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [LinearMap.mulLeft_apply, ← mul_pow, ← frobSpan_eq_span]
  exact pow_mem_frobSpan p (hu v hv)

omit hp [CharP R p] in
theorem mulSub_pow_succ_le (A : Ideal R) (u : R) (j : ℕ) :
    mulSub (u ^ (j + 1)) (A.restrictScalars K) ≤ mulSub (u ^ j) (A.restrictScalars K) := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
  rw [pow_succ, mul_assoc]
  exact mul_mem_mulSub _ (A.mul_mem_left u ha)

omit hp [CharP R p] in
theorem mulSub_le_ideal (A : Ideal R) {u : R} (hu : u ∈ A) (V : Submodule K R) :
    mulSub u V ≤ A.restrictScalars K := by
  intro y hy
  obtain ⟨a, -, rfl⟩ := mem_mulSub.mp hy
  exact A.mul_mem_right a hu

omit hp [CharP R p] in
/-- `D (c • w) = c • D w + c' • w` when `D c = c'`. -/
theorem derivation_smul {D : Derivation k₀ R R} {c c' : K}
    (hc : D (algebraMap K R c) = algebraMap K R c') (w : R) : D (c • w) = c • D w + c' • w := by
  rw [Algebra.smul_def c w, Algebra.smul_def c (D w), Algebra.smul_def c' w, Derivation.leibniz,
    hc, smul_eq_mul, smul_eq_mul, mul_comm w]

omit hp in
/-- A derivation preserving `A` and `K` preserves `sA + span P` for any set `P` of `p`-th
powers. -/
theorem derivation_mem_sup_span {A : Ideal R} {u : R} (D : Derivation k₀ R R)
    (hA : ∀ a ∈ A, D a ∈ A) (hK : ∀ c : K, ∃ c', D (algebraMap K R c) = algebraMap K R c')
    {P : Set R} (hP : ∀ w ∈ P, ∃ z, z ^ p = w) {m : R}
    (hm : m ∈ mulSub (u ^ p) (A.restrictScalars K) ⊔ span K P) :
    D m ∈ mulSub (u ^ p) (A.restrictScalars K) ⊔ span K P := by
  obtain ⟨y, hy, w, hw, rfl⟩ := mem_sup.mp hm
  clear hm
  rw [map_add]
  refine add_mem (mem_sup_left ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
    rw [Derivation.leibniz, derivation_pow_char, smul_zero, add_zero, smul_eq_mul]
    exact mul_mem_mulSub _ (hA a ha)
  · induction hw using span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hP x hx
      rw [derivation_pow_char]
      exact zero_mem _
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | smul c x hx' hx =>
      obtain ⟨c', hc'⟩ := hK c
      rw [derivation_smul hc']
      exact add_mem (smul_mem _ _ hx) (smul_mem _ _ (mem_sup_right hx'))

end Helpers

section Lemma14

variable (K : Type*) {k₀ R : Type*} [Field K] [CommRing k₀] [CommRing R] [Algebra K R]
variable [Algebra k₀ R] [FiniteDimensional K R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
variable (A : Ideal R) {u : R}

/-- **Lemma 1.4**, first claim: `h_j ≥ d` for `0 ≤ j ≤ p - 2`, where
`d = dim (F(A)/uᵖF(A))` and `h_j = dim (u^j A / u^{j+1} A)`. -/
theorem lemma_1_4_le (hu : u ∈ A) (hD : ∀ x ∈ A, ∃ D : Derivation k₀ R R, D u = x) {j : ℕ}
    (hj : j ≤ p - 2) :
    relDim (frobSpan p (A.restrictScalars K))
        (mulSub (u ^ p) (frobSpan p (A.restrictScalars K))) ≤
      relDim (mulSub (u ^ j) (A.restrictScalars K))
        (mulSub (u ^ (j + 1)) (A.restrictScalars K)) := by
  set A' := A.restrictScalars K
  set B := frobSpan p A'
  set V := mulSub u A' ⊔ (A' ⊓ LinearMap.ker (LinearMap.mulLeft K (u ^ j)))
  have hsB : mulSub (u ^ p) B ≤ B := mulSub_pow_frobSpan_le p fun v hv => A.mul_mem_left u hv
  have hpow : ∀ v ∈ V, v ^ p ∈ mulSub (u ^ p) B := by
    intro v hv
    obtain ⟨y, hy, k, hk, rfl⟩ := mem_sup.mp hv
    obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
    obtain ⟨hkA, hkj⟩ := mem_inf.mp hk
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hkj
    obtain ⟨D, hDu⟩ := hD k hkA
    have hk0 : k ^ p = 0 := pow_eq_zero_of_mul_eq_zero p D hDu (by
      rw [show p - 2 = p - 2 - j + j by omega, pow_add, mul_assoc, hkj, mul_zero])
    rw [add_pow_char, hk0, add_zero, mul_pow]
    exact mul_mem_mulSub _ (pow_mem_frobSpan p ha)
  have h1 : finrank K ↥(B ⊔ mulSub (u ^ p) B) + finrank K V ≤
      finrank K A' + finrank K ↥(mulSub (u ^ p) B) :=
    count p (sup_le (mulSub_le_ideal A hu A') inf_le_left) hpow
  rw [sup_eq_left.mpr hsB] at h1
  have h2 : finrank K (mulSub (u ^ (j + 1)) A') +
      finrank K ↥(A' ⊓ LinearMap.ker (LinearMap.mulLeft K (u ^ j))) ≤ finrank K V := by
    refine finrank_add_finrank_le_of_map (LinearMap.mulLeft K (u ^ j)) (fun y hy => ?_)
      (le_inf le_sup_right inf_le_right)
    obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
    refine mem_map.mpr ⟨u * a, mem_sup_left (mul_mem_mulSub u ha), ?_⟩
    rw [LinearMap.mulLeft_apply, ← mul_assoc, ← pow_succ]
  have h3 : finrank K ↥(mulSub (u ^ j) A') +
      finrank K ↥(A' ⊓ LinearMap.ker (LinearMap.mulLeft K (u ^ j))) = finrank K A' := by
    rw [mulSub_eq_map]
    exact finrank_map_add_finrank_inf_ker _ _
  have h4 : relDim B (mulSub (u ^ p) B) + finrank K ↥(mulSub (u ^ p) B) = finrank K B :=
    relDim_add_finrank_of_le hsB
  have h5 : relDim (mulSub (u ^ j) A') (mulSub (u ^ (j + 1)) A') +
      finrank K ↥(mulSub (u ^ (j + 1)) A') = finrank K ↥(mulSub (u ^ j) A') :=
    relDim_add_finrank_of_le (mulSub_pow_succ_le A u j)
  omega

/-- The abstract form of `(+)`: if `sA ⊆ M ⊆ (F(Z) + sA) ∩ (UZ + sA)` and `zᵖ ∈ M` whenever
`z ∈ Z` and `Uz ∈ M`, then `dim (F(Z) + sA) ≤ dim (UZ + sA)`. -/
theorem finrank_frobSpan_sup_le {Z sA M : Submodule K R} (U : R) (hsAM : sA ≤ M)
    (hMC : M ≤ frobSpan p Z ⊔ sA) (hML : M ≤ mulSub U Z ⊔ sA)
    (hH : ∀ z ∈ Z, U * z ∈ M → z ^ p ∈ M) :
    finrank K ↥(frobSpan p Z ⊔ sA) ≤ finrank K ↥(mulSub U Z ⊔ sA) := by
  have hHM : ∀ h ∈ Z ⊓ M.comap (LinearMap.mulLeft K U), h ^ p ∈ M := by
    intro h hh
    obtain ⟨hz, hm⟩ := mem_inf.mp hh
    exact hH h hz hm
  have h1 := count p inf_le_left hHM
  rw [le_antisymm (sup_le le_sup_left hMC) (sup_le_sup_left hsAM _)] at h1
  have h2 : finrank K ↥(mulSub U Z ⊓ M) +
      finrank K ↥(Z ⊓ LinearMap.ker (LinearMap.mulLeft K U)) ≤
        finrank K ↥(Z ⊓ M.comap (LinearMap.mulLeft K U)) := by
    refine finrank_add_finrank_le_of_map (LinearMap.mulLeft K U) (fun y hy => ?_)
      (fun z hz => ?_)
    · obtain ⟨hy1, hy2⟩ := mem_inf.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_mulSub.mp hy1
      exact mem_map.mpr ⟨z, mem_inf.mpr ⟨hz, hy2⟩, rfl⟩
    · obtain ⟨hz1, hz2⟩ := mem_inf.mp hz
      refine mem_inf.mpr ⟨mem_inf.mpr ⟨hz1, ?_⟩, hz2⟩
      rw [mem_comap, LinearMap.mem_ker.mp hz2]
      exact M.zero_mem
  have h3 := finrank_map_add_finrank_inf_ker (LinearMap.mulLeft K U) Z
  rw [← mulSub_eq_map] at h3
  have h4 := finrank_sup_add_finrank_inf_eq (mulSub U Z) M
  have h5 : finrank K ↥(mulSub U Z ⊔ M) ≤ finrank K ↥(mulSub U Z ⊔ sA) :=
    finrank_mono (sup_le le_sup_left hML)
  omega

omit [FiniteDimensional K R] in
variable (u) in
/-- `L = UZ + sA`, with `U = u^{p-1}` and `s = uᵖ`. -/
def lSub : Submodule K R :=
  mulSub (u ^ (p - 1)) (zSub K p A) ⊔ mulSub (u ^ p) (A.restrictScalars K)

omit [FiniteDimensional K R] in
variable (u) in
/-- `M = sA + span {zᵖ : z ∈ Z, zᵖ ∈ L}`. -/
def mSub : Submodule K R :=
  mulSub (u ^ p) (A.restrictScalars K) ⊔
    span K {w | ∃ z ∈ zSub K p A, z ^ p = w ∧ w ∈ lSub K p A u}

omit [FiniteDimensional K R] in
variable (u) in
theorem lSub_eq :
    lSub K p A u = mulSub (u ^ (p - 1)) (zSub K p A) ⊔ mulSub (u ^ p) (A.restrictScalars K) := by
  rw [lSub]

omit [FiniteDimensional K R] in
variable (u) in
theorem mSub_eq : mSub K p A u = mulSub (u ^ p) (A.restrictScalars K) ⊔
    span K {w | ∃ z ∈ zSub K p A, z ^ p = w ∧ w ∈ lSub K p A u} := by
  rw [mSub]

omit [FiniteDimensional K R] in
variable (u) in
theorem mSub_le_lSub : mSub K p A u ≤ lSub K p A u := by
  rw [mSub_eq]
  refine sup_le ?_ (span_le.mpr ?_)
  · rw [lSub_eq]
    exact le_sup_right
  · rintro w ⟨z, -, -, hw⟩
    exact hw

omit [FiniteDimensional K R] in
variable (u) in
theorem mSub_le_frobSpan :
    mSub K p A u ≤ frobSpan p (zSub K p A) ⊔ mulSub (u ^ p) (A.restrictScalars K) := by
  rw [mSub_eq]
  refine sup_le le_sup_right (span_le.mpr ?_)
  rintro w ⟨z, hz, rfl, -⟩
  exact mem_sup_left (pow_mem_frobSpan p hz)

omit [FiniteDimensional K R] in
/-- The key step of `(+)`: if `z ∈ Z` and `Uz ∈ M`, then `zᵖ = U D^{p-1} z - D^{p-1}(Uz) ∈ L`
by `(†)`, hence `zᵖ ∈ M`. -/
theorem pow_mem_mSub (hD : ∀ x ∈ A, ∃ D : Derivation k₀ R R, Admissible K p A u x D) {z : R}
    (hz : z ∈ zSub K p A) (hUz : u ^ (p - 1) * z ∈ mSub K p A u) : z ^ p ∈ mSub K p A u := by
  obtain ⟨hzA, -⟩ := (mem_zSub K p).mp hz
  obtain ⟨D, hadm⟩ := hD z hzA
  have hZ : Set.MapsTo D (zSub K p A) (zSub K p A) := fun y hy => hadm.map_zSub y hy
  have hM : Set.MapsTo D (mSub K p A u) (mSub K p A u) := by
    intro m hm
    have hm' : m ∈ mSub K p A u := hm
    rw [mSub_eq] at hm'
    have hP : ∀ w ∈ {w | ∃ z ∈ zSub K p A, z ^ p = w ∧ w ∈ lSub K p A u}, ∃ z, z ^ p = w := by
      intro w hw
      obtain ⟨y, -, hyw, -⟩ := hw
      exact ⟨y, hyw⟩
    have h := derivation_mem_sup_span p D hadm.map_ideal hadm.map_scalar hP hm'
    rw [← mSub_eq] at h
    exact h
  have hd := dagger p D u
  rw [hadm.map_u, iterate_prime_apply p D u, hadm.map_u] at hd
  have hzp : z ^ p = u ^ (p - 1) * (⇑D)^[p - 1] z - (⇑D)^[p - 1] (u ^ (p - 1) * z) := by
    rw [hd, sub_sub_cancel]
  have hL : z ^ p ∈ lSub K p A u := by
    rw [hzp]
    refine sub_mem ?_ (mSub_le_lSub K p A u (hM.iterate (p - 1) hUz))
    rw [lSub_eq]
    exact mem_sup_left (mul_mem_mulSub _ (hZ.iterate (p - 1) hz))
  rw [mSub_eq]
  exact mem_sup_right (subset_span ⟨z, hz, rfl, hL⟩)

omit [FiniteDimensional K R] in
theorem zSub_le_restrictScalars : zSub K p A ≤ A.restrictScalars K := fun z hz => by
  obtain ⟨h, -⟩ := (mem_zSub K p).mp hz
  exact h

/-- The inequality `(+)`: `dim (F(Z) + sA) ≤ dim L`. -/
theorem finrank_frobSpan_zSub_sup_le
    (hD : ∀ x ∈ A, ∃ D : Derivation k₀ R R, Admissible K p A u x D) :
    finrank K ↥(frobSpan p (zSub K p A) ⊔ mulSub (u ^ p) (A.restrictScalars K)) ≤
      finrank K ↥(lSub K p A u) := by
  rw [lSub_eq K p A u]
  refine finrank_frobSpan_sup_le K p (u ^ (p - 1)) (M := mSub K p A u) ?_
    (mSub_le_frobSpan K p A u) ((mSub_le_lSub K p A u).trans (lSub_eq K p A u).le)
    fun z hz h => pow_mem_mSub K p A hD hz h
  rw [mSub_eq]
  exact le_sup_left

/-- Multiplication by `U = u^{p-1}` maps `V = Z + uA` onto a space containing `L`, and its
kernel on `A` lies in `Z`; hence `dim L + dim (A ∩ ker U) ≤ dim V`. -/
theorem finrank_lSub_add_finrank_ker_le
    (hD : ∀ x ∈ A, ∃ D : Derivation k₀ R R, Admissible K p A u x D) :
    finrank K ↥(lSub K p A u) +
        finrank K ↥(A.restrictScalars K ⊓ LinearMap.ker (LinearMap.mulLeft K (u ^ (p - 1)))) ≤
      finrank K ↥(zSub K p A ⊔ mulSub u (A.restrictScalars K)) := by
  have hpU : u ^ (p - 1) * u = u ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  refine finrank_add_finrank_le_of_map (LinearMap.mulLeft K (u ^ (p - 1))) ?_ ?_
  · rw [lSub_eq K p A u]
    refine sup_le ?_ fun y hy => ?_
    · rw [mulSub_eq_map]
      exact map_mono le_sup_left
    · obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
      refine mem_map.mpr ⟨u * a, mem_sup_right (mul_mem_mulSub u ha), ?_⟩
      rw [LinearMap.mulLeft_apply, ← mul_assoc, hpU]
  · refine le_inf (fun x hx => ?_) inf_le_right
    obtain ⟨hxA, hxk⟩ := mem_inf.mp hx
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hxk
    exact mem_sup_left (mem_zSub_of_mul_eq_zero (K := K) p A
      (fun a ha => (hD a ha).imp fun D h => h.map_u) hxA hxk)

/-- The counting principle applied to `V = Z + uA ⊆ A`, using `(z + ua)ᵖ = zᵖ + uᵖaᵖ`. -/
theorem finrank_frobSpan_add_finrank_le (hu : u ∈ A) :
    finrank K ↥(frobSpan p (A.restrictScalars K)) +
        finrank K ↥(zSub K p A ⊔ mulSub u (A.restrictScalars K)) ≤
      finrank K (A.restrictScalars K) + finrank K ↥(frobSpan p (zSub K p A) ⊔
        mulSub (u ^ p) (frobSpan p (A.restrictScalars K))) := by
  have hZA := zSub_le_restrictScalars K p A
  have hVpow : ∀ v ∈ zSub K p A ⊔ mulSub u (A.restrictScalars K), v ^ p ∈
      frobSpan p (zSub K p A) ⊔ mulSub (u ^ p) (frobSpan p (A.restrictScalars K)) := by
    intro v hv
    obtain ⟨z, hz, y, hy, rfl⟩ := mem_sup.mp hv
    obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
    rw [add_pow_char, mul_pow]
    exact add_mem_sup (pow_mem_frobSpan p hz) (mul_mem_mulSub _ (pow_mem_frobSpan p ha))
  have h := count p (sup_le hZA (mulSub_le_ideal A hu _)) hVpow
  rwa [sup_eq_left.mpr (sup_le (frobSpan_mono p hZA)
    (mulSub_pow_frobSpan_le p fun v hv => A.mul_mem_left u hv))] at h

/-- A modular-law estimate: if `sB ⊆ sA` and `C ∩ sA ⊆ E`, then
`dim (C ∩ sA) + dim (E ∩ sB) ≤ dim E + dim (C ∩ sB)`. -/
theorem finrank_inf_add_finrank_inf_le {C sA sB E : Submodule K R}
    (hsB : sB ≤ sA) (hC : C ⊓ sA ≤ E) :
    finrank K ↥(C ⊓ sA) + finrank K ↥(E ⊓ sB) ≤ finrank K E + finrank K ↥(C ⊓ sB) := by
  have h := finrank_add_finrank_inf_le sB hC
  rwa [inf_assoc C sA sB, inf_eq_right.mpr hsB] at h

/-- **Lemma 1.4**, second claim: `h_{p-1} ≥ d - e`, stated as `d ≤ h_{p-1} + e`, where
`e = dim (E/(E ∩ sB))` and `E = F(A) ∩ Soc(A) ∩ sA`. -/
theorem lemma_1_4_last (hu : u ∈ A)
    (hD : ∀ x ∈ A, ∃ D : Derivation k₀ R R, Admissible K p A u x D) :
    relDim (frobSpan p (A.restrictScalars K))
        (mulSub (u ^ p) (frobSpan p (A.restrictScalars K))) ≤
      relDim (mulSub (u ^ (p - 1)) (A.restrictScalars K))
          (mulSub (u ^ (p - 1 + 1)) (A.restrictScalars K)) +
        relDim (frobSpan p (A.restrictScalars K) ⊓ soc K A ⊓
            mulSub (u ^ p) (A.restrictScalars K))
          (mulSub (u ^ p) (frobSpan p (A.restrictScalars K))) := by
  rw [Nat.sub_add_cancel hp.out.one_le]
  have F1 := finrank_frobSpan_zSub_sup_le K p A hD
  have F2 := finrank_lSub_add_finrank_ker_le K p A hD
  have F4 := finrank_frobSpan_add_finrank_le K p A hu
  have hZA := zSub_le_restrictScalars K p A
  set A' := A.restrictScalars K
  set Z := zSub K p A
  set B := frobSpan p A'
  set C := frobSpan p Z
  set sA := mulSub (u ^ p) A'
  set sB := mulSub (u ^ p) B
  set E := B ⊓ soc K A ⊓ sA
  have hBA : B ≤ A' := (frobSpan_le_iff p).mpr fun a ha => A.pow_mem_of_mem ha p hp.out.pos
  have hsB : sB ≤ B := mulSub_pow_frobSpan_le p fun v hv => A.mul_mem_left u hv
  have hCS : C ≤ soc K A := (frobSpan_le_iff p).mpr fun z hz => by
    obtain ⟨-, h⟩ := (mem_zSub K p).mp hz
    exact h
  have hpU : u ^ (p - 1) * u = u ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  have hsAUA : sA ≤ mulSub (u ^ (p - 1)) A' := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_mulSub.mp hy
    rw [← hpU, mul_assoc]
    exact mul_mem_mulSub _ (A.mul_mem_left u ha)
  have F3 : finrank K ↥(mulSub (u ^ (p - 1)) A') +
      finrank K ↥(A' ⊓ LinearMap.ker (LinearMap.mulLeft K (u ^ (p - 1)))) = finrank K A' := by
    rw [mulSub_eq_map]
    exact finrank_map_add_finrank_inf_ker _ _
  have F5a := finrank_sup_add_finrank_inf_eq C sA
  have F5b := finrank_sup_add_finrank_inf_eq C sB
  have F6 := finrank_inf_add_finrank_inf_le K (C := C) (sA := sA) (sB := sB) (E := E)
    (mulSub_mono _ hBA)
    (le_inf (le_inf (inf_le_left.trans (frobSpan_mono p hZA)) (inf_le_left.trans hCS))
      inf_le_right)
  have F7a : relDim (mulSub (u ^ (p - 1)) A') sA + finrank K sA =
      finrank K ↥(mulSub (u ^ (p - 1)) A') := relDim_add_finrank_of_le hsAUA
  have F7b : relDim B sB + finrank K sB = finrank K B := relDim_add_finrank_of_le hsB
  have F7c : relDim E sB + finrank K ↥(E ⊓ sB) = finrank K E := relDim_add_finrank_inf E sB
  omega

/-- The inequality `(+,+)`: `n - dim sA = ∑ⱼ h_j ≥ pd - e`, in the additive form
`pd + dim sA ≤ n + e`. -/
theorem plus_plus (hu : u ∈ A)
    (hD : ∀ x ∈ A, ∃ D : Derivation k₀ R R, Admissible K p A u x D) :
    p * relDim (frobSpan p (A.restrictScalars K))
          (mulSub (u ^ p) (frobSpan p (A.restrictScalars K))) +
        finrank K ↥(mulSub (u ^ p) (A.restrictScalars K)) ≤
      finrank K ↥(A.restrictScalars K) +
        relDim (frobSpan p (A.restrictScalars K) ⊓ soc K A ⊓
            mulSub (u ^ p) (A.restrictScalars K))
          (mulSub (u ^ p) (frobSpan p (A.restrictScalars K))) := by
  have hD' : ∀ x ∈ A, ∃ D : Derivation k₀ R R, D u = x :=
    fun x hx => (hD x hx).imp fun D h => h.map_u
  have hlast := lemma_1_4_last K p A hu hD
  have h3 := relDim_add_finrank_of_le (mulSub_pow_succ_le (K := K) A u (p - 1))
  rw [Nat.sub_add_cancel hp.out.one_le] at hlast
  rw [Nat.sub_add_cancel hp.out.one_le] at h3
  set A' := A.restrictScalars K
  set d := relDim (frobSpan p A') (mulSub (u ^ p) (frobSpan p A'))
  have h0 : finrank K ↥(mulSub (u ^ 0) A') = finrank K A' := by
    rw [pow_zero, mulSub_eq_map, LinearMap.mulLeft_one, map_id]
  have key : ∀ k ≤ p - 1, k * d + finrank K ↥(mulSub (u ^ k) A') ≤ finrank K A' := by
    intro k
    induction k with
    | zero =>
      intro _
      omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : d ≤ relDim (mulSub (u ^ k) A') (mulSub (u ^ (k + 1)) A') :=
        lemma_1_4_le K p A hu hD' (by omega)
      have h4 : relDim (mulSub (u ^ k) A') (mulSub (u ^ (k + 1)) A') +
          finrank K ↥(mulSub (u ^ (k + 1)) A') = finrank K ↥(mulSub (u ^ k) A') :=
        relDim_add_finrank_of_le (mulSub_pow_succ_le A u k)
      rw [add_one_mul]
      omega
  have hk := key (p - 1) le_rfl
  have h5 : (p - 1) * d + d = p * d := by
    rw [← add_one_mul, Nat.sub_add_cancel hp.out.one_le]
  omega

end Lemma14
end Papers.arxiv_2612_28571
