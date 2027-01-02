/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeterministicBlockAlgebra
import Mathlib.Tactic

/-! # Operator norm of the deterministic Gaussian block representation -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix
open scoped Matrix.Norms.L2Operator

/-- In positive dimensions one copy of each sample and feature block recovers
the element of the coefficient algebra. -/
theorem noiseBlockMatrix_injective (m p q : ℕ) (hm : 0 < m) (hp : 0 < p)
    (hq : 0 < q) {𝕜 : Type*} [RCLike 𝕜] :
    Function.Injective (noiseBlockMatrix (𝕜 := 𝕜) m p q) := by
  classical
  intro a b h
  let i : Fin m := ⟨0,hm⟩
  let j : Fin p := ⟨0,hp⟩
  let k : Fin q := ⟨0,hq⟩
  let row (r : Fin 2) : (Fin m ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) :=
    if r = 0 then .inl (.inl i) else .inl (.inr i)
  apply Prod.ext
  · ext r s
    have hrs := congrArg (fun M ↦ M (row r) (row s)) h
    fin_cases r <;> fin_cases s <;> simpa [row, noiseBlockMatrix, fromBlocks] using hrs
  · apply Prod.ext
    · simpa [noiseBlockMatrix, fromBlocks] using
        congrArg (fun M ↦ M (.inr (.inl j)) (.inr (.inl j))) h
    · simpa [noiseBlockMatrix, fromBlocks] using
        congrArg (fun M ↦ M (.inr (.inr k)) (.inr (.inr k))) h

private theorem le_of_square_comparison {T : Type*} (f g : T → ℝ) (s : T → T)
    (hg : ∀ x, 0 ≤ g x) (hfs : ∀ x, f (s x) = (f x)^2)
    (hgs : ∀ x, g (s x) = (g x)^2) (C : ℝ) (h : ∀ x, f x ≤ C*g x) (x : T) :
    f x ≤ g x := by
  have hit (n : ℕ) (y : T) : (f y)^(2^n) ≤ C*(g y)^(2^n) := by
    induction n generalizing y with
    | zero => simpa using h y
    | succ n ih => simpa only [hfs, hgs, ← pow_mul, Nat.pow_succ'] using ih (s y)
  by_contra! hlt
  obtain hgx | hgx := (hg x).eq_or_lt
  · have hzero := h x
    rw [← hgx, mul_zero] at hzero
    exact hzero.not_gt (hgx.trans_lt hlt)
  · have hr := (one_lt_div hgx).mpr hlt
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hr
    have hn' := hn.trans_le (pow_le_pow_right₀ hr.le n.lt_two_pow_self.le)
    rw [div_pow] at hn'
    exact ((lt_div_iff₀ (pow_pos hgx _)).mp hn').not_ge (hit n x)

private theorem norm_map_of_injective {𝕜 A B : Type*} [RCLike 𝕜]
    [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra 𝕜 A] [FiniteDimensional 𝕜 A]
    [NormedRing B] [StarRing B] [CStarRing B] [NormedAlgebra 𝕜 B] [FiniteDimensional 𝕜 B]
    (f : A →ₗ[𝕜] B) (hi : Function.Injective f)
    (hs : ∀ a, f (star a * a) = star (f a) * f a) (a : A) :
    ‖f a‖ = ‖a‖ := by
  let G := f.leftInverse
  have hG (z : A) : G (f z) = z := f.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) z
  have h₁ (z : A) : ‖star z * z‖ = ‖z‖^2 := by rw [CStarRing.norm_star_mul_self, sq]
  have h₂ (z : A) : ‖f (star z * z)‖ = ‖f z‖^2 := by
    rw [hs, CStarRing.norm_star_mul_self, sq]
  apply le_antisymm
  · exact le_of_square_comparison _ _ _ norm_nonneg h₂ h₁ ‖f.toContinuousLinearMap‖
      f.toContinuousLinearMap.le_opNorm a
  · apply le_of_square_comparison _ _ _ (fun z ↦ norm_nonneg (f z)) h₁ h₂
      ‖G.toContinuousLinearMap‖ _ a
    intro z
    simpa only [LinearMap.coe_toContinuousLinearMap', hG] using G.toContinuousLinearMap.le_opNorm (f z)

/-- The operator norm of the padded deterministic matrix equals the maximum
of the norm of its two-by-two sample coefficient and its two scalar norms. -/
theorem noiseBlockMatrix_norm (m p q : ℕ) (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    {𝕜 : Type*} [RCLike 𝕜] (a : NoiseBlock 𝕜) : ‖noiseBlockMatrix m p q a‖ = ‖a‖ := by
  let f := noiseBlockHom m p q 𝕜
  have hi : Function.Injective f := by
    intro b c h
    exact noiseBlockMatrix_injective m p q hm hp hq (by simpa only [f, noiseBlockHom_apply] using h)
  have hs (b : NoiseBlock 𝕜) : f (star b) = star (f b) := by
    simpa only [f, noiseBlockHom_apply] using noiseBlockMatrix_star m p q b
  have hsq (b : NoiseBlock 𝕜) : f (star b * b) = star (f b) * f b := by rw [map_mul, hs]
  simpa only [AlgHom.toLinearMap_apply, f, noiseBlockHom_apply] using
    norm_map_of_injective f.toLinearMap hi hsq a

/-- The constant norm is the largest of the three coefficient norms. -/
theorem noiseBlockMatrix_norm_eq_max (m p q : ℕ) (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    {𝕜 : Type*} [RCLike 𝕜] (a : NoiseBlock 𝕜) :
    ‖noiseBlockMatrix m p q a‖ = max ‖a.1‖ (max ‖a.2.1‖ ‖a.2.2‖) :=
  noiseBlockMatrix_norm m p q hm hp hq a

/-- Extending an arbitrary feature matrix by zero on the sample coordinates
preserves its Euclidean operator norm, also when a coordinate space is empty. -/
theorem norm_featurePadding (S : Type*) [Fintype S] [DecidableEq S] {F 𝕜 : Type*}
    [Fintype F] [DecidableEq F] [RCLike 𝕜] (H : Matrix F F 𝕜) :
    ‖(fromBlocks 0 0 0 H : Matrix (S ⊕ F) (S ⊕ F) 𝕜)‖ = ‖H‖ := by
  let f : Matrix F F 𝕜 →ₗ[𝕜] Matrix (S ⊕ F) (S ⊕ F) 𝕜 :=
    { toFun := fun A ↦ fromBlocks 0 0 0 A
      map_add' := by
        intro A B
        ext (i|i) (j|j) <;> simp [fromBlocks]
      map_smul' := by
        intro r A
        ext (i|i) (j|j) <;> simp [fromBlocks] }
  have hi : Function.Injective f := by
    intro A B h
    ext i j
    exact congrArg (fun M ↦ M (.inr i) (.inr j)) h
  apply norm_map_of_injective f hi _ H
  intro A
  change fromBlocks 0 0 0 (Aᴴ * A) =
    (fromBlocks 0 0 0 A : Matrix (S ⊕ F) (S ⊕ F) 𝕜)ᴴ * fromBlocks 0 0 0 A
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

end Papers.arxiv_2612_50207.SphericalDesign
