/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelReference

/-! The same projection polynomial is evaluated in the sampled bases and in
the reduced algebra. The sampled centered-word event gives their observed
entry comparison for all polynomials through the tested degree. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix
open FourierPencilComparison

variable {B J I Ω : Type*} [DecidableEq B] [Monoid J] [Fintype J] [DecidableEq J]
  [Fintype I]

open Classical in
/-- The sampled color projector conjugated into the basis indexed by the label. -/
@[expose] def sampledAtoms (U : B → Matrix I I ℂ) (color : B → I → Ω → J) (σ : I → Ω) (a : B × J) :
    Matrix I I ℂ :=
  U a.1 * diagonal (fun i => if color a.1 i (σ i) = a.2 then 1 else 0) * (U a.1)ᴴ

open Classical in
/-- The real-linear functional taking the $(i,j)$ entry of $(U_s)^* X U_t$. -/
@[expose] def entryObservation (U : B → Matrix I I ℂ) (s t : B) (i j : I) :
    Matrix I I ℂ →ₗ[ℝ] ℂ where
  toFun X := FourierWordProbability.observe U s t X i j
  map_add' x y := by simp [FourierWordProbability.observe,Matrix.mul_add,Matrix.add_mul]
  map_smul' r x := by simp [FourierWordProbability.observe]

omit [Monoid J] [Fintype J] in
open Classical in
theorem sampledAtoms_orthogonal (U : B → Matrix I I ℂ) (unitary : ∀ s, (U s)ᴴ * U s = 1)
    (color : B → I → Ω → J) (σ : I → Ω) (a b : B × J) (h : a.1 = b.1) :
    sampledAtoms U color σ a * sampledAtoms U color σ b =
      (if a=b then 1 else 0 : ℝ) • sampledAtoms U color σ a := by
  obtain ⟨s,k⟩ := a
  obtain ⟨t,l⟩ := b
  change s=t at h
  subst t
  let d := fun k : J => fun i => if color s i (σ i) = k then (1:ℂ) else 0
  change (U s * diagonal (d k) * (U s)ᴴ) * (U s * diagonal (d l) * (U s)ᴴ) = _
  have e : (U s * diagonal (d k) * (U s)ᴴ) * (U s * diagonal (d l) * (U s)ᴴ) =
      U s * (diagonal (d k) * diagonal (d l)) * (U s)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U s)ᴴ (U s),unitary,Matrix.one_mul]
  rw [e,diagonal_mul_diagonal]
  by_cases hk : k=l
  · subst l
    have m : (fun i => d k i * d k i) = d k := by
      funext i; by_cases h : color s i (σ i) = k <;> simp [d,h]
    rw [m]
    simp [sampledAtoms,d]
  · have m : (fun i => d k i * d l i) = 0 := by
      funext i; by_cases h : color s i (σ i) = k <;> simp [d,h,hk]
    rw [m,show diagonal (0:I→ℂ) = 0 from Matrix.diagonal_zero]
    simp [hk]

omit [DecidableEq B] [Monoid J] in
open Classical in
theorem sampledAtoms_center (p : ColorMass B J) (U : B → Matrix I I ℂ)
    (unitary : ∀ s, (U s)ᴴ * U s = 1) (color : B → I → Ω → J)
    (σ : I → Ω) (a : B × J) :
    FourierCenteredWords.centered (fun a : B×J => (p a.1).val a.2) (sampledAtoms U color σ) a =
      FourierWordProbability.letter U (fun a u z => indicatorCentered p a (color a.1 u z)) σ a := by
  let d := fun i => if color a.1 i (σ i)=a.2 then (1:ℂ) else 0
  let r := (p a.1).val a.2
  have hd : diagonal (fun i => (indicatorCentered p a (color a.1 i (σ i)) : ℂ)) =
      diagonal d - r • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases h' : color a.1 i (σ i) = a.2 <;> simp [indicatorCentered,d,r,h',Complex.real_smul]
    · simp [h]
  change _ = U a.1 * diagonal (fun i => (indicatorCentered p a (color a.1 i (σ i)) : ℂ)) * (U a.1)ᴴ
  rw [hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    (mul_eq_one_comm.mp (unitary a.1))]
  rfl

open Classical in
/-- The high-moment event for actual observed reduced-word entries yields the
correct free conditional comparison for any finite projection polynomial. -/
theorem observed_polynomial_comparison (p : ColorMass B J) (U : B → Matrix I I ℂ)
    (unitary : ∀ s, (U s)ᴴ * U s = 1) (color : B → I → Ω → J)
    (σ : I → Ω) (s t : B) (i j : I) (hk : 0 < (p s).val (color s i (σ i)))
    (poly : Terms B J) (K : ℕ) (deg : ∀ u ∈ poly, u.2.length ≤ K) {η : ℝ} (hη : 0 ≤ η)
    (good : ∀ w : List (B×J), (w.map Prod.fst).IsChain (· ≠ ·) → w.length≤K →
      ‖FourierWordProbability.observe U s t (FourierWordProbability.word U
        (fun a u z => indicatorCentered p a (color a.1 u z)) σ w) i j -
      FourierWordProbability.referenceEntry s t
        (fun a u z => indicatorCentered p a (color a.1 u z)) σ w i j‖ ≤ η) :
    ‖entryObservation U s t i j (eval (sampledAtoms U color σ) poly) -
      freeObservation p s t i j (color s i (σ i)) (eval (freeAtoms p) poly)‖ ≤
      FourierCenteredWords.mass poly * (2^K*η) := by
  let α := fun a : B×J => (p a.1).val a.2
  have ha (a : B×J) : α a ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨(p a.1).property.1 a.2,?_⟩
    rw [← (p a.1).property.2]
    exact Finset.single_le_sum (fun k _ => (p a.1).property.1 k) (Finset.mem_univ a.2)
  apply polynomial_error α ha _ _ (sampledAtoms_orthogonal U unitary color σ)
    (freeAtoms_orthogonal p) _ _ _ _ deg hη
  intro w hw hd
  have ref := referenceEntry_free p color σ s t w (by simpa [FourierCenteredWords.Reduced,
    List.isChain_map] using hw) i j hk
  rw [← ref]
  change ‖FourierWordProbability.observe U s t
    ((w.map (FourierCenteredWords.centered α (sampledAtoms U color σ))).prod) i j - _‖ ≤ η
  simp only [α,funext (sampledAtoms_center p U unitary color σ)]
  exact good w (by simpa [FourierCenteredWords.Reduced,List.isChain_map] using hw) hd

end FourierFreeModel

end

end Papers.fourier_ten_percent
