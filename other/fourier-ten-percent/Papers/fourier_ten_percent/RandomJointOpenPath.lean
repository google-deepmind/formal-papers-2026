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

public import Papers.fourier_ten_percent.RandomColorOpenPath

/-! Open matrix words when all bases at one numerical index read a single joint
color. Different indices are independent. Coordinates of a joint color may be
arbitrarily dependent, and every position has its own centered response. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomJointOpenPath
open Finset RandomColorOpenPath

private def liftedLaw {I Ω : Type*} [Fintype Ω] (P : Law I Ω) : Law (Unit × I) Ω :=
  ⟨fun x => P.p x.2, fun x => P.nonneg x.2, fun x => P.total x.2⟩

private def samples (I Ω : Type*) : (I → Ω) ≃ (Unit × I → Ω) where
  toFun σ x := σ x.2
  invFun τ i := τ ((),i)
  left_inv _ := rfl
  right_inv τ := by
    funext ⟨u,i⟩
    cases u
    rfl

private theorem lifted_mass {I Ω : Type*} [Fintype I] [Fintype Ω]
    (P : Law I Ω) (σ : I → Ω) : mass (liftedLaw P) (samples I Ω σ) = mass P σ := by
  classical
  simpa [mass,liftedLaw,samples] using
    (Equiv.uniqueProd I Unit).prod_comp (fun i => P.p i (σ i))

open Classical in
private theorem expectation_transfer {I Ω : Type*} [Fintype I] [Fintype Ω]
    (P : Law I Ω) (g : (Unit × I → Ω) → ℝ) :
    (∑ σ : I → Ω, mass P σ * g (samples I Ω σ)) =
      ∑ τ : Unit × I → Ω, mass (liftedLaw P) τ * g τ := by
  classical
  have eq := Fintype.sum_equiv (samples I Ω) (fun σ => mass P σ * g (samples I Ω σ))
    (fun τ => mass (liftedLaw P) τ * g τ) (fun σ => by rw [lifted_mass])
  refine eq.trans ?_
  exact Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)

open Classical in
private theorem event_transfer {I Ω : Type*} [Fintype I] [Fintype Ω]
    (P : Law I Ω) (event : (Unit × I → Ω) → Prop) :
    (∑ σ ∈ univ.filter (fun σ : I → Ω => event (samples I Ω σ)), mass P σ) =
      ∑ τ ∈ univ.filter event, mass (liftedLaw P) τ := by
  classical
  simp only [Finset.sum_filter]
  have eq := Fintype.sum_equiv (samples I Ω)
    (fun σ => if event (samples I Ω σ) then mass P σ else 0)
    (fun τ => if event τ then mass (liftedLaw P) τ else 0)
    (fun σ => by rw [lifted_mass])
  refine eq.trans ?_
  exact Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)

/-- A position can choose any function of the full tuple sampled at its site.
In particular, two positions in different bases read the same tuple at equal indices. -/
@[expose] def sitePathSum {A I Ω : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    (f : A → I → Ω → ℝ) (c : (A → I) → ℂ) (σ : I → Ω) : ℂ :=
  ∑ g : A → I, c g * (mono (fun a => f a (g a)) g σ : ℂ)

open Classical in
theorem absolute_moment {A I Ω : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law I Ω) (f : A → I → Ω → ℝ)
    (center : ∀ a i, ∑ ω, P.p i ω * f a i ω = 0)
    (bounded : ∀ a i ω, |f a i ω| ≤ 1)
    (c : (A → I) → ℂ) {M : ℝ} (pos : 0 ≤ M) (cap : ∀ g, ‖c g‖ ≤ M) (r : ℕ) :
    (∑ σ : I → Ω, mass P σ * ‖sitePathSum f c σ‖ ^ (2*r)) ≤
      (((r*Fintype.card A)^(2*r*Fintype.card A)*(Fintype.card I)^(r*Fintype.card A):ℕ):ℝ)*
        M^(2*r) := by
  classical
  have estimate := RandomColorOpenPath.absolute_moment (liftedLaw P) (fun _ : A => ()) f
    (fun a i => center a i) bounded c pos cap r
  refine (le_of_eq ?_).trans estimate
  have eq := expectation_transfer P (fun τ => ‖pathSum (fun _ : A => ()) f c τ‖ ^ (2*r))
  refine eq.trans ?_
  exact Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)

/-- The sampled matrix uses one joint color σ i at every occurrence of index i. -/
@[expose] def word {I Ω : Type*} [Fintype I] (edge : ℕ → Matrix I I ℂ)
    (f : ℕ → I → Ω → ℝ) (σ : I → Ω) (offset k : ℕ) : Matrix I I ℂ :=
  openWord edge (fun _ => ()) f (fun x => σ x.2) offset k

theorem word_zero {I Ω : Type*} [Fintype I] (edge : ℕ → Matrix I I ℂ)
    (f : ℕ → I → Ω → ℝ) (σ : I → Ω) (offset : ℕ) :
    word edge f σ offset 0 = edge offset := rfl

open Classical in
theorem word_succ {I Ω : Type*} [Fintype I] (edge : ℕ → Matrix I I ℂ)
    (f : ℕ → I → Ω → ℝ) (σ : I → Ω) (offset k : ℕ) :
    word edge f σ offset (k+1) =
      edge offset * Matrix.diagonal (fun i => (f offset i (σ i) : ℂ)) *
        word edge f σ (offset+1) k := rfl

theorem word_entry {I Ω : Type*} [Fintype I] (edge : ℕ → Matrix I I ℂ)
    (f : ℕ → I → Ω → ℝ) (σ : I → Ω) (offset k : ℕ) (i j : I) :
    word edge f σ offset k i j =
      sitePathSum (fun a : Fin k => f (offset+a)) (pathCoeff edge offset k i j) σ :=
  open_entry edge (fun _ => ()) f (samples I Ω σ) offset k i j

open Classical in
theorem flat_open_moment {I Ω : Type*} [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law I Ω) (edge : ℕ → Matrix I I ℂ) (f : ℕ → I → Ω → ℝ)
    (center : ∀ q i, ∑ ω, P.p i ω * f q i ω = 0) (bounded : ∀ q i ω, |f q i ω| ≤ 1)
    {C : ℝ} (pos : 0 ≤ C) (flat : ∀ q i j, ‖edge q i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (offset k r : ℕ) (i j : I) :
    (∑ σ : I → Ω, mass P σ * ‖word edge f σ offset k i j‖^(2*r)) ≤
      ((r*k:ℕ):ℝ)^(2*r*k)*C^(2*r*(k+1))/(Fintype.card I:ℝ)^r := by
  classical
  have estimate := RandomColorOpenPath.flat_open_moment (liftedLaw P) edge (fun _ => ()) f
    (fun q i => center q i) bounded pos flat offset k r i j
  refine (le_of_eq ?_).trans estimate
  have eq := expectation_transfer P (fun τ => ‖openWord edge (fun _ => ()) f τ offset k i j‖^(2*r))
  refine eq.trans ?_
  exact Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)

open Classical in
theorem flat_open_tail {I Ω : Type*} [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law I Ω) (edge : ℕ → Matrix I I ℂ) (f : ℕ → I → Ω → ℝ)
    (center : ∀ q i, ∑ ω, P.p i ω * f q i ω = 0) (bounded : ∀ q i ω, |f q i ω| ≤ 1)
    {C : ℝ} (pos : 0 ≤ C) (flat : ∀ q i j, ‖edge q i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (offset k r : ℕ) {η : ℝ} (threshold : 0 < η) :
    (∑ σ ∈ univ.filter (fun v : I → Ω => ∃ i j, η ≤ ‖word edge f v offset k i j‖),mass P σ) ≤
      (Fintype.card I:ℝ)^2 * (((r*k:ℕ):ℝ)^(2*r*k)*C^(2*r*(k+1))/(Fintype.card I:ℝ)^r) /
        η^(2*r) := by
  classical
  have estimate := RandomColorOpenPath.flat_open_tail (liftedLaw P) edge (fun _ => ()) f
    (fun q i => center q i) bounded pos flat offset k r threshold
  refine (le_of_eq ?_).trans estimate
  have eq := event_transfer P (fun v => ∃ i j, η ≤ ‖openWord edge (fun _ => ()) f v offset k i j‖)
  refine (Eq.trans ?_ eq).trans ?_
  · simp only [Finset.sum_filter]
    refine Finset.sum_congr (by ext σ; simp) (fun σ _ => ?_)
    by_cases h : ∃ i j, η ≤ ‖word edge f σ offset k i j‖
    · simp only [word] at h ⊢
      simp [samples, h]
    · simp only [word] at h ⊢
      simp [samples, h]
  · exact Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)

open Classical in
/-- In a word with basis choices b(q), select exactly that coordinate of the
common tuple. P is arbitrary on the whole tuple at each site. -/
theorem tuple_open_tail {I B Γ : Type*} [Fintype I] [Nonempty I] [Fintype B]
    [DecidableEq B] [Fintype Γ] (P : Law I (B → Γ)) (basis : ℕ → B)
    (letter : ℕ → I → Γ → ℝ) (edge : ℕ → Matrix I I ℂ)
    (center : ∀ q i, ∑ ω, P.p i ω * letter q i (ω (basis q)) = 0)
    (bounded : ∀ q i t, |letter q i t| ≤ 1)
    {C : ℝ} (pos : 0 ≤ C) (flat : ∀ q i j, ‖edge q i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (offset k r : ℕ) {η : ℝ} (threshold : 0 < η) :
    (∑ σ ∈ univ.filter (fun v : I → B → Γ =>
      ∃ i j, η ≤ ‖word edge (fun q i ω => letter q i (ω (basis q))) v offset k i j‖),mass P σ) ≤
      (Fintype.card I:ℝ)^2 * (((r*k:ℕ):ℝ)^(2*r*k)*C^(2*r*(k+1))/(Fintype.card I:ℝ)^r) /
        η^(2*r) :=
  flat_open_tail P edge _ center (fun q i ω => bounded q i (ω (basis q)))
    pos flat offset k r threshold

end RandomJointOpenPath

end

end Papers.fourier_ten_percent
