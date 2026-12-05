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

public import Papers.fourier_ten_percent.FourierAlternatingBinary
public import Papers.fourier_ten_percent.FourierAnalyticSubordinationCyclic
public import Papers.fourier_ten_percent.FourierPrincipalEdgeTransfer
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

/-! A fixed finite word-polynomial Rayleigh witness for every strict lower
candidate at the sparse Fourier edge. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierMatchingWitness

open FourierAnalyticSubordination ContinuousLinearMap
open scoped InnerProductSpace

/-- A finite polynomial in the two projection letters. -/
abbrev WordPoly := List Bool →₀ ℂ

/-- The ordered product obtained by replacing each Boolean letter by its operator. -/
@[expose] def word {A : Type*} [Monoid A] (P : Bool → A) (w : List Bool) : A :=
  (w.map P).prod

/-- Evaluation of a finitely supported word polynomial in the two operators `P`. -/
@[expose] def eval {A : Type*} [Monoid A] [AddCommMonoid A] [SMul ℂ A]
    (P : Bool → A) (p : WordPoly) : A :=
  p.sum fun w c => c • word P w

private theorem word_cons {A : Type*} [Monoid A] (P : Bool → A) (b : Bool)
    (w : List Bool) : word P (b::w) = P b * word P w := rfl

/-- The complex span of all word products applied to the vacuum vector. -/
def orbit (P : Bool → Vertices →L[ℂ] Vertices) : Submodule ℂ Vertices :=
  Submodule.span ℂ (Set.range (fun w : List Bool => word P w (evenVertex 0)))

private theorem orbit_root (P : Bool → Vertices →L[ℂ] Vertices) : evenVertex 0 ∈ orbit P :=
  Submodule.subset_span ⟨[], rfl⟩

private theorem orbit_step (P : Bool → Vertices →L[ℂ] Vertices) (b : Bool) {x : Vertices}
    (hx : x ∈ orbit P) : P b x ∈ orbit P := by
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact Submodule.subset_span ⟨b::w,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (orbit P).add_mem hx hy
  | smul c x _ hx => simpa only [map_smul] using (orbit P).smul_mem c hx

theorem orbit_dense (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (hs : s ≠ 0) (ht : t ≠ 0) :
    (orbit (matchingProjection s t h)).topologicalClosure = ⊤ := by
  refine cyclic_vacuum s t h hs ht _ (orbit_root _) ?_ ?_
  · intro x hx
    simpa [matchingProjection] using orbit_step _ false hx
  · intro x hx
    simpa [matchingProjection] using orbit_step _ true hx

/-- A continuous norm inequality on all polynomial orbit vectors extends to
the full Hilbert space when the orbit is dense. -/
theorem exists_rayleigh (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (hs : s ≠ 0) (ht : t ≠ 0)
    (c : ℝ) (hc : 0 ≤ c)
    (bound : c < ‖matchingProjection s t h false + matchingProjection s t h true‖) :
    ∃ p : WordPoly,
      c * ‖eval (matchingProjection s t h) p (evenVertex 0)‖ <
        ‖(matchingProjection s t h false+matchingProjection s t h true)
          (eval (matchingProjection s t h) p (evenVertex 0))‖ := by
  let P := matchingProjection s t h
  let A := P false + P true
  by_contra! fail
  let K := orbit P
  have point : ∀ x ∈ K, ‖A x‖ ≤ c * ‖x‖ := by
    intro x hx
    obtain ⟨p,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    have hp := fail p
    change ‖A (eval P p (evenVertex 0))‖ ≤ c * ‖eval P p (evenVertex 0)‖ at hp
    simpa only [eval,Finsupp.sum,_root_.sum_apply,_root_.smul_apply]
      using hp
  have closed : IsClosed {x : Vertices | ‖A x‖ ≤ c * ‖x‖} :=
    isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)
  have all := closure_minimal (s := (K : Set Vertices)) (fun x hx => point x hx) closed
  change (K.topologicalClosure : Set Vertices) ⊆ _ at all
  rw [orbit_dense s t h hs ht] at all
  exact (not_le_of_gt bound) (A.opNorm_le_bound hc (fun x => all (Submodule.mem_top (x := x))))

/-- The two matching projections at Bernoulli density one tenth. -/
@[expose] def tenthProjection : Bool → Vertices →L[ℂ] Vertices :=
  matchingProjection (Real.sqrt (1/10)) (Real.sqrt (1-1/10)) (by
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)

theorem tenth_norm : ‖tenthProjection false + tenthProjection true‖ = 8/5 := by
  simpa [tenthProjection,matchingProjection] using one_tenth_additive_projection_edge

theorem tenth_rayleigh {c : ℝ} (hc : 0 ≤ c) (top : c < 8 / 5) :
    ∃ p : WordPoly, c * ‖eval tenthProjection p (evenVertex 0)‖ <
      ‖(tenthProjection false+tenthProjection true) (eval tenthProjection p (evenVertex 0))‖ := by
  have h := exists_rayleigh (Real.sqrt (1/10)) (Real.sqrt (1-1/10)) (by
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    (Real.sqrt_pos.2 (by norm_num)).ne' (Real.sqrt_pos.2 (by norm_num)).ne' c hc
  apply h
  change c < ‖tenthProjection false + tenthProjection true‖
  rwa [tenth_norm]

end FourierMatchingWitness

end

end Papers.fourier_ten_percent
