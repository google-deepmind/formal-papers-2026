/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/lr_Mpar_defs.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.LrLocalDefs

public section

/-! Auxiliary definitions for `lr_Mpar_case` (the label-class case for the parallel
operator `M‖`).

The A-edges are indexed by `EIdx G Δ = Fin 2 × G × Fin Δ`; an A-edge `(β, g, i)` carries the
*label* `i`, and the parallel operator preserves labels (`aIdx A (nB B (0,β,g) j) i = (·, ·, i)`).
So the set of A-edges with label `i` is `Fin 2 × G` (via `(β,g) ↦ (β,g,i)`), and on it `M‖`
acts as the walk `classOpB B`.  `sA A W i` is the `0/1` indicator of the *disputed* A-edges of
label `i`, `QA A B W i` is its quadratic form `⟨s, classOpB B s⟩`, and `l1 s` is `∑ s`.
`MparForm = Σ_i QA i + Σ_j QB j` and `dispCount = Σ_i l1 (sA i) + Σ_j l1 (sB j)`; the two
decomposition lemmas live in `lr_Mpar_form_decomp` / `lr_Mpar_disp_decomp`. -/


namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] {Δ : ℕ}

open Classical in
/-- The `0/1` indicator of the disputed A-edges with label `i`, as a function of the A-edge
`(β, g) ↦ (β, g, i)`. -/
@[expose] noncomputable def sA (A : Fin Δ → G)
    (W : Fin 2 → Fin 2 → G → (Fin Δ × Fin Δ → ZMod 2)) (i : Fin Δ) : Fin 2 × G → ℝ :=
  fun p => if disputeA A W p.1 p.2 i then 1 else 0

open Classical in
/-- The `0/1` indicator of the disputed B-edges with label `j`, as a function of the B-edge
`(α, g) ↦ (α, g, j)`. -/
@[expose] noncomputable def sB (B : Fin Δ → G)
    (W : Fin 2 → Fin 2 → G → (Fin Δ × Fin Δ → ZMod 2)) (j : Fin Δ) : Fin 2 × G → ℝ :=
  fun p => if disputeB B W p.1 p.2 j then 1 else 0

/-- The `ℓ¹`-mass `∑ s` of a function on a label class. -/
@[expose] noncomputable def l1 (s : Fin 2 × G → ℝ) : ℝ := ∑ p, s p

/-- The quadratic form of `M‖` on the class of A-edges with label `i`. -/
@[expose] noncomputable def QA (A B : Fin Δ → G)
    (W : Fin 2 → Fin 2 → G → (Fin Δ × Fin Δ → ZMod 2)) (i : Fin Δ) : ℝ :=
  ∑ p : Fin 2 × G, sA A W i p * classOpB B (sA A W i) p

/-- The quadratic form of `M‖` on the class of B-edges with label `j`. -/
@[expose] noncomputable def QB (A B : Fin Δ → G)
    (W : Fin 2 → Fin 2 → G → (Fin Δ × Fin Δ → ZMod 2)) (j : Fin Δ) : ℝ :=
  ∑ p : Fin 2 × G, sB B W j p * classOpA A (sB B W j) p

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
