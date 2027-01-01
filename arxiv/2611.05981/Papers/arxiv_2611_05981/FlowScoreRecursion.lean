module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.FlowScoreMeasure

/-!
# One reveal step in terms of the actual weighted marginals
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Finset TreeFlow SoftField MeasureTheory
open scoped ENNReal

variable {P : Params} {S : Finset (Shape P.d)} {X : MarkedLaw} {θ : ℝ}
  {A B : Type} {p : A → ℝ} {v : A → Message} {p' : B → ℝ} {v' : B → Message}

/-- Probability that every other child of a clause was pinned. -/
@[expose] def siblings (P : Params) (μ : Measure ℝ) :=
  (1 - Symmetric.u μ / P.S) ^ (P.d - 1)

/-- The weighted marginal law before and after the test and the volume bound.
The input and output experiments can have different sample spaces. -/
@[expose] def Recursion (P : Params) (S : Finset (Shape P.d))
    (p : A → ℝ) (v : A → Message) (p' : B → ℝ) (v' : B → Message) (θ : ℝ) : Prop :=
  let μ := marginal P p v
  let ρ := marginal P (weight (intensity P S p)) (before (contribution S v))
  let ν := marginal P p' v'
  ρ = Symmetric.update P.beta (Symmetric.scale (siblings P μ) μ) ∧
    ν = Symmetric.scale θ (ρ.restrict (Set.Icc (-P.T) P.T)) ∧
    volume P p' v' ≤ Symmetric.mass ν +
      4 * exp P.T * θ * siblings P μ * Symmetric.mass ρ * volume P p v

theorem marginal_atoms (h : Represents P p v X) :
    marginal P p v = Symmetric.atoms X.law :=
  marginal_eq (of_represents h) h.nonneg h.measured.valid.reg

theorem recursion_of_scaled (hs : Admissible S) (h : Represents P p v X)
    (hθ : 0 ≤ θ)
    (hm : marginal P p' v' = Symmetric.scale θ (Symmetric.atoms (X.parent P).law))
    (hv : volume P p' v' = θ * (X.parent P).volume) :
    Recursion P S p v p' v' θ := by
  have hc := h.clauses hs
  have hr : marginal P (weight (intensity P S p)) (before (contribution S v)) =
      Symmetric.atoms (P.raw X.law) := marginal_eq
    (before_weighted hc) (weight_nonneg hc.nonneg) h.measured.valid.raw
  have he : siblings P (marginal P p v) = P.siblings X.law := by
    rw [siblings, marginal_atoms h, Symmetric.atoms_u h.measured.valid.reg]
    rfl
  unfold Recursion
  dsimp only
  rw [he, hr, hm, marginal_atoms h, hv, volume_eq h]
  refine ⟨?_, ?_, ?_⟩
  · rw [Params.raw, Symmetric.atoms_update (h.measured.valid.scale h.measured.valid.siblings).reg
      P.beta_pos.le, atoms_scale _ h.measured.valid.siblings.1]
  · exact congrArg (Symmetric.scale θ) (atoms_clip (P.raw X.law) P.T)
  · rw [Symmetric.mass_scale hθ, Symmetric.atoms_mass h.measured.parent.valid.reg,
      Symmetric.atoms_mass h.measured.valid.raw]
    linarith only [mul_le_mul_of_nonneg_left h.measured.volume_step hθ]

/-- An unthinned transition, including the final root. -/
theorem recursion (hs : Admissible S) (h : Represents P p v X) :
    Recursion P S p v (weight (intensity P S p)) (combine P.T (contribution S v)) 1 := by
  refine recursion_of_scaled hs h zero_le_one ?_ ?_
  · rw [marginal_atoms (h.step hs)]
    simp [Symmetric.scale]
  · rw [volume_eq (h.step hs), one_mul]

/-- A transition followed by the independent depth-one retention bit. -/
theorem recursion_retained (hs : Admissible S) (h : Represents P p v X)
    (ht : θ ∈ Set.Icc (0 : ℝ) 1) :
    Recursion P S p v (retained θ (weight (intensity P S p)))
      (keep (combine P.T (contribution S v))) θ := by
  have hh := (h.step hs).retain ht
  refine recursion_of_scaled hs h ht.1 ?_ ?_
  · rw [marginal_atoms hh]
    exact atoms_scale _ ht.1
  · rw [volume_eq hh, MarkedLaw.scale_volume]

/-- Lemma 4.9 for the planted tree. At each depth we give the ordinary transition,
the depth-one transition with its coin, and the final root transition from
coin-marked children. The same proof covers the active-pattern tree. -/
theorem actual_recursion (P : Params) (S : Finset (Shape P.d)) (hs : Admissible S)
    (ht : θ ∈ Set.Icc (0 : ℝ) 1) :
    marginal P (mass S P.rate 0) (message S P.T 0) = 0 ∧
    volume P (mass S P.rate 0) (message S P.T 0) = 0 ∧
    ∀ r : ℕ,
      Recursion P S (mass S P.rate r) (message S P.T r)
        (mass S P.rate (r + 1)) (message S P.T (r + 1)) 1 ∧
      Recursion P S (mass S P.rate r) (message S P.T r)
        (retained θ (mass S P.rate (r + 1))) (keep (message S P.T (r + 1))) θ ∧
      Recursion P S (retained θ (mass S P.rate r)) (keep (message S P.T r))
        (rootMass S P.rate θ r) (rootMessage S P.T r) 1 := by
  have hh := hs.messages (P := P)
  refine ⟨?_, ?_, fun r ↦ ⟨recursion hs (hh r), recursion_retained hs (hh r) ht,
    recursion hs ((hh r).retain ht)⟩⟩
  · rw [marginal_atoms (hh 0)]
    simp [Symmetric.atoms, Params.marked, boundary, frozen]
  · rw [volume_eq (hh 0)]
    exact boundary_volume

end

end

end Papers.arxiv_2611_05981.FlowScore
