/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/lr_rate.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.Defs
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.TensorCodeFinrankGe
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.CoverLeLrCode
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.FinrankInfComapLe

public section

/-!
# Rate of the left-right Cayley code

The views at the type-00 and type-11 vertices imply the remaining local constraints.
The dimension estimate bounds the codimension of their intersection by the sum of the
codimensions of the local tensor-code constraints. This is the quadripartite version of
the rate bound in *Good Locally Testable Codes*.
-/

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode


/-- Membership in `tensorCode CA CB`, unfolded: every row (fixed first index) lies in `CB` and
every column (fixed second index) lies in `CA`. -/
private lemma mem_tensorCode_iff {Δ : ℕ} {CA CB : Submodule (ZMod 2) (Fin Δ → ZMod 2)}
    {w : Fin Δ × Fin Δ → ZMod 2} :
    w ∈ tensorCode CA CB ↔ (∀ i, (fun j => w (i, j)) ∈ CB) ∧ (∀ j, (fun i => w (i, j)) ∈ CA) := by
  have h1 : ∀ i : Fin Δ, (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun j : Fin Δ => (i, j))) w
      = (fun j => w (i, j)) := by
    intro i; funext j; rw [LinearMap.funLeft_apply]
  have h2 : ∀ j : Fin Δ, (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : Fin Δ => (i, j))) w
      = (fun i => w (i, j)) := by
    intro j; funext i; rw [LinearMap.funLeft_apply]
  simp [tensorCode, Submodule.mem_comap, h1, h2]

/-- **Rate** (DELLM Lem 4.3, bipartite vertex cover). The type-00 and type-11 vertices cover
every edge, so the code is cut out by `2|G|` copies of the tensor constraints, each of
codimension `≤ Δ² - dim CA · dim CB`. Hence `dim ≥ (2 r0² - 1) |G| Δ²`. -/
theorem lr_rate {G : Type} [Group G] [Fintype G] {Δ : ℕ} (A B : Fin Δ → G)
    (CA CB : Submodule (ZMod 2) (Fin Δ → ZMod 2)) (r0 : ℝ) (hr0 : 0 ≤ r0)
    (hA : r0 * Δ ≤ Module.finrank (ZMod 2) CA) (hB : r0 * Δ ≤ Module.finrank (ZMod 2) CB) :
    (2 * r0 ^ 2 - 1) * (Fintype.card G * Δ * Δ) ≤
      Module.finrank (ZMod 2) (lrCode A B CA CB) := by
  classical
  -- Abbreviations: `T` is the tensor code, `P`/`Q` the type-00 and type-11 constraint families.
  set T : Submodule (ZMod 2) (Fin Δ × Fin Δ → ZMod 2) := tensorCode CA CB with hT
  set P : Submodule (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2) :=
    ((⨅ g : G, T.comap (lrView A B 0 0 g)) :
      Submodule (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2)) with hP
  set Q : Submodule (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2) :=
    ((⨅ g : G, T.comap (lrView A B 1 1 g)) :
      Submodule (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2)) with hQ
  -- Step 1: the type-00 and type-11 constraints imply all the constraints.
  have hcover : P ⊓ Q ≤ lrCode A B CA CB := by
    rw [hP, hQ, hT]
    exact cover_le_lrCode A B CA CB
  have hle : Module.finrank (ZMod 2) ((P ⊓ Q :
      Submodule (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2))) ≤
      Module.finrank (ZMod 2) (lrCode A B CA CB) :=
    Submodule.finrank_mono hcover
  -- Step 3: counting codimensions of the two `|G|`-indexed families of constraints.
  have hcount : Module.finrank (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2) ≤
      Module.finrank (ZMod 2) ((P ⊓ Q :
        Submodule (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2))) +
        (Fintype.card G + Fintype.card G) *
          Module.finrank (ZMod 2) ((Fin Δ × Fin Δ → ZMod 2) ⧸ T) := by
    rw [hP, hQ, hT]
    exact finrank_inf_comap_le (fun g : G => lrView A B 0 0 g)
      (fun g : G => lrView A B 1 1 g) T
  -- Dimensions.
  have hV : Module.finrank (ZMod 2) (G × Fin Δ × Fin Δ → ZMod 2) = Fintype.card G * Δ * Δ := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  have hqT : Module.finrank (ZMod 2) ((Fin Δ × Fin Δ → ZMod 2) ⧸ T) +
      Module.finrank (ZMod 2) T = Δ * Δ := by
    rw [Submodule.finrank_quotient_add_finrank, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin]
  have hTge : Module.finrank (ZMod 2) CA * Module.finrank (ZMod 2) CB ≤
      Module.finrank (ZMod 2) T := by
    rw [hT]
    exact tensorCode_finrank_ge CA CB
  -- Step 4a: `finrank lrCode ≥ |G| Δ² - 2 |G| (Δ² - dim T)`, in `ℝ`.
  have hreal : (Fintype.card G : ℝ) * (Δ : ℝ) * (Δ : ℝ) -
      2 * (Fintype.card G : ℝ) * ((Δ : ℝ) * (Δ : ℝ) - (Module.finrank (ZMod 2) T : ℝ)) ≤
      (Module.finrank (ZMod 2) (lrCode A B CA CB) : ℝ) := by
    have hnat : Fintype.card G * Δ * Δ ≤
        Module.finrank (ZMod 2) (lrCode A B CA CB) +
          (Fintype.card G + Fintype.card G) *
            Module.finrank (ZMod 2) ((Fin Δ × Fin Δ → ZMod 2) ⧸ T) := by
      rw [← hV]
      exact le_trans hcount (Nat.add_le_add_right hle _)
    have h1 : ((Fintype.card G * Δ * Δ : ℕ) : ℝ) ≤
        (Module.finrank (ZMod 2) (lrCode A B CA CB) : ℝ) +
          (((Fintype.card G + Fintype.card G) *
            Module.finrank (ZMod 2) ((Fin Δ × Fin Δ → ZMod 2) ⧸ T) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hqcast : ((Module.finrank (ZMod 2) ((Fin Δ × Fin Δ → ZMod 2) ⧸ T) : ℕ) : ℝ)
        = (Δ : ℝ) * (Δ : ℝ) - (Module.finrank (ZMod 2) T : ℝ) := by
      have hc := congrArg (fun m : ℕ => (m : ℝ)) hqT
      push_cast at hc
      linarith
    push_cast at h1
    rw [hqcast] at h1
    linarith
  -- Step 4b: `dim T ≥ r0² Δ²`.
  have htR : r0 ^ 2 * ((Δ : ℝ) * (Δ : ℝ)) ≤ (Module.finrank (ZMod 2) T : ℝ) := by
    have hTge' : ((Module.finrank (ZMod 2) CA : ℝ)) * (Module.finrank (ZMod 2) CB : ℝ)
        ≤ (Module.finrank (ZMod 2) T : ℝ) := by exact_mod_cast hTge
    have hsq : (r0 * (Δ : ℝ)) * (r0 * (Δ : ℝ)) ≤
        (Module.finrank (ZMod 2) CA : ℝ) * (Module.finrank (ZMod 2) CB : ℝ) := by
      have h0 : (0 : ℝ) ≤ r0 * (Δ : ℝ) := mul_nonneg hr0 (Nat.cast_nonneg _)
      exact mul_le_mul hA hB h0 (le_trans h0 hA)
    nlinarith [hsq, hTge']
  -- Step 4c: final arithmetic.
  have hG : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  nlinarith [hreal, htR, hG]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
