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

public import Papers.arxiv_2611_05981.ShatterScale

/-!
# Bounds for solutions exceptional in the prefix
-/

namespace Papers.arxiv_2611_05981.Shatter

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}
open Planted
variable {a b δ ζ : ℝ}

open Witness (energyCap)

/-- Failure of at least one of the two planted tests for confinement. -/
@[expose] def exceptional (k : ℕ) (ε κ : ℝ) (d : FormulaDraw n k l) (x : Assignment n) :=
  ¬NoWitness (drawFormula d) x (energyCap k n) ε κ (expectedUnforced k n) ∨
    ¬ForcingExpansion (drawFormula d) x (radius k n) (expectedUnforced k n)

/-- Exceptional solutions of a full draw, using only the given prefix. -/
@[expose] def marked (hl : prefixCount k n ≤ m) (ε κ : ℝ) (d : FormulaDraw n k m) :=
  exceptional k ε κ (takeDraw hl d)

/-- The two probability bounds and the normalization estimate used for a
single width and instance size. -/
structure Estimates (k n : ℕ) (ε κ η : ℝ) : Prop where
  large : Large k
  fits : k ≤ n
  pos : 0 < η
  census : ∀ x : Assignment n,
    Witness.chance (Witness.intensity (k := k) (prefixCount k n) x)
        (Witness.bad x (energyCap k n) ε κ (expectedUnforced k n)) ≤
      exp (-η * expectedUnforced k n)
  expansion : ∀ (hk : 0 < k) (hn : k ≤ n) (x : Assignment n),
    (Planted.law hk hn x (prefixCount k n)).pr
        (fun d ↦ ¬ForcingExpansion (drawFormula d) x (radius k n) (expectedUnforced k n)) ≤
      exp (-(n : ℝ) / (5 * log k))
  small : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ k * n →
    m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2 ≤ decay k η * n

theorem estimates :
    ∃ ε κ η : ℝ, 0 < ε ∧ ε < 6 / 7 ∧ 0 < κ ∧ 0 < η ∧
      ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Estimates k n ε κ η := by
  obtain ⟨ε, κ, η, he, he', hc, hh, hw⟩ := Witness.energy_census
  refine ⟨ε, κ, η, he, he'.trans (by norm_num), hc, hh, ?_⟩
  filter_upwards [hw, eventually_large, forcing_expansion, decay_lower hh, eventual_loss]
    with k hw' hk hx hd hl
  filter_upwards [hw', hx, eventually_ge_atTop k] with n hn he hn'
  exact ⟨hk, hn', hh, hn, he, fun _ hm ↦ (loss_bound hl hm).trans
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n))⟩

theorem Estimates.planted (he : Estimates k n ε κ η) (hp : 1 ≤ prefixCount k n)
    (hk : 0 < k) (x : Assignment n) :
    (Planted.law hk he.fits x (prefixCount k n)).pr
        (fun d ↦ exceptional k ε κ d x) ≤
      (3 * sqrt (prefixCount k n) + 1) * exp (-(4 * decay k η) * n) := by
  let p := Planted.law hk he.fits x (prefixCount k n)
  have ht := poisson_bound hk he.fits hp x
    (Witness.bad x (energyCap k n) ε κ (expectedUnforced k n))
  unfold exceptional
  refine (p.union _ _).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add (ht.trans (mul_le_mul_of_nonneg_left ((he.census x).trans
    (exp_le_exp.mpr ?_)) (by positivity))) ((he.expansion hk he.fits x).trans (exp_le_exp.mpr ?_))
  · linarith only [decay_energy he.large he.fits he.pos]
  · rw [show -(n : ℝ) / (5 * log k) = -(1 / (5 * log k)) * n by ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (decay_upper he.large η)) (Nat.cast_nonneg _)

theorem prefactor (hm : (l : ℝ) ≤ (2 : ℝ) ^ k * n) :
    (3 * sqrt l + 1) * (40 * (n : ℝ)) ≤ (160 * 2 ^ k) * ((n : ℝ) + 1) ^ 2 := by
  have h₀ : sqrt l ≤ l := by
    rw [sqrt_le_self_iff]
    exact_mod_cast Nat.eq_zero_or_pos l
  have h₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h₂ : 0 ≤ (2 : ℝ) ^ k * n := by positivity
  have h₃ : 3 * sqrt l + 1 ≤ 4 * 2 ^ k * ((n : ℝ) + 1) := by
    linarith only [h₀, hm, h₁, h₂]
  refine (mul_le_mul h₃ (show 40 * (n : ℝ) ≤ 40 * (n + 1) by linarith)
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem Estimates.cost (he : Estimates k n ε κ η) (hp : 1 ≤ prefixCount k n)
    (hl : prefixCount k n ≤ m) (hm : (m : ℝ) ≤ (2 : ℝ) ^ k * n) :
    Obstruction.cutMass he.fits (marked hl ε κ) ≤
      (160 * 2 ^ k) * ((n : ℝ) + 1) ^ 2 * exp (-(3 * decay k η) * n) := by
  have hk : 0 < k := by have := he.large.hk; omega
  refine (prefix_transfer hk he.fits hl (exceptional k ε κ) (he.planted hp hk)).trans ?_
  rw [cutoffFactor, mul_mul_mul_comm, ← exp_add]
  refine mul_le_mul (prefactor ((Nat.cast_le.mpr hl).trans hm))
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  linarith only [he.small m hm]

theorem estimates_cutoff (hk : Large k) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (he : Estimates k n ε κ η) (m : ℕ)
      (hl : prefixCount k n ≤ m), 1 ≤ prefixCount k n → (m : ℝ) ≤ (2 : ℝ) ^ k * n →
        Obstruction.cutMass he.fits (marked hl ε κ) / target k n η ≤ target k n η := by
  have hlt : 2 * decay k η < 3 * decay k η := by linarith only [decay_pos hk hη]
  filter_upwards [absorb (160 * 2 ^ k) (by positivity) 2 hlt] with n hc he m hl hp hm
  rw [target, div_le_iff₀ (exp_pos _), ← exp_add]
  refine (he.cost hp hl hm).trans (hc.trans_eq ?_)
  congr 1
  ring

end

end

end Papers.arxiv_2611_05981.Shatter
