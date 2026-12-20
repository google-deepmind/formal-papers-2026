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

public import Papers.arxiv_2611_05981.ShatterComponents

/-!
# Shattering and low-energy barriers throughout the density interval of Theorem 1.4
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

open scoped Classical in
/-- Theorem 8.2. The explicit step size has positive linear coefficient.
The component bound holds simultaneously for every component, with the
size threshold for n uniform over the entire density interval. -/
theorem low_energy_components :
    ∀ᶠ k : ℕ in atTop, 0 < step k ∧ ∃ ζ : ℝ, 0 < ζ ∧
      ∀ᶠ n : ℕ in atTop, ∃ hn : k ≤ n, ∀ (α : ℝ) (m : ℕ),
        density k ≤ α → α ≤ countDensity k → m = ⌊α * n⌋₊ →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Confined (drawFormula d) ⌊step k * n⌋₊ (energyCap k n) (exp (-ζ * n)),
              drawMass hn d := by
  obtain ⟨ε, κ, η, he, he', hc, hη, hx⟩ := estimates
  filter_upwards [eventually_large, hx, clause_incidence he hc, solution_count_lower]
    with k hk hest hi hz
  refine ⟨step_pos hk, decay k η, decay_pos hk hη, ?_⟩
  filter_upwards [hest, estimates_cutoff (ε := ε) (κ := κ) hk hη,
    hz (fun _ ↦ 0) tendsto_const_nhds, eventual_errors hk hη he hc,
    (Witness.mean_grows hk).eventually_ge_atTop (2 / ε)] with n hE hb hz' ha hs
  obtain ⟨hn, hZ⟩ := hz'
  refine ⟨hn, fun α m hl hu hm ↦ ?_⟩
  obtain ⟨hp, hj, hm', hm''⟩ := counts hk hn hl hu hm
  obtain ⟨hcut, hcount⟩ := hZ m (by rwa [add_zero])
  obtain ⟨hd, hi'⟩ := hi n hn
  rw [← step_eq hk]
  refine finite_components hk hn hj he he' hc hs hd ?_ hcut hcount
    (hb hE m hj hp hm'') ha
  unfold incidence
  exact hi'.trans_eq (plain_prefix hn hj
    (fun d ↦ SparseIncidence (drawFormula d) k (stepSize k n) ε κ (expectedUnforced k n))).symm

open scoped Classical in
/-- Theorem 1.4. With the stated probability the formula is satisfiable,
every region has exponentially small mass, and distinct regions have distance
above the linear step cutoff and a single-flip energy barrier above the energy cap. -/
theorem shattering :
    ∀ᶠ k : ℕ in atTop, 0 < step k ∧ ∃ ζ : ℝ, 0 < ζ ∧
      ∀ᶠ n : ℕ in atTop, ∃ hn : k ≤ n, ∀ (α : ℝ) (m : ℕ),
        density k ≤ α → α ≤ countDensity k → m = ⌊α * n⌋₊ →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Shattered (drawFormula d) ⌊step k * n⌋₊ (energyCap k n) (exp (-ζ * n)),
              drawMass hn d := by
  filter_upwards [eventually_large, low_energy_components] with k hk hc
  obtain ⟨hs, ζ, hζ, hC⟩ := hc
  refine ⟨hs, ζ, hζ, ?_⟩
  filter_upwards [hC, step_active hk] with n hn hD
  obtain ⟨h, hh⟩ := hn
  rw [step_eq hk] at hD
  refine ⟨h, fun α m hl hu hm ↦ (hh α m hl hu hm).trans ?_⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ (drawMass_pos h d).le)
  intro d hd
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2.shattered hD⟩

end

end

end Papers.arxiv_2611_05981.Shatter
