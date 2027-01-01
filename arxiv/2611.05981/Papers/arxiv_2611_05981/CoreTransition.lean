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

public import Papers.arxiv_2611_05981.CoreTheorem
public import Papers.arxiv_2611_05981.RAMLocal

/-!
# The full looseness and rigidity transition
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}
variable {d : FormulaDraw n k m} {x y : Assignment n} {R : Finset (Fin n)}

open RepairRAM LocalRepair LocalTime Connectivity

/-- The proportion allowed to be nonrigid vanishes with the width. -/
theorem nonrigid_vanishes :
    Tendsto (fun k : ℕ ↦ 2 / (k * log k)) atTop (nhds 0) :=
  (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

open scoped Classical in
/-- Theorem 1.3. A common lower bound on the dimension works for both ranges.
All constants, the program, and both radii as fractions of n are fixed before n. -/
theorem transition :
    ∀ᶠ k : ℕ in atTop, 0 < repairScale k ^ 2 / 2 ∧ repairScale k < 1 ∧
      0 < 1 / (k : ℝ) ^ 40 ∧
      ∃ (p : Time.Program) (C D : ℕ), ∀ᶠ n : ℕ in atTop, ∃ h : k ≤ n,
        Linear p k (cutoff k) C n ∧ Quadratic k (cutoff k) D n ∧
        ∀ m : ℕ,
          ((m : ℝ) / n ≤ loosenessLower k → m ≤ 2 ^ k * n ∧
            1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Both p d, drawMass h d) ∧
          (rigidityDensity k ≤ (m : ℝ) / n → (m : ℝ) / n ≤ countDensity k →
            1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Rigid d, drawMass h d) := by
  filter_upwards [local_connectivity, rigidity, eventually_gt_atTop 0] with k hl hr hk
  obtain ⟨hp, hs, p, C, D, hu⟩ := hl
  refine ⟨hp, hs, by positivity, p, C, D, ?_⟩
  filter_upwards [hu, hr] with n ha hb
  obtain ⟨h, hc, hd, he⟩ := ha
  obtain ⟨_, hf⟩ := hb
  exact ⟨h, hc, hd, fun m ↦ ⟨he m, hf m⟩⟩

end

end

end Papers.arxiv_2611_05981.CoreLaw
