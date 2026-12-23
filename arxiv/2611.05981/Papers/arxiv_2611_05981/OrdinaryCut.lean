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

public import Papers.arxiv_2611_05981.OrdinaryMixture

/-!
# Poisson degree truncation and the exact tail error
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

open Filter
open scoped Topology

variable {d K : ℕ} {D c : ℝ}

/-- Mass of degrees at least the cutoff. -/
@[expose] def tail (D : ℝ) (K : ℕ) := 1 - ∑ i ∈ range K, pois D i

theorem tail_nonneg (hD : 0 ≤ D) (K : ℕ) : 0 ≤ tail D K :=
  sub_nonneg.mpr (((pois_total D).summable.sum_le_tsum (range K)
    (fun i _ ↦ pois_nonneg hD i)).trans_eq (pois_total D).tsum_eq)

theorem tail_zero (D : ℝ) : Tendsto (tail D) atTop (𝓝 0) := by
  simpa only [sub_self] using! tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (pois_total D).tendsto_sum_nat

/-- Degree distribution with all omitted mass assigned to a distinguished tail outcome. -/
@[expose] def cutoff (hD : 0 ≤ D) (K : ℕ) : CoreLaw.Dist (Option (Fin K)) where
  wt i := i.elim (tail D K) (fun j ↦ pois D j.val)
  pos i := by
    cases i
    · exact tail_nonneg hD K
    · exact pois_nonneg hD _
  total := by
    rw [Fintype.sum_option]
    change tail D K + ∑ i : Fin K, pois D i.val = 1
    rw [Fin.sum_univ_eq_sum_range, tail, sub_add_cancel]

/-- For the tail outcome use a vertex of degree zero. -/
@[expose] def deg (i : Option (Fin K)) := i.elim 0 Fin.val

/-- Degree expectation including the cutoff. -/
@[expose] def avg (hD : 0 ≤ D) (K : ℕ) (f : ℕ → ℝ) :=
  E (cutoff hD K) fun i ↦ f (deg i)

theorem avg_eq (hD : 0 ≤ D) (K : ℕ) (f : ℕ → ℝ) :
    avg hD K f = tail D K * f 0 + ∑ i ∈ range K, pois D i * f i := by
  rw [avg, E, Fintype.sum_option, ← Fin.sum_univ_eq_sum_range (fun i ↦ pois D i * f i)]
  rfl

theorem avg_le (hD : 0 ≤ D) (K : ℕ) {f g : ℕ → ℝ}
    (hs : HasSum (fun N ↦ pois D N * g N) c) (hf : ∀ i, f i ≤ g i)
    (hg : ∀ i, g 0 ≤ g i) : avg hD K f ≤ c := by
  apply le_trans (E_mono (p := cutoff hD K) (f := fun i ↦ f (deg i)) fun _ _ ↦ hf _)
  have ht := hs.sub ((pois_total D).mul_right (g 0))
  have hu := (ht.summable.sum_le_tsum (range K) (fun i _ ↦
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hg i) (pois_nonneg hD i)))).trans_eq ht.tsum_eq
  change avg hD K g ≤ c
  rw [avg_eq, tail]
  rw [sum_sub_distrib, ← sum_mul] at hu
  linarith only [hu]

theorem avg_tendsto (hD : 0 ≤ D) {f : ℕ → ℝ} (hs : HasSum (fun N ↦ pois D N * f N) c) :
    Tendsto (fun K ↦ avg hD K f) atTop (𝓝 c) := by
  simp only [avg_eq]
  simpa only [zero_mul, zero_add] using
    ((tail_zero D).mul_const (f 0)).add hs.tendsto_sum_nat

/-- Ordinary pair update with the Poisson tail sent to degree zero. -/
@[expose] def advance (X : Signal) (h₁ : 0 < d) (hD : 0 ≤ D) (K : ℕ) :=
  mix (cutoff hD K) fun i ↦ step X h₁ (deg i)

theorem advance_test (X : Signal) (h₁ : 0 < d) (hD : 0 ≤ D) (K : ℕ) (f : ℝ → ℝ → ℝ) :
    (advance X h₁ hD K).test f = avg hD K (fun N ↦ (step X h₁ N).test f) :=
  mix_test _ _ f

end

end

end Papers.arxiv_2611_05981.Ordinary
