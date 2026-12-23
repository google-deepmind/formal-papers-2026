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

public import Papers.arxiv_2611_05981.TimeProgram

/-!
# Polynomial tests for affordable tree searches
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

/-- Saturate at n+1 to avoid constructing a large power just to reject it. -/
@[expose] def capped (n k : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => min (capped n k r * (k + 1)) (n + 1)

theorem capped_eq (n k r : ℕ) : capped n k r = min ((k + 1) ^ r) (n + 1) := by
  induction r with
  | zero => simp [capped]
  | succ r ih =>
    rw [capped, ih, pow_succ]
    rcases le_total ((k + 1) ^ r) (n + 1) with h | h
    · rw [min_eq_left h]
    · have hh := Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos k)
      rw [min_eq_right h, min_eq_right hh, min_eq_right (hh.trans (Nat.mul_le_mul_right _ h))]

theorem capped_le (n k r : ℕ) : capped n k r ≤ n ↔ (k + 1) ^ r ≤ n := by
  rw [capped_eq]
  omega

variable {Γ : World} {n k r a b : Γ → ℕ}

theorem Fast.capped (hn : Fast Γ n) (hk : Fast Γ k) (hr : Fast Γ r) :
    Fast Γ (fun i ↦ Time.capped (n i) (k i) (r i)) := by
  refine hr.loop (fun i ↦ Time.capped (n i) (k i)) (Fast.nat Γ 1) ?_ ?_
  · intro Δ ρ j _
    exact ((hn.succ.small.along ρ).mono fun i ↦ by rw [capped_eq]; exact min_le_right ..).nat
  · intro Δ ρ j _ _ hv
    have hx := hv.mul (hk.succ.along ρ)
    have hy := hn.succ.along ρ
    exact ((hx.le hy).ite hx hy).congr fun i ↦ by rw [Time.capped, min_def]

/-- Read a prefix by keeping the bit indices unchanged. -/
@[expose] def prefixBits {a b : ℕ} (h : a ≤ b) (u : Block b) : Block a :=
  fun j ↦ u (Fin.castLE h j)

theorem Fast.prefixBits {u : ∀ i, Block (b i)} (hu : Fast Γ u) (ha : Fast Γ a)
    (h : ∀ i, a i ≤ b i) :
    Fast Γ (fun i ↦ Time.prefixBits (h i) (u i)) := by
  refine ha.array _ ?_
  intro Δ ρ v hv
  exact (hu.along ρ).lookup (a := fun i ↦ Fin.castLE (h (ρ i)) (v i)) hv.index

theorem bits_mono {n k m T : ℕ} (h : T ≤ n) :
    bits n k m (T * n) ≤ bits n k m (n * n) := by
  unfold bits FairBits.count width tapeExponent
  gcongr

end

end

end Papers.arxiv_2611_05981.Time
