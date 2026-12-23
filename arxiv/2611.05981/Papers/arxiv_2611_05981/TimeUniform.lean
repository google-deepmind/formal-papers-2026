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

public import Papers.arxiv_2611_05981.TimeTune

/-!
# The uniform parameter search is polynomial on every formula
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

variable {Γ : World} {n k m : Γ → ℕ} {d : ∀ i, FormulaDraw (n i) (k i) (m i)}
  {x z : ∀ i, Assignment (n i)}
  {u : ∀ i, Block (bits (n i) (k i) (m i) (n i * n i))}
  {r b T : ∀ i, Fin (n i + 1)}

theorem Fast.attempt (hd : Fast Γ d) (hx : Fast Γ x) (hz : Fast Γ z) (hu : Fast Γ u)
    (ha : Fast Γ k) (hr : Fast Γ r) (hb : Fast Γ b) (ht : Fast Γ T)
    (hn : ∀ i, 0 < n i) (hk : ∀ i, k i ≤ n i) :
    Fast Γ (fun i ↦ Time.attempt (hn i) (hk i) (d i) (x i) (z i) (u i) (r i) (b i) (T i)) := by
  have he := hx.dim.parse ha hd.dim (ht.index.mul hx.dim)
  have hw := hu.prefixBits (he.split he).length fun i ↦ bits_mono (Nat.le_of_lt_succ (T i).isLt)
  refine ((hx.dim.capped ha hr.index).le hx.dim).branch ?_ ?_
  · intro Δ ρ h
    have hl : Small Δ (fun i ↦ (k (ρ i) + 1) ^ (r (ρ i)).val) :=
      (hx.dim.small.along ρ).mono fun i ↦ (capped_le ..).mp (h i)
    have hf := (hd.along ρ).solve (hx.along ρ) (hz.along ρ) (hw.along ρ)
      (hb.index.along ρ) (hr.index.along ρ) (ht.index.along ρ) (ha.along ρ)
      hl (fun i ↦ hn (ρ i)) (fun i ↦ hk (ρ i))
    exact hf.congr fun i ↦ by rw [Time.attempt, ite_eq_left (h i)]; rfl
  · intro Δ ρ h
    exact (Fast.none Δ (fun i ↦ List (Fin (n (ρ i))))).congr fun i ↦ by
      rw [Time.attempt, ite_eq_right (h i)]

theorem Fast.tune (hd : Fast Γ d) (hx : Fast Γ x) (hz : Fast Γ z) (hu : Fast Γ u)
    (ha : Fast Γ k) (hn : ∀ i, 0 < n i) (hk : ∀ i, k i ≤ n i) :
    Fast Γ (fun i ↦ Time.tune (hn i) (hk i) (d i) (x i) (z i) (u i)) := by
  unfold Time.tune
  have hs := hx.dim.succ
  refine Fast.best (hs.array _ ?_)
  intro Δ ρ r hr
  refine Fast.best ((hs.along ρ).array _ ?_)
  intro Λ β b hb
  refine Fast.best ((hs.along (ρ.comp β)).array _ ?_)
  intro Ω τ t ht
  let α := (ρ.comp β).comp τ
  exact (hd.along α).attempt (hx.along α) (hz.along α) (hu.along α) (ha.along α)
    (hr.along (β.comp τ)) (hb.along τ) ht (fun i ↦ hn (α i)) (fun i ↦ hk (α i))

end

end

end Papers.arxiv_2611_05981.Time
