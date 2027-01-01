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

public import Papers.arxiv_2611_05981.TimeSolve
public import Papers.arxiv_2611_05981.BitsBudget

/-!
# Size of the complete bit-level input
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

/-- Polynomial overhead is a width-dependent constant when the three integer
parameters of the paper are fixed as functions of the width. -/
@[expose] def factor (k limit b T : ℕ) : ℕ :=
  2 + k + limit + b + T + (k + 1) ^ limit

theorem two_factor (k limit b T : ℕ) : 2 ≤ factor k limit b T := by
  unfold factor
  omega

theorem Small.bits {Γ : World} {n k m T : Γ → ℕ}
    (hn : Small Γ n) (hm : Small Γ m) (ht : Small Γ T) (hk : ∀ i, k i ≤ n i) :
    Small Γ (fun i ↦ FairBits.bits (n i) (k i) (m i) (T i * n i)) := by
  have h₁ := (Small.const Γ 2).mul ((Small.const Γ 1).add ht)
  have h₂ := (Small.const Γ 7).add ((Small.const Γ 3).mul ht)
  have h₃ := ((hn.add hm).add (Small.const Γ 1)).pow 4
  exact ((h₁.mul h₂).mul h₃).mono fun i ↦ bits_le (hk i) _ _

/-- Fields in a supplied instance, including all random bits. -/
structure RunInput where
  /-- Variable count. -/
  n : ℕ
  /-- Width. -/
  k : ℕ
  /-- Clause count. -/
  m : ℕ
  /-- Tree size limit. -/
  limit : ℕ
  /-- Number of interpolation blocks. -/
  b : ℕ
  /-- Number of walk steps per variable. -/
  T : ℕ
  /-- Variables exist for the random schedule. -/
  hn : 0 < n
  /-- Scopes of the stated width exist. -/
  hk : k ≤ n
  /-- Original clauses in order, with repetitions. -/
  d : FormulaDraw n k m
  /-- Start. -/
  σ : Assignment n
  /-- Finish. -/
  τ : Assignment n
  /-- One fixed-length string. -/
  u : Block (bits n k m (T * n))

namespace RunInput

/-- The header is six unary integers. The body contains the ordinary signed
clauses, endpoints and bits. -/
@[expose] def data (i : RunInput) :=
  ((i.n, i.k, i.m), (i.limit, i.b, i.T), i.d, i.σ, i.τ, i.u)

/-- Scale free of any solution-count or success assumptions. -/
@[expose] def scale (i : RunInput) :=
  factor i.k i.limit i.b i.T * (i.n + i.m + 1)

theorem factor_le (i : RunInput) : factor i.k i.limit i.b i.T ≤ scale i :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem two (i : RunInput) : 2 ≤ scale i := (two_factor ..).trans i.factor_le

theorem size_bound : ∃ D : ℕ, ∀ i : RunInput, (code i.data).size ≤ i.scale ^ D := by
  let Γ : World :=
    ⟨RunInput, fun _ ↦ .nil, scale, fun _ ↦ emptyPort, two, 0,
       fun _ ↦ by simp [Word.size]⟩
  have h : Small Γ (fun i : RunInput ↦ i.n + i.m + 1) :=
    (Small.scale Γ).mono fun i ↦ Nat.le_mul_of_pos_left _
      (lt_of_lt_of_le (by decide : 0 < 2) (two_factor ..))
  have hn : Small Γ n := h.mono fun i ↦ by omega
  have hm : Small Γ m := h.mono fun i ↦ by omega
  have hk : Small Γ k := hn.mono RunInput.hk
  have hf : Small Γ (fun i : RunInput ↦ factor i.k i.limit i.b i.T) :=
    (Small.scale Γ).mono factor_le
  have hr : Small Γ limit := hf.mono fun i ↦ by unfold factor; omega
  have hb : Small Γ b := hf.mono fun i ↦ by unfold factor; omega
  have ht : Small Γ T := hf.mono fun i ↦ by unfold factor; omega
  have ha := hn.nat.pair (hk.nat.pair hm.nat)
  have hc := hr.nat.pair (hb.nat.pair ht.nat)
  have hu := (hn.bits hm ht RunInput.hk).assignment u
  have hx := (hn.assignment σ).pair ((hn.assignment τ).pair hu)
  exact ha.pair (hc.pair ((hn.draw hm d).pair hx))

/-- All input fields are available to the machine. -/
@[expose] def world : World :=
  ⟨RunInput, fun i ↦ code i.data, scale, fun _ ↦ emptyPort, two, size_bound⟩

end RunInput

end

end

end Papers.arxiv_2611_05981.Time
