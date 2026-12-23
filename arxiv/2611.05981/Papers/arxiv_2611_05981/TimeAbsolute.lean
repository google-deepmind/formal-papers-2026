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

public import Papers.arxiv_2611_05981.TimeUniform
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# An absolute polynomial bound without width-dependent advice
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

/-- Header, formula and endpoints followed by the supplied random bits. -/
@[expose] def rawInput {n k m : ℕ} (d : FormulaDraw n k m)
    (σ τ : Assignment n) (u : Block (bits n k m (n * n))) : Word :=
  code ((n, k, m), d, σ, τ, u)

/-- No advice strings or bounds are included in the input. -/
@[expose] def Uniform (p : Program) (D : ℕ) : Prop :=
  ∀ {n k m : ℕ} (hn : 0 < n) (hk : k ≤ n) (d : FormulaDraw n k m)
    (σ τ : Assignment n) (u : Block (bits n k m (n * n))),
    let out := p.run (rawInput d σ τ u)
    out.value = code (tune hn hk d σ τ u) ∧ out.ticks ≤ (n + m + 1) ^ D

/-- Instances of the uniform solver. -/
structure Bare where
  /-- Variable count. -/
  n : ℕ
  /-- Width. -/
  k : ℕ
  /-- Clause count. -/
  m : ℕ
  /-- Variables exist. -/
  hn : 0 < n
  /-- The scope is feasible. -/
  hk : k ≤ n
  /-- Signed clause list. -/
  d : FormulaDraw n k m
  /-- First endpoint. -/
  σ : Assignment n
  /-- Second endpoint. -/
  τ : Assignment n
  /-- Full string, reused across all attempts. -/
  u : Block (bits n k m (n * n))

namespace Bare

/-- All fields except proofs. -/
@[expose] def data (i : Bare) := ((i.n, i.k, i.m), i.d, i.σ, i.τ, i.u)

/-- Absolute input scale. -/
@[expose] def scale (i : Bare) := i.n + i.m + 1

theorem two (i : Bare) : 2 ≤ scale i := by
  have := i.hn
  unfold scale
  omega

theorem size_bound : ∃ D : ℕ, ∀ i : Bare, (code (data i)).size ≤ scale i ^ D := by
  let Γ : World :=
    ⟨Bare, fun _ ↦ .nil, scale, fun _ ↦ emptyPort, two, 0,
       fun _ ↦ by simp [Word.size]⟩
  have h : Small Γ (fun i : Bare ↦ i.n + i.m + 1) := Small.scale Γ
  have hn : Small Γ n := h.mono fun i ↦ by omega
  have hm : Small Γ m := h.mono fun i ↦ by omega
  have hk : Small Γ k := hn.mono Bare.hk
  have ha := hn.nat.pair (hk.nat.pair hm.nat)
  have hu := (hn.bits hm hn Bare.hk).assignment u
  have hx := (hn.assignment σ).pair ((hn.assignment τ).pair hu)
  exact ha.pair ((hn.draw hm d).pair hx)

/-- Arbitrary formulas and bits on the indicated variable set. -/
@[expose] def world : World :=
  ⟨Bare, fun i ↦ code (data i), scale, fun _ ↦ emptyPort, two, size_bound⟩

end Bare

theorem uniform_program : ∃ (p : Program) (D : ℕ), Uniform p D := by
  have h : Fast Bare.world Bare.data := Builds.input _
  unfold Bare.data at h
  have hf := h.snd
  have ha := hf.fst.tune hf.snd.fst hf.snd.snd.fst hf.snd.snd.snd h.fst.snd.fst Bare.hn Bare.hk
  obtain ⟨p, hp, D, hD⟩ := ha.raw
  refine ⟨p, D, ?_⟩
  intro n k m hn hk d σ τ u
  let i : Bare := ⟨n, k, m, hn, hk, d, σ, τ, u⟩
  exact ⟨hp i, hD i⟩

theorem uniform_bits {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (m : ℕ) :
    bits n k m (n * n) ≤ (n + m + 1) ^ 10 := by
  let N := n + m + 1
  have h : 2 ≤ N := by unfold N; omega
  have h₁ : 1 + n ≤ N := by unfold N; omega
  have h₂ : 7 + 3 * n ≤ 7 * N := by unfold N; omega
  have h₃ : 14 ≤ N ^ 4 := le_trans (by decide : 14 ≤ 2 ^ 4) (Nat.pow_le_pow_left h 4)
  calc
    _ ≤ 2 * (1 + n) * (7 + 3 * n) * N ^ 4 := bits_le hk m n
    _ ≤ 2 * N * (7 * N) * N ^ 4 := by gcongr
    _ = 14 * N ^ 6 := by ring
    _ ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ h₃
    _ = N ^ 10 := (pow_add ..).symm

end

end

end Papers.arxiv_2611_05981.Time
