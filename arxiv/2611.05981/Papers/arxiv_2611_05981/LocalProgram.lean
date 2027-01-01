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

public import Papers.arxiv_2611_05981.LocalIteration

/-!
# An executable machine program for the entire local phase
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

/-- A request that has passed the degree check. -/
structure Request where
  /-- Number of variable addresses. -/
  n : ℕ
  /-- Number of clause addresses. -/
  m : ℕ
  /-- Maximum clause width. -/
  k : ℕ
  /-- Clause table on the input. -/
  F : Formula n m
  /-- Input bits indexed by variable. -/
  x : Assignment n
  /-- Requested variable. -/
  v : Fin n
  /-- Number of allowed attachments. -/
  q : ℕ
  /-- The width bound. -/
  arity : ∀ c, (F c).vars.card ≤ k
  /-- The degree bound. -/
  degree : Low F (cap n)

/-- The local size parameter includes the address widths and the two loop limits. -/
@[expose] def span (n m k q : ℕ) := 2 + width n + width m + k + q

namespace Request

/-- Explicit registers, independent of the records. -/
@[expose] def data (i : Request) := (i.v, i.q)

/-- Local size of a request. -/
@[expose] def scale (i : Request) := span i.n i.m i.k i.q

theorem two (i : Request) : 2 ≤ scale i := by unfold scale span; omega

theorem size_bound : ∃ D : ℕ, ∀ i : Request, (code i.data).size ≤ scale i ^ D := by
  let Γ : World := ⟨Request, fun _ ↦ .nil, scale, fun _ ↦ emptyPort, two, 0,
    fun _ ↦ by simp [Word.size]⟩
  have hs := Time.Small.scale Γ
  have hq : Time.Small Γ q := hs.mono fun i ↦ Nat.le_add_left _ _
  have hn : Time.Small Γ (fun i : Request ↦ width i.n) := by
    refine hs.mono fun i ↦ ?_
    change _ ≤ span _ _ _ _
    unfold span
    omega
  exact (fits_key hn v).pair hq.nat

/-- The local program can read the registers and the specified store. -/
@[expose] def world : World := ⟨Request, fun i ↦ code i.data, scale,
  fun i ↦ records i.F i.x (build i.F), two, size_bound⟩

theorem indexed : Indexed world F x := by
  have hs := Time.Small.scale world
  refine ⟨fun _ ↦ rfl, hs.mono ?_, hs.mono ?_, ⟨k, hs.mono ?_, arity⟩, degree⟩
  all_goals
    intro i
    change _ ≤ span i.n i.m i.k i.q
    unfold span
    omega

end Request

/-- The same program and exponent serve every input with the chosen tree limit.
The clock includes search, all store reads, failed trials and the final test. -/
@[expose] def Works (p : Program) (b D : ℕ) : Prop :=
  ∀ {n m : ℕ} (k q : ℕ) (F : Formula n m) (x : Assignment n) (v : Fin n),
    (∀ c, (F c).vars.card ≤ k) → Low F (cap n) →
      let out := p.runWith (records F x (build F)) (code (v, q))
      out.value = code ((explore F x (build F) b q (base m v)).map Plan.flips) ∧
        out.ticks ≤ span n m k q ^ D

theorem program (b : ℕ) : ∃ (p : Program) (D : ℕ), Works p b D := by
  have h : Fast Request.world Request.data := Builds.input _
  unfold Request.data at h
  obtain ⟨p, hp, D, hd⟩ := (Request.indexed.program b h.fst h.snd).raw
  exact ⟨p, D, fun k q F x v hw hl ↦
    ⟨hp ⟨_, _, k, F, x, v, q, hw, hl⟩, hd ⟨_, _, k, F, x, v, q, hw, hl⟩⟩⟩

end

end

end Papers.arxiv_2611_05981.LocalTime
