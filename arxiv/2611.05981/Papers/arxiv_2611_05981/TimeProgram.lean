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

public import Papers.arxiv_2611_05981.TimeInput

/-!
# One program and one exponent for the entire randomized algorithm
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

/-- Full input word with explicit loop parameters. -/
@[expose] def encode {n k m : ℕ} (limit b T : ℕ) (d : FormulaDraw n k m)
    (σ τ : Assignment n) (u : Block (bits n k m (T * n))) : Word :=
  code ((n, k, m), (limit, b, T), d, σ, τ, u)

theorem encode_inj {n k m limit b T : ℕ} {d e : FormulaDraw n k m} {σ τ x y : Assignment n}
    {u v : Block (bits n k m (T * n))}
    (h : encode limit b T d σ τ u = encode limit b T e x y v) :
    d = e ∧ σ = x ∧ τ = y ∧ u = v := by
  unfold encode at h
  simpa only [Prod.mk.injEq, true_and] using Separates.inj h

theorem output_inj (n : ℕ) : Function.Injective (code : Option (List (Fin n)) → Word) :=
  Separates.inj

/-- Machine evaluation agrees on every encoded instance, including failed calls.
The multiplier depends only on the four indicated parameters. -/
@[expose] def Implements (p : Program) (D : ℕ) : Prop :=
  ∀ {n k m : ℕ} (hn : 0 < n) (hk : k ≤ n) (limit b T : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) (u : Block (bits n k m (T * n))),
    let out := p.run (encode limit b T d σ τ u)
    out.value = code (solve hn hk limit b T d σ τ u) ∧
    out.ticks ≤ factor k limit b T ^ D * (n + m + 1) ^ D

theorem solver_program : ∃ (p : Program) (D : ℕ), Implements p D := by
  have h : Fast RunInput.world RunInput.data := Builds.input _
  unfold RunInput.data at h
  have hl : Small RunInput.world (fun i : RunInput ↦ (i.k + 1) ^ i.limit) := by
    refine (Small.scale _).mono fun i ↦ le_trans ?_ (RunInput.factor_le i)
    exact Nat.le_add_left _ _
  have hpar := h.snd.fst
  have hf := h.snd.snd
  have ha := hf.fst.solve hf.snd.fst hf.snd.snd.fst hf.snd.snd.snd hpar.snd.fst
    hpar.fst hpar.snd.snd h.fst.snd.fst hl RunInput.hn RunInput.hk
  obtain ⟨p, hp, D, hD⟩ := ha.raw
  refine ⟨p, D, ?_⟩
  intro n k m hn hk limit b T d σ τ u
  let i : RunInput := ⟨n, k, m, limit, b, T, hn, hk, d, σ, τ, u⟩
  exact ⟨hp i, (hD i).trans_eq (mul_pow _ _ _)⟩

end

end

end Papers.arxiv_2611_05981.Time
