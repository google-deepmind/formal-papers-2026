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

public import Papers.arxiv_2611_05981.TimeBridges
public import Papers.arxiv_2611_05981.ConnectAlgorithm

/-!
# Composition of the two rounds of repair
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open ConnectAlgorithm

variable {Γ : World} {n m b : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x y t : ∀ i, ℕ → Assignment (n i)}
  {U : ∀ i, ℕ → Finset (Fin (n i))} {left right : ∀ i, List (Fin (n i))}

/-- Uniform access to the repair subroutine, given a computed index and
a computed request set. -/
@[expose] def Calls (Γ : World) {n : Γ → ℕ}
    (f : ∀ i, ℕ → Finset (Fin (n i)) → Option (Finset (Fin (n i)) × Assignment (n i))) : Prop :=
  ∀ {Δ : World} (ρ : Access Δ Γ) (j : Δ → ℕ) (W : ∀ i, Finset (Fin (n (ρ i)))),
    Fast Δ j → Fast Δ W → Fast Δ (fun i ↦ f (ρ i) (j i) (W i))

variable {f : ∀ i, ℕ → Finset (Fin (n i)) →
  Option (Finset (Fin (n i)) × Assignment (n i))}

/-- Value of the first round (including its guarded fallback). -/
@[expose] def initialCall {n : ℕ} (b : ℕ) (x : ℕ → Assignment n)
    (f : ℕ → Finset (Fin n) → Option (Finset (Fin n) × Assignment n)) (j : ℕ) :=
  if j = 0 ∨ j = b then (∅, x j) else (f j ∅).getD (∅, x j)

/-- Requests for the second round of calls. -/
@[expose] def requests {n : ℕ} (b : ℕ) (x : ℕ → Assignment n)
    (f : ℕ → Finset (Fin n) → Option (Finset (Fin n) × Assignment n)) :=
  bridgeSet x (fun j ↦ (initialCall b x f j).1)

theorem Calls.initialCall (hf : Calls Γ f) (hb : Fast Γ b) (hx : Sequence Γ x) :
    Sequence Γ (fun i ↦ Time.initialCall (b i) (x i) (f i)) := by
  intro Δ ρ j hj
  have he := (hj.eq (Fast.nat Δ 0)).or (hj.eq (hb.along ρ))
  have hc := hf ρ j _ hj (Fast.emptySet _ _)
  have hi := (Fast.emptySet Δ (fun i ↦ Fin (n (ρ i)))).pair (hx ρ j hj)
  exact he.ite hi (hc.getD hi)

theorem Calls.requests (hf : Calls Γ f) (hb : Fast Γ b) (hx : Sequence Γ x) :
    Sequence Γ (fun i ↦ Time.requests (b i) (x i) (f i)) := by
  unfold Time.requests
  exact hx.bridge (U := fun i j ↦ (Time.initialCall (b i) (x i) (f i) j).1)
    fun ρ j hj ↦ (hf.initialCall hb hx ρ j hj).fst

theorem Calls.guard (hf : Calls Γ f) (hb : Fast Γ b) (hx : Sequence Γ x) :
    Test Γ (fun i ↦ (∀ a : Fin (b i), a.val ≠ 0 → (f i a ∅).isSome = true) ∧
      (∀ a : Fin (b i), (f i a (Time.requests (b i) (x i) (f i) a)).isSome = true)) := by
  refine Test.and (hb.allFin _ ?_) (hb.allFin _ ?_)
  · intro Δ ρ _ ha
    exact (ha.index.ne (Fast.nat _ 0)).imp
      (hf ρ _ _ ha.index (Fast.emptySet _ _)).isSome
  · intro Δ ρ _ ha
    exact (hf ρ _ _ ha.index (hf.requests hb hx ρ _ ha.index)).isSome

theorem Calls.second (hf : Calls Γ f) (hb : Fast Γ b) (hx : Sequence Γ x) :
    Sequence Γ (fun i j ↦ ((f i j (Time.requests (b i) (x i) (f i) j)).getD (∅, x i j)).2) := by
  intro Δ ρ j hj
  have hc := hf ρ _ _ hj (hf.requests hb hx ρ _ hj)
  exact (hc.getD ((Fast.emptySet _ _).pair (hx ρ _ hj))).snd

theorem Fast.join (hn : Fast Γ n) (hF : Fast Γ F) (hb : Fast Γ b) (hx : Sequence Γ x)
    (hf : Calls Γ f) (hl : Fast Γ left) (hr : Fast Γ right) :
    Fast Γ (fun i ↦ joinRepairs (F i) (b i) (x i) (f i) (left i) (right i)) := by
  have hy : Sequence Γ (fun i j ↦ (initialCall (b i) (x i) (f i) j).2) :=
    fun ρ _ hj ↦ (hf.initialCall hb hx ρ _ hj).snd
  have hm := hn.assemble hF hF.dim.univFin hb
    (y := fun i j ↦ (initialCall (b i) (x i) (f i) j).2)
    (t := fun i j ↦ ((f i j (requests (b i) (x i) (f i) j)).getD (∅, x i j)).2)
    hy (hf.second hb hx) hl hr
  have hp := hf.guard hb hx
  exact hp.ite hm (Fast.none _ _)

end

end

end Papers.arxiv_2611_05981.Time
