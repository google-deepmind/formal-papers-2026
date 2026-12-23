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

public import Papers.arxiv_2611_05981.PolyNat

/-!
# Bounded iteration with a counter and arithmetic on unary inputs
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A : Γ → Type} [∀ i, Store (A i)] {n m : Γ → ℕ}

/-- Bounded iteration. The counter is stored explicitly next to the current state. -/
theorem Fast.loop (hn : Fast Γ n) (f : ∀ i, ℕ → A i)
    (hz : Fast Γ (fun i ↦ f i 0))
    (hs : ∀ {Δ : World} (ρ : Access Δ Γ) (j : Δ → ℕ),
      (∀ i, j i ≤ n (ρ i)) → Fits Δ (fun i ↦ f (ρ i) (j i)))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (j : Δ → ℕ), (∀ i, j i < n (ρ i)) →
      Fast Δ j → Fast Δ (fun i ↦ f (ρ i) (j i)) →
      Fast Δ (fun i ↦ f (ρ i) (j i + 1))) :
    Fast Γ (fun i ↦ f i (n i)) := by
  let g (i : Γ) (s : List Bool) := (s.length, f i s.length)
  have h : Fast Γ (fun i ↦ g i (List.replicate (n i) false)) := by
    refine hn.tokens.scan g ((Fast.nat Γ 0).pair hz) ?_ ?_
    · intro Δ ρ r hr
      have hu (i : Δ) : (r i).length ≤ n (ρ i) := by simpa using (hr i).length_le
      exact ((hn.small.along ρ).mono hu).nat.pair (hs ρ _ hu)
    · intro Δ ρ a r hr _ hv
      have hu (i : Δ) : (r i).length < n (ρ i) := by
        have := (hr i).length_le
        simpa [Nat.succ_le_iff] using this
      exact hv.fst.succ.pair (hf ρ _ hu hv.fst hv.snd)
  exact h.snd.congr fun i ↦ by simp [g]

namespace Fast

theorem add (hn : Fast Γ n) (hm : Fast Γ m) : Fast Γ (fun i ↦ n i + m i) :=
  (hn.tokens.append hm.tokens).length.congr fun _ ↦ by simp

theorem minus (hn : Fast Γ n) (hm : Fast Γ m) : Fast Γ (fun i ↦ n i - m i) := by
  refine hm.loop (fun i j ↦ n i - j) hn ?_ ?_
  · intro Δ ρ j _
    exact ((hn.small.along ρ).mono fun i ↦ Nat.sub_le _ (j i)).nat
  · intro Δ ρ j _ _ hv
    exact hv.pred.congr fun i ↦ by simp only [Nat.sub_sub]

theorem mul (hn : Fast Γ n) (hm : Fast Γ m) : Fast Γ (fun i ↦ n i * m i) := by
  refine hm.loop (fun i j ↦ n i * j) (by simpa using nat Γ 0) ?_ ?_
  · intro Δ ρ j h
    exact ((hn.small.along ρ).mul ((hm.small.along ρ).mono h)).nat
  · intro Δ ρ j _ _ hv
    exact (hv.add (hn.along ρ)).congr fun _ ↦ (Nat.mul_succ _ _).symm

end Fast

theorem div_next (j m : ℕ) :
    (j + 1) / m = if 0 < m ∧ (j / m + 1) * m ≤ j + 1 then j / m + 1 else j / m := by
  by_cases h : 0 < m
  · have hu := Nat.div_le_div_right (c := m) (Nat.add_le_add_left h j)
    rw [Nat.add_div_right j h] at hu
    have hl := Nat.div_le_div_right (c := m) (Nat.le_succ j)
    change (j + 1) / m ≤ j / m + 1 at hu
    change j / m ≤ (j + 1) / m at hl
    split <;> rename_i he <;> rw [← Nat.le_div_iff_mul_le h] at he <;> omega
  · simp [Nat.eq_zero_of_not_pos h]

theorem Fast.div (hn : Fast Γ n) (hm : Fast Γ m) : Fast Γ (fun i ↦ n i / m i) := by
  refine hn.loop (fun i j ↦ j / m i) (by simpa using Fast.nat Γ 0) ?_ ?_
  · intro Δ ρ j h
    exact ((hn.small.along ρ).mono fun i ↦ (Nat.div_le_self (j i) _).trans (h i)).nat
  · intro Δ ρ j _ hj hv
    have hm' := hm.along ρ
    have hc := ((Fast.nat Δ 0).lt hm').and ((hv.succ.mul hm').le hj.succ)
    exact (hc.ite hv.succ hv).congr fun _ ↦ (div_next _ _).symm

end

end

end Papers.arxiv_2611_05981.Time
