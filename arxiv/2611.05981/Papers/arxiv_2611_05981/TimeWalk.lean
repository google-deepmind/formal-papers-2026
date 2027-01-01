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

public import Papers.arxiv_2611_05981.TimeAugmented
public import Papers.arxiv_2611_05981.ConnectAlgorithm

/-!
# Interpolation, single updates and recording the nonstationary steps
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open Augmentation Spread BooleanFunction ConnectAlgorithm

variable {Γ : World} {n k m : Γ → ℕ}
  {d a : ∀ i, FormulaDraw (n i) (k i) (m i)} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, RandomClause (n i) (k i)} {S : ∀ i, Multiset (RandomClause (n i) (k i))}
variable {b j : Γ → ℕ} {u : ∀ i, Fin (n i) × Bool} {us : ∀ i, List (Fin (n i) × Bool)}

theorem Fast.interpolate (hx : Fast Γ x) (hz : Fast Γ z) (hb : Fast Γ b) (hj : Fast Γ j) :
    Fast Γ (fun i ↦ Spread.interpolate (x i) (z i) (b i) (j i)) := by
  unfold Spread.interpolate
  refine hx.dim.array _ ?_
  intro Δ ρ v hv
  have ht := ((hj.mul hx.dim).div hb).along ρ
  exact (hv.index.lt ht).ite ((hz.along ρ).lookup hv) ((hx.along ρ).lookup hv)

theorem Fast.update (hS : Fast Γ S) (hz : Fast Γ z) (hx : Fast Γ x) (hu : Fast Γ u) :
    Fast Γ (fun i ↦ multisetStep (S i) (z i) (x i) (u i)) := by
  have hy := hu.fst.flip hx
  have he := hS.entries.allList (fun i c ↦ (sat (drawClause c) (z i)).Nonempty →
      (sat (drawClause c) (flipCoord (u i).1 (x i))).Nonempty) fun ρ _ hc _ ↦
    (hc.clause.satVars (hz.along ρ)).nonempty.imp (hc.clause.satVars (hy.along ρ)).nonempty
  unfold multisetStep
  refine (hu.snd.isTrue.and ?_).ite hy hx
  exact he.congr fun _ ↦ by simp only [mem_entries]

/-- Each proposal updates the assignment and adds at most one index to the list. -/
@[expose] def traceStep {n k : ℕ} (S : Multiset (RandomClause n k)) (z : Assignment n)
    (a : Assignment n × List (Fin n)) (u : Fin n × Bool) :=
  let y := multisetStep S z a.1 u
  (y, if y = a.1 then a.2 else a.2 ++ [u.1])

section

variable {n k : ℕ} (S : Multiset (RandomClause n k)) (z : Assignment n)

theorem trace_eq (x : Assignment n) (w : List (Fin n)) (us : List (Fin n × Bool)) :
    us.foldl (traceStep S z) (x, w) =
      (us.foldl (multisetStep S z) x, w ++ moves S z x us) := by
  induction us generalizing x w with
  | nil => simp [moves]
  | cons u us ih =>
    rw [List.foldl_cons, traceStep, moves]
    simp only [ih, List.foldl_cons]
    split <;> simp

theorem moves_length (x : Assignment n) (us : List (Fin n × Bool)) :
    (moves S z x us).length ≤ us.length := by
  induction us generalizing x with
  | nil => simp [moves]
  | cons u us ih =>
    rw [moves, List.length_cons]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

end

theorem Fast.traceStep {a : ∀ i, Assignment (n i) × List (Fin (n i))} (hS : Fast Γ S)
    (hz : Fast Γ z) (ha : Fast Γ a) (hu : Fast Γ u) :
    Fast Γ (fun i ↦ Time.traceStep (S i) (z i) (a i) (u i)) := by
  have hy := hS.update hz ha.fst hu
  exact hy.pair ((hy.eq ha.fst).ite ha.snd (ha.snd.append hu.fst.singleton))

theorem Fast.walk (hS : Fast Γ S) (hz : Fast Γ z) (hx : Fast Γ x) (hu : Fast Γ us) :
    Fast Γ (fun i ↦ ((us i).foldl (multisetStep (S i) (z i)) (x i),
      moves (S i) (z i) (x i) (us i))) := by
  have h := hu.foldl (hx.pair (Fast.nil Γ (fun i ↦ Fin (n i))))
    (fun i ↦ Time.traceStep (S i) (z i)) ?_
    (fun ρ _ _ ha hv ↦ (hS.along ρ).traceStep (hz.along ρ) ha hv)
  · exact h.congr fun i ↦ by simp [trace_eq]
  · intro Δ ρ r hr
    simp only [trace_eq, List.nil_append]
    have hn := hx.dim.small.along ρ
    exact (hn.assignment _).pair (hn.indices ((hu.fits.length.along ρ).mono fun i ↦
      (moves_length _ _ _ _).trans (hr i)))

theorem Fast.terminals (hS : Fast Γ S) (hx : Fast Γ x) (hz : Fast Γ z)
    (hb : Fast Γ b) (hu : Fast Γ us) :
    Sequence Γ (fun i ↦ multisetTerminal (S i) (x i) (z i) (b i) (us i)) := by
  intro Δ ρ j hj
  have hy := (hx.along ρ).interpolate (hz.along ρ) (hb.along ρ) hj
  exact ((hS.along ρ).walk hy hy (hu.along ρ)).fst

end

end

end Papers.arxiv_2611_05981.Time
