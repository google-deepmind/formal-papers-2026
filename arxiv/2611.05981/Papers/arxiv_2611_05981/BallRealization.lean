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


public import Papers.arxiv_2611_05981.BallRestore
public import Papers.arxiv_2611_05981.BallRead

/-!
# Agreement of actual factor balls with the exploration codes
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree Ordinary ConnectEvents

variable {n m d l r : ℕ} {F : FormulaDraw n (d + 1) m}
  {rs : List ℕ} {W B : List (Fin l)} {G : Instance l (d + 1)} {y : Assignment l}
  {ts : List (Tree d)}

/-- Every successful exploration gives disjoint labelled copies in the original formula.
The ambient spins need only agree on variables that are still available. -/
theorem Realizes.charts (h : Realizes rs W B G y ts) (x : Assignment n)
    {I : Finset (Fin m)} {e : Fin l ↪ Fin n} (ht : Tracks F I e G)
    (hx : ∀ i, i ∉ B → x (e i) = y i) :
    ∃ L : List (Placed F I), Apart L e B ∧ L.map Placed.depth = rs ∧
      L.map Placed.root = W.map e ∧ L.map (Placed.view x) = ts := by
  induction h generalizing I with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, rfl, rfl, rfl⟩
  | @leaf l v rs W B G y ts b h _ ih =>
    have hv : v ∉ B := fun hh ↦
      (List.nodup_cons.mp (show (v :: (W ++ B)).Nodup from h.2)).1 (List.mem_append_right _ hh)
    have hb : x (e v) = b := by simpa using hx v hv
    have hy (i) (hi : i ∉ v :: B) : x (e i) = y i := by
      have he := hx i (fun hm ↦ hi (List.mem_cons_of_mem _ hm))
      rwa [Function.update_of_ne (show i ≠ v from fun he ↦ hi (List.mem_cons.mpr (.inl he)))] at he
    obtain ⟨R, ha, hr, hw, hs⟩ := ih ht hy
    refine ⟨_, ha.leaf hv, by rw [List.map_cons, hr], by rw [List.map_cons, hw]; rfl, ?_⟩
    rw [List.map_cons, hs]
    change code 0 _ _ :: ts = _
    rw [code]
    change Tree.node (x (e v)) [] [] :: ts = _
    rw [hb]
  | @step l r N v rs W B G y ts b z h _ ih =>
    obtain ⟨J, p, hj, hI, hp, hout, hv, hz⟩ := ht.split
    have hy (i) (hi : i ∉ B) : x (e (skip v i)) = y i := by
      have hm : skip v i ∉ B.map (skip v) := by
        intro h'
        obtain ⟨j, hj', he⟩ := List.mem_map.mp h'
        exact hi ((skip v).injective he ▸ hj')
      exact (hx _ hm).trans (congrFun (drop_insert v b y) i)
    have hb : x (e v) = b := by
      refine (hx v ?_).trans (insert_root v b y)
      intro hm
      obtain ⟨i, _, he⟩ := List.mem_map.mp hm
      exact skip_ne v i he
    obtain ⟨L, ha, hr, hw, hs⟩ := ih hj hy
    rw [List.map_append, List.map_ofFn] at hw
    obtain ⟨t, R, rfl, hr', hw', ht'⟩ := copies_split hr hw
    obtain ⟨L, ha', h₁, h₂, h₃⟩ :=
      restore_charts e v x B W z p t R hI hp hout hv hz (List.nodup_append.mp h.2).1 ha ht' hw'
    refine ⟨L, ha', by rw [h₁, hr'], by rw [h₂, hw', List.map_cons, List.map_map]; rfl, ?_⟩
    rw [h₃, hb, ← hs, List.map_append, List.map_ofFn, graft]
    have hn : (List.ofFn ((Placed.view x) ∘ fun q ↦ Placed.mk r (t q))).length = N * d :=
      List.length_ofFn
    conv_rhs =>
      arg 1
      arg 3
      rw (occs := .pos [1]) [← hn, List.take_left]
    conv_rhs =>
      arg 2
      rw (occs := .pos [1]) [← hn, List.drop_left]
    rfl

/-- The test agreement required for the local limit, simultaneously for all components. -/
theorem Realizes.balls {W : List (Fin n)} {G : Instance n (d + 1)} {x : Assignment n}
    (h : Realizes rs W [] G x ts) :
    List.zipWith (fun r v ↦ readBall r v G x) rs W = List.zipWith seeTree rs ts := by
  have he : Realizes rs W [] (bag (indexed G)) x ts := by rwa [Spread.bag_indexed]
  obtain ⟨L, hL, hr, hw, hs⟩ := he.charts x (tracks_full _) (fun _ _ ↦ rfl)
  have hw' : L.map Placed.root = W := hw.trans (List.map_id _)
  rw [← Spread.bag_indexed G, ← hr, ← hw', ← hs]
  clear hL hr hw hw' hs
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    exact congrArg₂ List.cons (a.c.read_eq x) ih

end

end

end Papers.arxiv_2611_05981.BallLimit
