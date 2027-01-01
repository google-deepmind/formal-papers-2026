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


public import Papers.arxiv_2611_05981.BallCopies
public import Papers.arxiv_2611_05981.BallGraft

/-!
# Restoring the star while preserving all other pending balls
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree Ordinary ConnectEvents

variable {n l m d N r : ℕ} {F : FormulaDraw n (d + 1) m} {I J : Finset (Fin m)}
  {B : List (Fin l)} {e : Fin l ↪ Fin n} {R : List (Placed F I)}

theorem Apart.prepend (h : Apart R e B) (t : Placed F I)
    (hi : ∀ u, t.uses u → ∃ i, i ∉ B ∧ e i = u)
    (hd : ∀ s ∈ R, ∀ u, t.uses u → s.uses u → False) : Apart (t :: R) e B where
  inside s hs := (List.mem_cons.mp hs).elim (fun he ↦ he.symm ▸ hi) (h.inside s)
  sep a ha b hb u hu hw := by
    rcases List.mem_cons.mp ha with h | ha <;> rcases List.mem_cons.mp hb with g | hb
    · rw [h, g]
    · exact (hd b hb u (h ▸ hu) hw).elim
    · exact (hd a ha u (g ▸ hw) hu).elim
    exact h.sep a ha b hb u hu hw

theorem Apart.leaf {v : Fin l} (h : Apart R e (v :: B)) (hv : v ∉ B) :
    Apart (⟨0, point F I (e v)⟩ :: R) e B := by
  have ha : Apart R e B := by
    refine ⟨?_, h.sep⟩
    intro s hs u hu
    obtain ⟨i, hi, he⟩ := h.inside s hs u hu
    exact ⟨i, fun hm ↦ hi (List.mem_cons_of_mem _ hm), he⟩
  refine ha.prepend _ ?_ ?_
  · rintro u ⟨a, _, he⟩
    exact ⟨v, hv, he⟩
  rintro s hs u ⟨a, _, he⟩ hu
  obtain ⟨i, hi, hi'⟩ := h.inside s hs u hu
  exact hi (List.mem_cons.mpr (Or.inl (e.injective (hi'.trans he.symm))))

/-- Reinstate the deleted variable and its occurrences without changing the marked
balls at the other pending roots. -/
theorem restore_charts (e : Fin (l + 1) ↪ Fin n) (v : Fin (l + 1))
    (x : Assignment n) (B W : List (Fin l)) (z : Fin N → Ordered l d)
    (p : Fin N → Fin m) (t : Fin (N * d) → Chart F J r) (R : List (Placed F J))
    (hI : ∀ j, j ∈ I ↔ j ∈ J ∨ ∃ k, p k = j)
    (hp : Function.Injective p) (hout : ∀ k, p k ∉ J)
    (hv : ∀ j ∈ J, e v ∉ (F j).1.val)
    (hz : ∀ k, Copy e (GraphLaw.join v (z k).2.1 (z k).2.2) (F (p k)))
    (hn : (List.ofFn (partners z) ++ W).Nodup)
    (ha : Apart (List.ofFn (fun q ↦ Placed.mk r (t q)) ++ R) ((skip v).trans e) B)
    (ht : ∀ q, (t q).lab [] = e (skip v (partners z q)))
    (hw : R.map Placed.root = W.map ((skip v).trans e)) :
    ∃ L : List (Placed F I), Apart L e (B.map (skip v)) ∧
      L.map Placed.depth = (r + 1) :: R.map Placed.depth ∧
      L.map Placed.root = e v :: R.map Placed.root ∧
      L.map (Placed.view x) = .node (x (e v)) (List.ofFn (pattern ∘ z))
        (List.ofFn fun q ↦ code r (x ∘ (t q).lab) (t q).ω) :: R.map (Placed.view x) := by
  let A := List.ofFn (fun q ↦ Placed.mk r (t q))
  let f := (skip v).trans e
  have hm (q) : Placed.mk r (t q) ∈ A ++ R :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨q, rfl⟩)
  have ne (s) (hs : s ∈ A ++ R) (u) (hu : s.uses u) : u ≠ e v := by
    obtain ⟨i, _, rfl⟩ := ha.inside s hs u hu
    exact fun he ↦ skip_ne v i (e.injective he)
  have hn' := List.nodup_append.mp hn
  have hi (k u) : u ∈ (F (p k)).1.val ↔ u = e v ∨
      ∃ i : Fin d, (t (finProdFinEquiv (k, i))).lab [] = u := by
    rw [(hz k).star]
    simp only [ht, partners_at]
  have hd (q q' a a') (h : a ∈ ball (t q).ω r) (h' : a' ∈ ball (t q').ω r)
      (he : (t q).lab a = (t q').lab a') : q = q' := by
    have he' : (t q).lab [] = (t q').lab [] :=
      ha.sep _ (hm q) _ (hm q') _ ⟨a, h, he⟩ ⟨a', h', rfl⟩
    rw [ht, ht] at he'
    exact (List.nodup_ofFn.mp hn'.1) (f.injective he')
  have hc (k i) : wrong (F (p k)) ((t (finProdFinEquiv (k, i))).lab []) =
      (pattern (z k)).2 i := by
    rw [ht, partners_at, (hz k).bits _ ((join_mem _ _ _ _).mpr (order_mem _ _)),
      join_wrong _ _ _ _ (order_mem _ _)]
    rfl
  obtain ⟨c, hroot, hcode, huse⟩ :=
    graft_chart (e v) p (pattern ∘ z) t hI hp hout hv
      (fun q a h ↦ ne _ (hm q) _ ⟨a, h, rfl⟩) hd hi
      (fun k ↦ ((hz k).bits _ (join_root _ _ _)).trans (root_wrong _ _ _)) hc
  have sep (s) (hs : s ∈ R) (q u) (hu : s.uses u) (hb : (Placed.mk r (t q)).uses u) :
      False := by
    have he : s.root = (t q).lab [] := ha.sep _ (List.mem_append_right A hs) _ (hm q) u hu hb
    have hs' : s.root ∈ W.map f := by rw [← hw]; exact List.mem_map_of_mem hs
    obtain ⟨w, hw', he'⟩ := List.mem_map.mp hs'
    exact hn'.2.2 _ (List.mem_ofFn.mpr ⟨q, rfl⟩) w hw'
      (f.injective ((ht q).symm.trans (he.symm.trans he'.symm)))
  have miss (s) (hs : s ∈ R) (a) (ha' : a ∈ ball s.c.ω s.depth) (j) (hj : j ∈ I)
      (hu : s.c.lab a ∈ (F j).1.val) : j ∈ J := by
    rcases (hI j).mp hj with h | ⟨k, rfl⟩
    · exact h
    have hs' : s.uses (s.c.lab a) := ⟨a, ha', rfl⟩
    rcases (hi k _).mp hu with he | ⟨i, he⟩
    · exact (ne _ (List.mem_append_right A hs) _ hs' he).elim
    exact (sep s hs (finProdFinEquiv (k, i)) _ hs' ⟨[], nil_ball _ _, he⟩).elim
  classical
  let a : Placed F I := ⟨r + 1, c⟩
  let g (s : Placed F J) : Placed F I :=
    if h : s ∈ R then ⟨s.depth, s.c.extend (fun j hj ↦ (hI j).mpr (.inl hj)) (miss s h)⟩
    else a
  have hg (s) (hs : s ∈ R) : (g s).depth = s.depth ∧ (g s).root = s.root ∧
      (g s).view x = s.view x ∧ ∀ u, (g s).uses u ↔ s.uses u := by
    unfold g
    rw [dite_eq_left hs]
    exact ⟨rfl, rfl, rfl, fun _ ↦ Iff.rfl⟩
  have inside (s) (hs : s ∈ A ++ R) (u) (hu : s.uses u) :
      ∃ i, i ∉ B.map (skip v) ∧ e i = u := by
    obtain ⟨i, hi, he⟩ := ha.inside _ hs u hu
    refine ⟨skip v i, ?_, he⟩
    intro hh
    obtain ⟨j, hj, hj'⟩ := List.mem_map.mp hh
    exact hi ((skip v).injective hj' ▸ hj)
  have htail : Apart (R.map g) e (B.map (skip v)) := by
    constructor
    · intro s hs u hu
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
      exact inside _ (List.mem_append_right A hb) _ (((hg b hb).2.2.2 u).mp hu)
    intro s hs s' hs' u hu hu'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hs'
    rw [(hg _ hb).2.1, (hg _ hb').2.1]
    exact ha.sep _ (List.mem_append_right A hb) _ (List.mem_append_right A hb') u
      (((hg _ hb).2.2.2 u).mp hu) (((hg _ hb').2.2.2 u).mp hu')
  refine ⟨a :: R.map g, htail.prepend a ?_ ?_, ?_, ?_, ?_⟩
  · rintro u ⟨b, hb, rfl⟩
    rcases huse b hb with he | ⟨q, y, hy, he⟩
    · refine ⟨v, ?_, he.symm⟩
      intro h
      obtain ⟨i, _, hi'⟩ := List.mem_map.mp h
      exact skip_ne v i hi'
    exact inside _ (hm q) _ ⟨y, hy, he⟩
  · rintro s hs u ⟨b, hb, rfl⟩ hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    have hu' := ((hg _ hy).2.2.2 _).mp hu
    rcases huse b hb with he | ⟨q, z', hz', he⟩
    · exact ne _ (List.mem_append_right A hy) _ hu' he
    exact sep y hy q _ hu' ⟨z', hz', he⟩
  · rw [List.map_cons, List.map_map]
    exact congrArg (List.cons _) (List.map_congr_left fun s hs ↦ (hg _ hs).1)
  · rw [List.map_cons, List.map_map]
    exact congrArg₂ List.cons hroot (List.map_congr_left fun s hs ↦ (hg _ hs).2.1)
  rw [List.map_cons, List.map_map]
  exact congrArg₂ List.cons (hcode x) (List.map_congr_left fun s hs ↦ (hg _ hs).2.2.1)

end

end

end Papers.arxiv_2611_05981.BallLimit
