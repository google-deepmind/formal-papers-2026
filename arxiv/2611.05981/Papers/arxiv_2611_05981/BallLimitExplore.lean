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

public import Papers.arxiv_2611_05981.BallLimitTree
public import Papers.arxiv_2611_05981.BallLimitFresh

/-!
# Exact certificates for disjoint marked tree neighborhoods
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {n d : ℕ}

/-- Depths, ordered roots and the labels already used at terminal leaves. -/
@[expose] def Ready (rs : List ℕ) (I B : List (Fin n)) :=
  I.length = rs.length ∧ (I ++ B).Nodup

/-- A rooted marked forest isomorphism by successive exposure. A positive-depth
root is deleted with exactly its incident occurrences. The deleted index is skipped
on every surviving variable. Each row introduces its ordered children before the
other pending roots. A leaf exposes its spin without testing any more incidences.
At every step all pending roots and previously seen leaves must be distinct.
Thus leaves in different branches also cannot coincide. -/
inductive Realizes {d : ℕ} : {n : ℕ} → List ℕ → List (Fin n) → List (Fin n) →
    Instance n (d + 1) → Assignment n → List (Tree d) → Prop where
  | nil {n : ℕ} (B : List (Fin n)) (F : Instance n (d + 1)) (x : Assignment n) :
      Realizes [] [] B F x []
  | leaf {n : ℕ} {v : Fin n} {rs : List ℕ} {I B : List (Fin n)}
      {F : Instance n (d + 1)} {x : Assignment n} {ts : List (Tree d)}
      (b : Bool) (h : Ready (0 :: rs) (v :: I) B) (t : Realizes rs I (v :: B) F x ts) :
      Realizes (0 :: rs) (v :: I) B F (Function.update x v b) (.node b [] [] :: ts)
  | step {n r N : ℕ} (v : Fin (n + 1)) {rs : List ℕ} {I B : List (Fin n)}
      {F : Instance n (d + 1)} {x : Assignment n} {ts : List (Tree d)}
      (b : Bool) (z : Fin N → Ordered n d)
      (h : Ready (List.replicate (N * d) r ++ rs) (List.ofFn (partners z) ++ I) B)
      (t : Realizes (List.replicate (N * d) r ++ rs) (List.ofFn (partners z) ++ I) B F x ts) :
      Realizes ((r + 1) :: rs) (v :: I.map (skip v)) (B.map (skip v))
        (attach v z F) (insertBit v b x) (graft b (pattern ∘ z) ts)

/-- A test has the same value on a forest and on any realization in a finite
graph. It may be arbitrary on a cyclic or intersecting pair of balls. -/
@[expose] def Compatible (rs : List ℕ) (I B : List (Fin n))
    (f : Instance n (d + 1) → Assignment n → ℝ) (g : List (Tree d) → ℝ) :=
  ∀ F x ts, Realizes rs I B F x ts → f F x = g ts

theorem ready_leaf {v : Fin n} {I B : List (Fin n)} {rs : List ℕ}
    (h : Ready (0 :: rs) (v :: I) B) : Ready rs I (v :: B) := by
  have hn := List.nodup_cons.mp (show (v :: (I ++ B)).Nodup from h.2)
  refine ⟨Nat.succ.inj h.1, ?_⟩
  obtain ⟨hi, hb, hd⟩ := List.nodup_append.mp hn.2
  refine List.nodup_append.mpr ⟨hi, List.nodup_cons.mpr
    ⟨fun hv ↦ hn.1 (List.mem_append_right _ hv), hb⟩, ?_⟩
  intro a ha b hb'
  rcases List.mem_cons.mp hb' with rfl|he
  · exact fun h' ↦ hn.1 (List.mem_append_left _ (h' ▸ ha))
  exact hd _ ha _ he

theorem unskip (v : Fin (n + 1)) (I : List (Fin (n + 1))) (h : v ∉ I) :
    ∃ J : List (Fin n), J.map (skip v) = I := by
  induction I with
  | nil => exact ⟨[], rfl⟩
  | cons i I ih =>
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show i ≠ v from fun he ↦ h (by simp [he]))
    obtain ⟨J, hJ⟩ := ih fun hv ↦ h (List.mem_cons_of_mem _ hv)
    exact ⟨j :: J, by rw [List.map_cons, hJ, show skip v j = i from hj]⟩

theorem shrink {v : Fin (n + 1)} {I B : List (Fin (n + 1))} {r : ℕ} {rs : List ℕ}
    (h : Ready (r :: rs) (v :: I) B) :
    ∃ J C : List (Fin n), J.map (skip v) = I ∧ C.map (skip v) = B ∧ Ready rs J C := by
  have hn := List.nodup_cons.mp (show (v :: (I ++ B)).Nodup from h.2)
  obtain ⟨J, rfl⟩ := unskip v I fun hv ↦ hn.1 (List.mem_append_left _ hv)
  obtain ⟨C, rfl⟩ := unskip v B fun hv ↦ hn.1 (List.mem_append_right _ hv)
  refine ⟨J, C, rfl, rfl, ?_, List.Nodup.of_map (skip v) ?_⟩
  · simpa using h.1
  rw [List.map_append]
  exact hn.2

theorem ready_step {I B : List (Fin n)} {r N : ℕ} {rs : List ℕ}
    (h : Ready rs I B) {z : Fin N → Ordered n d}
    (he : repeats (I ++ B) (partners z) < 1) :
    Ready (List.replicate (N * d) r ++ rs) (List.ofFn (partners z) ++ I) B := by
  refine ⟨by simp [h.1], ?_⟩
  rw [List.append_assoc]
  exact fresh h.2 he

end

end

end Papers.arxiv_2611_05981.BallLimit
