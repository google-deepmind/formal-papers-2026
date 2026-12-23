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


public import Papers.arxiv_2611_05981.BallWitness
public import Papers.arxiv_2611_05981.OriginalRegularity

/-!
# Tracing the remaining and incident clause occurrences through a deletion
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree Ordinary ConnectEvents

variable {n l m N d : ℕ} {F : FormulaDraw n (d + 1) m} {I : Finset (Fin m)}

/-- A copy of a row after relabelling its variables. -/
structure Copy (e : Fin l ↪ Fin n) (a : RandomClause l (d + 1))
    (b : RandomClause n (d + 1)) : Prop where
  vars : ∀ u, u ∈ b.1.val ↔ ∃ i ∈ a.1.val, e i = u
  bits : ∀ i ∈ a.1.val, wrong b (e i) = wrong a i

/-- Every enumeration of the remaining multiset identifies its occurrences with exactly
the active rows of the original formula. -/
@[expose] def Tracks (F : FormulaDraw n (d + 1) m) (I : Finset (Fin m))
    (e : Fin l ↪ Fin n) (G : Instance l (d + 1)) :=
  ∀ {L : ℕ} (a : FormulaDraw l (d + 1) L), bag a = G →
    ∃ p : Fin L → Fin m, Function.Injective p ∧ (∀ j, j ∈ I ↔ ∃ k, p k = j) ∧
      ∀ k, Copy e (a k) (F (p k))

theorem tracks_of {L : ℕ} {e : Fin l ↪ Fin n} (a : FormulaDraw l (d + 1) L)
    (p : Fin L → Fin m) (hp : Function.Injective p) (hs : ∀ j, j ∈ I ↔ ∃ k, p k = j)
    (hc : ∀ k, Copy e (a k) (F (p k))) : Tracks F I e (bag a) := by
  intro K b hb
  obtain ⟨f, hf⟩ := Spread.embedding_of_bag_le hb.le
  obtain ⟨g, _⟩ := Spread.embedding_of_bag_le hb.ge
  have he := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, le_antisymm (Fintype.card_le_of_embedding f) (Fintype.card_le_of_embedding g)⟩
  refine ⟨p ∘ f, hp.comp he.1, fun j ↦ ?_, fun k ↦ by rw [hf]; exact hc _⟩
  rw [hs]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨i, rfl⟩ := he.2 k
    exact ⟨i, rfl⟩
  rintro ⟨k, rfl⟩
  exact ⟨f k, rfl⟩

theorem tracks_full (F : FormulaDraw n (d + 1) m) :
    Tracks F univ (Function.Embedding.refl _) (bag F) :=
  tracks_of F id Function.injective_id (fun j ↦ by simp)
    (fun _ ↦ ⟨fun u ↦ by simp, fun _ _ ↦ rfl⟩)

theorem Copy.lower {v : Fin (l + 1)} {e : Fin (l + 1) ↪ Fin n}
    {a : RandomClause l (d + 1)} {b : RandomClause n (d + 1)}
    (h : Copy e (GraphLaw.lift v a) b) : Copy ((skip v).trans e) a b := by
  refine ⟨fun u ↦ ?_, fun i hi ↦ (h.bits _ ((lift_mem _ _ _).mpr hi)).trans
    (lift_wrong v a i hi)⟩
  rw [h.vars]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    exact ⟨i, hi, rfl⟩
  rintro ⟨i, hi, rfl⟩
  exact ⟨skip v i, (lift_mem _ _ _).mpr hi, rfl⟩

theorem Copy.star {v : Fin (l + 1)} {e : Fin (l + 1) ↪ Fin n}
    {z : Ordered l d} {b : RandomClause n (d + 1)}
    (h : Copy e (GraphLaw.join v z.2.1 z.2.2) b) (u : Fin n) :
    u ∈ b.1.val ↔ u = e v ∨ ∃ i, e (skip v (order z i)) = u := by
  rw [h.vars]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl rfl
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    obtain ⟨q, rfl⟩ := (order_range z i).mp hi
    exact Or.inr ⟨q, rfl⟩
  rintro (rfl | ⟨i, rfl⟩)
  · exact ⟨v, join_root _ _ _, rfl⟩
  exact ⟨_, (join_mem _ _ _ _).mpr (order_mem z i), rfl⟩

theorem Tracks.split {e : Fin (l + 1) ↪ Fin n} {v : Fin (l + 1)}
    {z : Fin N → Ordered l d} {G : Instance l (d + 1)}
    (h : Tracks F I e (attach v z G)) :
    ∃ (J : Finset (Fin m)) (p : Fin N → Fin m),
      Tracks F J ((skip v).trans e) G ∧
      (∀ j, j ∈ I ↔ j ∈ J ∨ ∃ k, p k = j) ∧ Function.Injective p ∧
      (∀ k, p k ∉ J) ∧ (∀ j ∈ J, e v ∉ (F j).1.val) ∧
      ∀ k, Copy e (GraphLaw.join v (z k).2.1 (z k).2.2) (F (p k)) := by
  let L := G.toList.length
  let a := GraphLaw.lift v ∘ indexed G
  let b := fun k ↦ GraphLaw.join v (z k).2.1 (z k).2.2
  have ha : bag (Fin.append a b) = attach v z G := by
    rw [Spread.bag_append, show bag a = promote v G by
      unfold a; rw [← map_bag, Spread.bag_indexed]; rfl]
    rfl
  obtain ⟨f, hf, hs, hc⟩ := h _ ha
  let q : Fin L → Fin m := f ∘ Fin.castAdd N
  let p : Fin N → Fin m := f ∘ Fin.natAdd L
  let J := univ.image q
  have hj (j) : j ∈ J ↔ ∃ i, q i = j := by simp [J]
  have hl (i : Fin L) : Copy ((skip v).trans e) (indexed G i) (F (q i)) := by
    have hx := hc (Fin.castAdd N i)
    rw [Fin.append_left] at hx
    exact Copy.lower hx
  refine ⟨J, p, ?_, ?_, hf.comp (Fin.natAdd_injective N L), ?_, ?_, ?_⟩
  · exact Spread.bag_indexed G ▸ tracks_of (indexed G) q (hf.comp (Fin.castAdd_injective L N))
      hj hl
  · intro j
    rw [hs, hj]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.addCases with
      | left i => exact Or.inl ⟨i, rfl⟩
      | right i => exact Or.inr ⟨i, rfl⟩
    rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd N i, rfl⟩
    exact ⟨Fin.natAdd L i, rfl⟩
  · intro k hk
    obtain ⟨i, hi⟩ := (hj _).mp hk
    have he : Fin.castAdd N i = Fin.natAdd L k := hf hi
    have ht := Fin.castAdd_lt N i
    rw [he] at ht
    exact (Nat.not_lt_of_le (Nat.le_add_right L k.val)) ht
  · intro j h' hv
    obtain ⟨i, rfl⟩ := (hj _).mp h'
    obtain ⟨u, _, he⟩ := ((hl i).vars _).mp hv
    exact skip_ne v u (e.injective he)
  intro k
  have hx := hc (Fin.natAdd L k)
  rw [Fin.append_right] at hx
  exact hx

end

end

end Papers.arxiv_2611_05981.BallLimit
