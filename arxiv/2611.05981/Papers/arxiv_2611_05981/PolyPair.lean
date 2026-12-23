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

public import Papers.arxiv_2611_05981.PolyTest

/-!
# Encoding ordinary pairs, lexicographic pairs and subtypes
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

section

variable {A B : Type} [Store A] [Store B]

/-- Store both components of a pair. -/
instance : Store (A × B) := ⟨fun v ↦ .pair (code v.1) (code v.2)⟩

theorem code_pair (x : A) (y : B) : code (x, y) = .pair (code x) (code y) := rfl

instance [Separates A] [Separates B] : Separates (A × B) where
  inj := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    rw [code_pair, code_pair, Word.pair.injEq, Separates.inj.eq_iff, Separates.inj.eq_iff] at h
    exact Prod.ext h.1 h.2

/-- A lexicographic pair has the same encoding as an ordinary pair. -/
instance : Store (A ×ₗ B) := ⟨fun v ↦ code (ofLex v)⟩

instance [LinearOrder A] [LinearOrder B] [Ordered A] [Ordered B] : Ordered (A ×ₗ B) where
  strict := by
    intro u v h
    rw [Prod.Lex.lt_iff] at h
    refine Word.pair_lt.mpr ?_
    rcases h with h | ⟨he, h⟩
    · exact .inl (Ordered.strict h)
    · exact .inr ⟨congrArg code he, Ordered.strict h⟩

/-- Erase the predicate witness. -/
instance {p : A → Prop} : Store (Subtype p) := ⟨fun v ↦ code v.val⟩

instance {p : A → Prop} [Separates A] : Separates (Subtype p) where
  inj := fun _ _ h ↦ Subtype.ext (Separates.inj h)

end

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {x : ∀ i, A i} {y : ∀ i, B i} {z : ∀ i, A i × B i}

theorem Fits.pair (hx : Fits Γ x) (hy : Fits Γ y) : Fits Γ (fun i ↦ (x i, y i)) :=
  (Small.add hx hy).add (.const Γ 1)

namespace Fast

theorem pair (hx : Fast Γ x) (hy : Fast Γ y) : Fast Γ (fun i ↦ (x i, y i)) :=
  hx.raw.pair hy.raw

theorem fst (hz : Fast Γ z) : Fast Γ (fun i ↦ (z i).1) := hz.raw.head

theorem snd (hz : Fast Γ z) : Fast Γ (fun i ↦ (z i).2) := hz.raw.tail

theorem lex (hz : Fast Γ z) : Fast Γ (fun i ↦ toLex (z i)) := hz

theorem unlex {v : ∀ i, A i ×ₗ B i} (hv : Fast Γ v) : Fast Γ (fun i ↦ ofLex (v i)) := hv

theorem sub {p : ∀ i, A i → Prop} (hx : Fast Γ x) (h : ∀ i, p i (x i)) :
    Fast Γ (fun i ↦ (⟨x i, h i⟩ : Subtype (p i))) := hx

theorem val {p : ∀ i, A i → Prop} {v : ∀ i, Subtype (p i)} (hv : Fast Γ v) :
    Fast Γ (fun i ↦ (v i).val) := hv

end Fast

end

end

end Papers.arxiv_2611_05981.Time
