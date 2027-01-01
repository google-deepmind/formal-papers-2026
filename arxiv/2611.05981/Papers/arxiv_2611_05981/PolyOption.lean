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

public import Papers.arxiv_2611_05981.PolyPair

/-!
# Optional results and guarded branches
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

section

variable {A : Type} [Store A]

/-- The empty word for failure and a singleton for success. -/
instance : Store (Option A) :=
  ⟨fun v ↦ match v with | none => .nil | some a => .pair (code a) .nil⟩

theorem code_none : code (none : Option A) = .nil := rfl

theorem code_some (a : A) : code (some a) = .pair (code a) .nil := rfl

instance [Separates A] : Separates (Option A) where
  inj := by
    intro a b h
    cases a <;> cases b <;> simp_all [code_none, code_some, Separates.inj.eq_iff]

end

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {o : ∀ i, Option (A i)} {x : ∀ i, A i} {z : ∀ i, B i}

theorem Fits.some (hx : Fits Γ x) : Fits Γ (fun i ↦ some (x i)) :=
  (Small.add hx (.const Γ 1)).add (.const Γ 1)

namespace Fast

theorem none (Γ : World) (A : Γ → Type) [∀ i, Store (A i)] :
    Fast Γ (fun i ↦ (Option.none : Option (A i))) := Builds.empty Γ

theorem some (hx : Fast Γ x) : Fast Γ (fun i ↦ Option.some (x i)) :=
  hx.raw.pair (Builds.empty Γ)

theorem isSome (ho : Fast Γ o) : Test Γ (fun i ↦ (o i).isSome = true) :=
  ho.raw.test.congr fun i ↦ by cases o i <;> exact Iff.rfl

theorem get (ho : Fast Γ o) (h : ∀ i, (o i).isSome = true) :
    Fast Γ (fun i ↦ (o i).get (h i)) :=
  ho.raw.head.congr fun i ↦ by
    have step (v : Option (A i)) (hv : v.isSome) : (code v).head = code (v.get hv) := by
      cases v <;> first | rfl | contradiction
    exact step _ (h i)

theorem casesOption (ho : Fast Γ o)
    (hn : ∀ {Δ : World} (ρ : Access Δ Γ), (∀ i, o (ρ i) = Option.none) →
      Fast Δ (fun i ↦ z (ρ i)))
    (hs : ∀ {Δ : World} (ρ : Access Δ Γ) (u : ∀ i, A (ρ i)), Fast Δ u →
      (∀ i, o (ρ i) = Option.some (u i)) → Fast Δ (fun i ↦ z (ρ i))) :
    Fast Γ z := by
  refine ho.isSome.branch ?_ ?_
  · intro Δ ρ h
    exact hs ρ _ ((ho.along ρ).get h) fun _ ↦ (Option.some_get _).symm
  · intro Δ ρ h
    exact hn ρ fun i ↦ by simpa using h i

theorem getD (ho : Fast Γ o) (hx : Fast Γ x) : Fast Γ (fun i ↦ (o i).getD (x i)) := by
  refine ho.casesOption ?_ ?_
  · intro Δ ρ h
    exact (hx.along ρ).congr fun i ↦ by simp only [h, Option.getD_none]
  · intro Δ ρ u hu he
    exact hu.congr fun i ↦ by simp only [he, Option.getD_some]

theorem mapOption (ho : Fast Γ o) (f : ∀ i, A i → B i)
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (u : ∀ i, A (ρ i)), Fast Δ u →
      (∀ i, o (ρ i) = Option.some (u i)) → Fast Δ (fun i ↦ f (ρ i) (u i))) :
    Fast Γ (fun i ↦ (o i).map (f i)) := by
  refine ho.casesOption ?_ ?_
  · intro Δ ρ h
    exact (none Δ (fun i ↦ B (ρ i))).congr fun i ↦ by simp only [h, Option.map_none]
  · intro Δ ρ u hu he
    exact (hf ρ u hu he).some.congr fun i ↦ by simp only [he, Option.map_some]

end Fast

end

end

end Papers.arxiv_2611_05981.Time
