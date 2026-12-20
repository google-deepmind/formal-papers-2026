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

public import Papers.arxiv_2611_05981.PolyBuild

/-!
# Data encodings and uniform machine realizations
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

/-- A representation used to specify the input or output of a program. It need
not itself be available as an instruction. -/
class Store (A : Type) where
  /-- Raw data, with all mathematical proof fields erased. -/
  code : A → Word

export Store (code)

/-- Data for which comparison of words detects equality. -/
class Separates (A : Type) [Store A] : Prop where
  inj : Function.Injective (code : A → Word)

/-- Data for which structural comparison is in the requested order. -/
class Ordered (A : Type) [Store A] [LinearOrder A] : Prop where
  strict : StrictMono (code : A → Word)

variable {Γ Δ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]

/-- A single machine program computing a typed result with one absolute
polynomial exponent, uniformly over every instance in this world. -/
@[expose] def Fast (Γ : World) {A : Γ → Type} [∀ i, Store (A i)] (x : ∀ i, A i) : Prop :=
  Builds Γ (fun i ↦ code (x i))

/-- Polynomial output size, also used for intermediate loop invariants. -/
@[expose] def Fits (Γ : World) {A : Γ → Type} [∀ i, Store (A i)] (x : ∀ i, A i) : Prop :=
  Small Γ (fun i ↦ (code (x i)).size)

/-- Identity encoding for raw words. -/
instance : Store Word := ⟨id⟩

/-- A word always determines itself. -/
instance : Separates Word := ⟨Function.injective_id⟩

/-- Structural order of raw words. -/
instance : Ordered Word := ⟨strictMono_id⟩

/-- Boolean bits. -/
instance : Store Bool := ⟨Word.bit⟩

/-- False precedes true. -/
instance : Ordered Bool where
  strict := by
    intro a b hab
    cases a <;> cases b <;> first | contradiction | exact Word.nil_lt _ _

/-- An order embedding distinguishes all inputs. -/
instance (C : Type) [Store C] [LinearOrder C] [Ordered C] : Separates C :=
  ⟨Ordered.strict.injective⟩

variable {x y : ∀ i, A i} {z : ∀ i, B i}

theorem Fits.along (hx : Fits Γ x) (ρ : Access Δ Γ) :
    Fits Δ (fun i ↦ x (ρ i)) :=
  Small.along hx ρ

theorem Fast.raw (hx : Fast Γ x) : Builds Γ (fun i ↦ code (x i)) := hx

theorem Fast.along (hx : Fast Γ x) (ρ : Access Δ Γ) : Fast Δ (fun i ↦ x (ρ i)) :=
  hx.raw.along ρ

theorem Fast.fits (hx : Fast Γ x) : Fits Γ x := hx.raw.size

theorem Fast.byCode (hx : Fast Γ x) (h : ∀ i, code (x i) = code (z i)) :
    Fast Γ z := hx.raw.congr h

theorem Fast.congr (hx : Fast Γ x) (h : ∀ i, x i = y i) : Fast Γ y := funext h ▸ hx

theorem Fast.bit (Γ : World) (v : Bool) : Fast Γ (fun _ ↦ v) := by
  cases v
  · exact Builds.empty _
  · exact (Builds.empty Γ).pair (.empty Γ)

theorem Fast.casesBit {p : Γ → Bool} (hp : Fast Γ p)
    (ht : ∀ {Δ : World} (ρ : Access Δ Γ), (∀ i, p (ρ i) = true) →
      Fast Δ (fun i ↦ x (ρ i)))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ), (∀ i, ¬p (ρ i) = true) →
      Fast Δ (fun i ↦ x (ρ i))) : Fast Γ x :=
  hp.raw.branch (P := fun i ↦ p i = true) (fun i ↦ by rw [show code (p i) = Word.bit (p i) from rfl,
    Word.test_bit]) ht hf

end

end

end Papers.arxiv_2611_05981.Time
