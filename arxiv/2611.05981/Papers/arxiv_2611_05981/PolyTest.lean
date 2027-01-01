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

public import Papers.arxiv_2611_05981.PolyData

/-!
# Tests, conditionals, equality and ordering
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ Δ : World} {A : Γ → Type} [∀ i, Store (A i)]
  {x y : ∀ i, A i} {p q : Γ → Prop} {b : Γ → Bool}

/-- A uniform polynomial-time decision procedure on encoded inputs. -/
@[expose] def Test (Γ : World) (p : Γ → Prop) : Prop :=
  ∃ b : Γ → Bool, Fast Γ b ∧ ∀ i, b i = true ↔ p i

theorem Fast.isTrue (hb : Fast Γ b) : Test Γ (fun i ↦ b i = true) :=
  ⟨b, hb, fun _ ↦ Iff.rfl⟩

theorem Builds.test {w : Γ → Word} (hw : Builds Γ w) :
    Test Γ (fun i ↦ (w i).test = true) := by
  refine ⟨fun i ↦ (w i).test, ?_, fun _ ↦ Iff.rfl⟩
  refine hw.branch (P := fun i ↦ (w i).test = true) (fun _ ↦ Iff.rfl) ?_ ?_
  · intro Δ ρ h
    exact (Fast.bit Δ true).raw.congr fun i ↦ congrArg code (h i).symm
  · intro Δ ρ h
    exact (Fast.bit Δ false).raw.congr fun i ↦ congrArg code
      ((Bool.not_eq_true _).mp (h i)).symm

namespace Test

theorem along (hp : Test Γ p) (ρ : Access Δ Γ) : Test Δ (fun i ↦ p (ρ i)) := by
  obtain ⟨b, hb, h⟩ := hp
  exact ⟨_, hb.along ρ, fun i ↦ h _⟩

theorem congr (hp : Test Γ p) (h : ∀ i, p i ↔ q i) : Test Γ q := by
  obtain ⟨b, hb, h'⟩ := hp
  exact ⟨b, hb, fun i ↦ (h' i).trans (h i)⟩

theorem branch (hp : Test Γ p)
    (ht : ∀ {Δ : World} (ρ : Access Δ Γ), (∀ i, p (ρ i)) → Fast Δ (fun i ↦ x (ρ i)))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ), (∀ i, ¬p (ρ i)) → Fast Δ (fun i ↦ x (ρ i))) :
    Fast Γ x := by
  obtain ⟨b, hb, h⟩ := hp
  exact hb.casesBit (fun ρ h' ↦ ht ρ fun i ↦ (h _).mp (h' i))
    (fun ρ h' ↦ hf ρ fun i ↦ (h _).not.mp (h' i))

theorem decide [∀ i, Decidable (p i)] (hp : Test Γ p) :
    Fast Γ (fun i ↦ Decidable.decide (p i)) := by
  obtain ⟨b, hb, h⟩ := hp
  exact hb.congr fun i ↦ Bool.eq_iff_iff.mpr ((h i).trans decide_eq_true_iff.symm)

theorem ite [∀ i, Decidable (p i)] (hp : Test Γ p) (hx : Fast Γ x) (hy : Fast Γ y) :
    Fast Γ (fun i ↦ if p i then x i else y i) :=
  hp.branch (fun ρ h ↦ (hx.along ρ).congr fun i ↦ (ite_eq_left (h i)).symm)
    (fun ρ h ↦ (hy.along ρ).congr fun i ↦ (ite_eq_right (h i)).symm)

theorem not (hp : Test Γ p) : Test Γ (fun i ↦ ¬p i) := by
  classical
  exact ((hp.ite (.bit Γ false) (.bit Γ true)).isTrue).congr fun i ↦ by simp

theorem and (hp : Test Γ p) (hq : Test Γ q) : Test Γ (fun i ↦ p i ∧ q i) := by
  classical
  exact (hp.ite hq.decide (.bit Γ false)).isTrue.congr fun i ↦ by simp

theorem or (hp : Test Γ p) (hq : Test Γ q) : Test Γ (fun i ↦ p i ∨ q i) := by
  classical
  exact (hp.not.and hq.not).not.congr fun i ↦ by tauto

theorem imp (hp : Test Γ p) (hq : Test Γ q) : Test Γ (fun i ↦ p i → q i) := by
  classical
  exact (hp.not.or hq).congr fun i ↦ by tauto

end Test

namespace Fast

theorem rawLt (hx : Fast Γ x) (hy : Fast Γ y) :
    Test Γ (fun i ↦ code (x i) < code (y i)) :=
  ⟨_, hx.raw.lt hy.raw, fun _ ↦ Iff.rfl⟩

theorem eq [∀ i, Separates (A i)] (hx : Fast Γ x) (hy : Fast Γ y) :
    Test Γ (fun i ↦ x i = y i) :=
  ((hx.rawLt hy).or (hy.rawLt hx)).not.congr fun i ↦ by
    rw [← ne_iff_lt_or_gt, not_not, Separates.inj.eq_iff]

theorem ne [∀ i, Separates (A i)] (hx : Fast Γ x) (hy : Fast Γ y) :
    Test Γ (fun i ↦ x i ≠ y i) := (hx.eq hy).not

variable [∀ i, LinearOrder (A i)] [∀ i, Ordered (A i)]

theorem lt (hx : Fast Γ x) (hy : Fast Γ y) : Test Γ (fun i ↦ x i < y i) :=
  (hx.rawLt hy).congr fun _ ↦ Ordered.strict.lt_iff_lt

theorem le (hx : Fast Γ x) (hy : Fast Γ y) : Test Γ (fun i ↦ x i ≤ y i) :=
  (hy.lt hx).not.congr fun _ ↦ not_lt

end Fast

end

end

end Papers.arxiv_2611_05981.Time
