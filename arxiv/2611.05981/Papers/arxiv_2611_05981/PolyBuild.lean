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

public import Papers.arxiv_2611_05981.PolyWorld

/-!
# Compositional rules for the machine
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ Δ Θ : World}

namespace Builds

open Program

variable {x y : Γ → Word}

theorem along (hx : Builds Γ x) (ρ : Access Δ Γ) : Builds Δ (fun i ↦ x (ρ i)) := by
  have hs := hx.size.along ρ
  obtain ⟨p, hp, ht⟩ := hx
  obtain ⟨q, hq, hu⟩ := ρ.read
  refine ⟨.call p q, fun i ↦ ?_, ?_⟩
  · rw [runWith, hq, ← ρ.records]
    exact hp _
  · exact (((hu.add (ht.along ρ)).add hs).add (.const Δ 1)).mono fun i ↦ by
      rw [runWith, hq, ← ρ.records]
      simp only [emit, hp, le_refl]

theorem congr (hx : Builds Γ x) (h : ∀ i, x i = y i) : Builds Γ y := funext h ▸ hx

theorem input (Γ : World) : Builds Γ Γ.input := by
  refine ⟨.input, fun i ↦ rfl, ?_⟩
  exact ((Small.env Γ).add (.const Γ 1)).mono fun i ↦ by simp [runWith, emit]

theorem empty (Γ : World) : Builds Γ (fun _ ↦ .nil) :=
  ⟨.empty, fun _ ↦ rfl, .const _ 2⟩

theorem head (hx : Builds Γ x) : Builds Γ (fun i ↦ (x i).head) := by
  have hs := hx.size
  obtain ⟨p, hp, ht⟩ := hx
  refine ⟨.head p, fun i ↦ ?_, ?_⟩
  · simp only [runWith, emit, hp]
  · exact ((ht.add hs).add (.const Γ 1)).mono fun i ↦ by
      simp only [runWith, emit, hp]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Word.size_head _) _) _

theorem tail (hx : Builds Γ x) : Builds Γ (fun i ↦ (x i).tail) := by
  have hs := hx.size
  obtain ⟨p, hp, ht⟩ := hx
  refine ⟨.tail p, fun i ↦ ?_, ?_⟩
  · simp only [runWith, emit, hp]
  · exact ((ht.add hs).add (.const Γ 1)).mono fun i ↦ by
      simp only [runWith, emit, hp]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Word.size_tail _) _) _

theorem pair (hx : Builds Γ x) (hy : Builds Γ y) :
    Builds Γ (fun i ↦ .pair (x i) (y i)) := by
  have hs := (hx.size.add hy.size).add (.const Γ 1)
  obtain ⟨p, hp, ht⟩ := hx
  obtain ⟨q, hq, hu⟩ := hy
  refine ⟨.pair p q, fun i ↦ ?_, ?_⟩
  · simp only [runWith, emit, hp, hq]
  · exact (((ht.add hu).add hs).add (.const Γ 1)).mono fun i ↦ by
      simp only [runWith, emit, hp, hq, Word.size, le_refl]

theorem lt (hx : Builds Γ x) (hy : Builds Γ y) :
    Builds Γ (fun i ↦ .bit ((x i).less (y i))) := by
  have hs := (hx.size.add hy.size).pow 2
  obtain ⟨p, hp, ht⟩ := hx
  obtain ⟨q, hq, hu⟩ := hy
  refine ⟨.lt p q, fun i ↦ ?_, ?_⟩
  · simp only [runWith, emit, hp, hq]
  · exact (((ht.add hu).add hs).add (.const Γ 4)).mono fun i ↦ by
      simp only [runWith, emit, hp, hq]
      have := Word.size_bit ((x i).less (y i))
      omega

theorem fetch (hx : Builds Γ x)
    (hs : Small Γ (fun i ↦ (Γ.port i (x i)).value.size))
    (hw : Small Γ (fun i ↦ (Γ.port i (x i)).ticks)) :
    Builds Γ (fun i ↦ (Γ.port i (x i)).value) := by
  obtain ⟨p, hp, ht⟩ := hx
  refine ⟨.fetch p, fun i ↦ ?_, ?_⟩
  · simp only [runWith, emit, hp]
  · exact (((ht.add hw).add hs).add (.const Γ 1)).mono fun i ↦ by
      simp only [runWith, emit, hp, le_refl]

end Builds

/-- Read successive outer frames. -/
@[expose] def Access.comp (ρ : Access Δ Γ) (σ : Access Θ Δ) : Access Θ Γ :=
  ⟨fun i ↦ ρ (σ i), fun i ↦ (ρ.same _).trans (σ.same i), ρ.read.along σ,
    fun i ↦ (ρ.records _).trans (σ.records i)⟩

/-- Restrict a world to the instances that take a specified branch. -/
@[expose] def World.on (Γ : World) (P : Γ → Prop) : World where
  pt := {i : Γ // P i}
  input i := Γ.input i.1
  scale i := Γ.scale i.1
  port i := Γ.port i.1
  two i := Γ.two i.1
  bounded := by
    obtain ⟨d, hd⟩ := Γ.bounded
    exact ⟨d, fun i ↦ hd i.1⟩

/-- The registers do not change on entering a conditional. -/
@[expose] def Access.on (Γ : World) (P : Γ → Prop) : Access (Γ.on P) Γ :=
  ⟨fun i ↦ i.val, fun _ ↦ rfl, Builds.input _, fun _ ↦ rfl⟩

open Program in
theorem Builds.branch {x b : Γ → Word} {P : Γ → Prop} (hb : Builds Γ b)
    (h : ∀ i, (b i).test = true ↔ P i)
    (ht : ∀ {Δ : World} (ρ : Access Δ Γ), (∀ i, P (ρ i)) → Builds Δ (fun i ↦ x (ρ i)))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ), (∀ i, ¬P (ρ i)) → Builds Δ (fun i ↦ x (ρ i))) :
    Builds Γ x := by
  obtain ⟨p, hp, a, ha⟩ := ht (Access.on Γ P) (fun i ↦ i.property)
  obtain ⟨q, hq, d, hd⟩ := hf (Access.on Γ (fun i ↦ ¬P i)) (fun i ↦ i.property)
  obtain ⟨r, hr, he⟩ := hb
  refine ⟨.cond r p q, fun i ↦ ?_, ?_⟩
  · simp only [runWith, emit]
    split <;> rename_i hi <;> rw [hr, h] at hi
    · exact hp ⟨i, hi⟩
    · exact hq ⟨i, hi⟩
  · have hs := (Small.pow_scale Γ a).add (.pow_scale Γ d)
    exact (((he.add hs).add hs).add (.const Γ 1)).mono fun i ↦ by
      simp only [runWith, emit]
      split <;> rename_i hi <;> rw [hr, h] at hi
      · have hu : (p.runWith (Γ.port i) (Γ.input i)).ticks ≤ Γ.scale i ^ a := ha ⟨i, hi⟩
        have := size_le p (Γ.port i) (Γ.input i)
        omega
      · have hu : (q.runWith (Γ.port i) (Γ.input i)).ticks ≤ Γ.scale i ^ d := hd ⟨i, hi⟩
        have := size_le q (Γ.port i) (Γ.input i)
        omega

end

end

end Papers.arxiv_2611_05981.Time
