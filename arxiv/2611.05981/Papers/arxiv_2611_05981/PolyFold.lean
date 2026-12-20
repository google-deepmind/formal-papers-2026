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

public import Papers.arxiv_2611_05981.PolyFrame

/-!
# Compiling bounded folds and paying for every intermediate value
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open Program

theorem Program.iterate_spec {A B : Type} [Store A] [Store B] (l : List A)
    (f : List A → B) (p : Program) (port : Port) (e : Word) (b : ℕ)
    (h : ∀ x xs, x :: xs <:+ l →
      let acc := f xs
      let a := frame (code x) (code acc) e
      (p.runWith port a).value = code (f (x :: xs)) ∧ (p.runWith port a).ticks + a.size ≤ b) :
    let r := iterate (p.runWith port) e (code (f [])) (code l)
    r.value = code (f l) ∧ r.ticks ≤ (code (f [])).size + 1 + l.length * (b + b + 1) := by
  induction l with
  | nil => simp [code_nil, iterate, emit]
  | cons x xs ih =>
    obtain ⟨he, ht⟩ := ih (fun a r h' ↦ h a r (h'.trans (List.suffix_cons _ _)))
    obtain ⟨hf, hb⟩ := h x xs List.suffix_rfl
    simp only [code_cons, iterate, he, emit, hf, List.length_cons, Nat.succ_mul,
      true_and]
    have hu := size_le p port (frame (code x) (code (f xs)) e)
    rw [hf] at hu
    omega

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l : ∀ i, List (A i)}

theorem Fast.foldr_program (hl : Fast Γ l) (f : ∀ i, List (A i) → B i)
    (hz : Fast Γ (fun i ↦ f i []))
    (p : Program) (b : Γ → ℕ) (hb : Small Γ b)
    (h : ∀ i x xs, x :: xs <:+ l i →
      let acc := f i xs
      let a := frame (code x) (code acc) (Γ.input i)
      (p.runWith (Γ.port i) a).value = code (f i (x :: xs)) ∧
        (p.runWith (Γ.port i) a).ticks + a.size ≤ b i) :
    Fast Γ (fun i ↦ f i (l i)) := by
  have hi := (hz.fits.size.add (.const Γ 1)).add
    (hl.fits.length.mul ((hb.add hb).add (.const Γ 1)))
  have spec (i : Γ) := iterate_spec (l i) (f i) p (Γ.port i) (Γ.input i) (b i) (h i)
  obtain ⟨q, hq, hu⟩ := hl.raw
  obtain ⟨s, hs, hv⟩ := hz.raw
  refine ⟨.fold q s p, fun i ↦ ?_, ?_⟩
  · simp only [runWith, emit, hq, hs]
    exact (spec i).1
  · exact ((((hu.add hv).add hi).add hi).add (.const Γ 1)).mono fun i ↦ by
      simp only [runWith, emit, hq, hs]
      have ht := (spec i).2
      let step := p.runWith (Γ.port i)
      have hsize : ∀ y, (iterate step (Γ.input i) (code (f i [])) y).value.size ≤
          (iterate step (Γ.input i) (code (f i [])) y).ticks := by
        intro y
        cases y <;> rw [iterate] <;> simp only [emit] <;> omega
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left ht _)
        ((hsize _).trans ht)) _

/-- Only the current item and the accumulator are in the additional registers.
The suffix is a proof index and is never supplied to the program. -/
theorem Fast.scan (hl : Fast Γ l) (f : ∀ i, List (A i) → B i)
    (hz : Fast Γ (fun i ↦ f i []))
    (hs : ∀ {Δ : World} (ρ : Access Δ Γ) (r : ∀ i, List (A (ρ i))),
      (∀ i, r i <:+ l (ρ i)) → Fits Δ (fun i ↦ f (ρ i) (r i)))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (x : ∀ i, A (ρ i)) (r : ∀ i, List (A (ρ i))),
      (∀ i, x i :: r i <:+ l (ρ i)) → Fast Δ x →
      Fast Δ (fun i ↦ f (ρ i) (r i)) →
      Fast Δ (fun i ↦ f (ρ i) (x i :: r i))) :
    Fast Γ (fun i ↦ f i (l i)) := by
  let J := (i : Γ) × (a : A i) × {r : List (A i) // a :: r <:+ l i}
  let Δ := Γ.index J Sigma.fst
  let ρ : Access Δ Γ := .index Γ Sigma.fst
  let x : ∀ j : Δ, A (ρ j) := fun j ↦ j.2.1
  let r : ∀ j : Δ, List (A (ρ j)) := fun j ↦ j.2.2.val
  have hr (j : Δ) : x j :: r j <:+ l (ρ j) := j.2.2.property
  have hx : Fits Δ x := (hl.fits.along ρ).mem fun j ↦ (hr j).mem List.mem_cons_self
  have hacc := hs ρ r fun j ↦ (List.suffix_cons _ _).trans (hr j)
  have hfr := hx.pair hacc
  let Θ := Δ.push _ hfr
  let σ : Access Θ Γ := ρ.comp (Access.pop hfr)
  have ht := Fast.top hfr
  obtain ⟨p, hp, hticks⟩ := (hf σ x r hr ht.fst ht.snd).raw
  obtain ⟨d, hd⟩ := hticks.add (Small.env Θ)
  exact hl.foldr_program f hz p _ (.pow_scale Γ d) fun i a xs h ↦
    ⟨hp ⟨i, a, xs, h⟩, hd ⟨i, a, xs, h⟩⟩

end

end

end Papers.arxiv_2611_05981.Time
