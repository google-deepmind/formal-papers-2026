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

public import Papers.arxiv_2611_05981.ConnectProbability

/-!
# Uniform decoding on a large set of bit strings
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

section

open Finset

variable {A B C D : Type} {S : Finset A} {T : Finset C} {f : A → B} {g : C → D}

/-- Any two output fibers on S are related by an injection induced by
a permutation of the input. The decoder is total, including outside S. -/
@[expose] def Balanced (S : Finset A) (f : A → B) : Prop :=
  ∀ x y, ∃ e : Equiv.Perm A, ∀ a ∈ S, f a = x → e a ∈ S ∧ f (e a) = y

theorem Balanced.prod (hf : Balanced S f) (hg : Balanced T g) :
    Balanced (S ×ˢ T) (Prod.map f g) := by
  rintro ⟨x, z⟩ ⟨y, w⟩
  obtain ⟨e, he⟩ := hf x y
  obtain ⟨p, hp⟩ := hg z w
  refine ⟨Equiv.prodCongr e p, ?_⟩
  rintro ⟨a, b⟩ h hab
  obtain ⟨ha, hb⟩ := mem_product.mp h
  have h1 := he a ha (congrArg Prod.fst hab)
  have h2 := hp b hb (congrArg Prod.snd hab)
  exact ⟨mem_product.mpr ⟨h1.1, h2.1⟩, Prod.ext h1.2 h2.2⟩

theorem Balanced.tuple (hf : Balanced S f) (d : ℕ) :
    Balanced (Fintype.piFinset fun _ : Fin d ↦ S) (fun a i ↦ f (a i)) := by
  intro x y
  choose e he using fun i ↦ hf (x i) (y i)
  refine ⟨Equiv.piCongrRight e, fun a ha hx ↦ ?_⟩
  have ht (i) := he i (a i) (Fintype.mem_piFinset.mp ha i) (congrFun hx i)
  exact ⟨Fintype.mem_piFinset.mpr fun i ↦ (ht i).1, funext fun i ↦ (ht i).2⟩

theorem balanced_id (A : Type) [Fintype A] :
    Balanced univ (id : A → A) := by
  classical
  intro x y
  exact ⟨Equiv.swap x y, fun a _ h ↦ ⟨mem_univ _, by change a = x at h; simp [h]⟩⟩

theorem Balanced.card [DecidableEq B] (h : Balanced S f) (x y : B) :
    #{a ∈ S | f a = x} = #{a ∈ S | f a = y} := by
  have ht (x y : B) : #{a ∈ S | f a = x} ≤ #{a ∈ S | f a = y} := by
    obtain ⟨e, he⟩ := h x y
    exact card_le_card_of_injOn e (fun a ha ↦ mem_filter.mpr
      (he a (mem_filter.mp ha).1 (mem_filter.mp ha).2)) e.injective.injOn
  exact le_antisymm (ht x y) (ht y x)

theorem Balanced.count [Fintype B] [DecidableEq B] (h : Balanced S f) (y : B) :
    S.card = Fintype.card B * #{a ∈ S | f a = y} := by
  have hh := sum_fiberwise S f (fun _ ↦ (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  rw [← hh, sum_congr rfl (fun i _ ↦ h.card i y), sum_const, card_univ, smul_eq_mul]

theorem Balanced.event [Fintype B] (h : Balanced S f) (U : Finset B) [DecidableEq B] :
    (S.filter fun a ↦ f a ∈ U).card * Fintype.card B = S.card * U.card := by
  have he : (S.filter fun a ↦ f a ∈ U).card = ∑ b ∈ U, #{a ∈ S | f a = b} := by
    have hh := sum_fiberwise S f (fun a ↦ if f a ∈ U then 1 else (0 : ℕ))
    rw [sum_boole, Nat.cast_id] at hh
    rw [← hh, ← sum_filter_of_ne (s := univ) (p := fun b ↦ b ∈ U) (by
      intro b _ hn
      by_contra hb
      apply hn
      exact sum_eq_zero fun a ha ↦ ite_eq_right (by rw [(mem_filter.mp ha).2]; exact hb))]
    rw [show univ.filter (fun b ↦ b ∈ U) = U by ext; simp]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [sum_congr rfl (fun a ha ↦ ite_eq_left (by rw [(mem_filter.mp ha).2]; exact hb)),
      sum_const, smul_eq_mul, mul_one]
  rw [he, sum_mul]
  exact (sum_congr rfl (fun b _ ↦ (mul_comm _ _).trans (h.count b).symm)).trans
    (by rw [sum_const, smul_eq_mul, mul_comm])

end

end

end Papers.arxiv_2611_05981.FairBits
