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

public import Papers.arxiv_2611_05981.RevealRules

/-!
# Conditioning outside the surviving subtree preserves its marginals
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- Conditional support for a fixed starting solution. -/
abbrev supportAt (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (U R : Finset (Fin n)) := extensions F I U R (fun i ↦ x i)

theorem mem_supportAt :
    y ∈ supportAt F I x U R ↔
      (∀ j ∈ I, (F j).vars ⊆ U → (sat (F j) y).Nonempty) ∧
      ∀ i ∈ U, i ∈ R → y i = x i := by
  simp only [supportAt, extensions, mem_filter, mem_solutions, Satisfies]
  constructor
  · rintro ⟨hc, hp⟩
    exact ⟨fun j hj h ↦ hc j ⟨hj, h⟩, fun i hi h ↦ hp ⟨i, h⟩ hi⟩
  · rintro ⟨hc, hp⟩
    exact ⟨fun j hj ↦ hc j hj.1 hj.2, fun i h ↦ hp i h i.property⟩

theorem supportAt_congr (h : ∀ i ∈ U, i ∈ R ↔ i ∈ P) :
    supportAt F I x U R = supportAt F I x U P := by
  ext z
  simp only [mem_supportAt]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦
    imp_congr_left (h i hi)

theorem supportAt_local {z : Assignment n} (hy : y ∈ supportAt F I x U R)
    (h : ∀ i ∈ U, z i = y i) : z ∈ supportAt F I x U R := by
  obtain ⟨hc, hp⟩ := mem_supportAt.mp hy
  refine mem_supportAt.mpr ⟨?_, fun i hi hr ↦ (h i hi).trans (hp i hi hr)⟩
  intro j hj hu
  obtain ⟨u, h'⟩ := hc j hj hu
  obtain ⟨hv, ht⟩ := mem_sat.mp h'
  exact ⟨u, mem_sat.mpr ⟨hv, (h u (hu hv)).trans ht⟩⟩

private def exchangeOn (V : Finset (Fin n)) (p : Assignment n × Assignment n) :=
  ((fun i ↦ if i ∈ V then p.2 i else p.1 i), (fun i ↦ if i ∈ V then p.1 i else p.2 i))

private theorem exchange_twice (V : Finset (Fin n)) (p : Assignment n × Assignment n) :
    exchangeOn V (exchangeOn V p) = p := by
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ V <;> simp [exchangeOn, hi]

/-- Swap a subtree with an independent sample. The first support must
be closed under replacement by any locally feasible assignment. -/
theorem exchange_count {A : Finset (Assignment n)}
    (hsub : A ⊆ supportAt G J x V P)
    (he : ∀ y ∈ A, ∀ z ∈ supportAt G J x V P, (fun i ↦ if i ∈ V then z i else y i) ∈ A)
    (hv : v ∈ V) (b : Bool) :
    (A.filter fun z ↦ z v = b).card * (supportAt G J x V P).card =
      A.card * ((supportAt G J x V P).filter fun z ↦ z v = b).card := by
  let B := supportAt G J x V P
  have hs (p : Assignment n × Assignment n) (ha : p.1 ∈ A) (hb : p.2 ∈ B) :
      (exchangeOn V p).1 ∈ A ∧ (exchangeOn V p).2 ∈ B := by
    refine ⟨he _ ha _ hb, supportAt_local (hsub ha) ?_⟩
    intro i hi
    simp [exchangeOn, hi]
  rw [← card_product, ← card_product]
  refine card_bij' (fun p _ ↦ exchangeOn V p) (fun p _ ↦ exchangeOn V p) ?_ ?_
    (fun p _ ↦ exchange_twice _ _) (fun p _ ↦ exchange_twice _ _)
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    obtain ⟨ha', hb'⟩ := hs p ha hb
    exact mem_product.mpr ⟨ha', mem_filter.mpr ⟨hb', by simpa [exchangeOn, hv] using hc⟩⟩
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨hb, hc⟩ := mem_filter.mp hb
    obtain ⟨ha', hb'⟩ := hs p ha hb
    exact mem_product.mpr ⟨mem_filter.mpr ⟨ha', by simpa [exchangeOn, hv] using hc⟩, hb'⟩

/-- Subtree marginal with the revealed coordinates fixed to the input bits. -/
abbrev probAt (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (U R : Finset (Fin n)) (v : Fin n) (b : Bool) :=
  marginal F I U R (fun i ↦ x i) v b

theorem probAt_congr (h : ∀ i ∈ U, i ∈ R ↔ i ∈ P) (b : Bool) :
    probAt F I x U R v b = probAt F I x U P v b := by
  have he := supportAt_congr (F := F) (I := I) (x := x) h
  unfold supportAt at he
  simp only [probAt, marginal, he]

theorem probAt_eq (hx : Satisfies F I x) (U R : Finset (Fin n)) (v : Fin n) (b : Bool) :
    probAt F I x U R v b =
      ((supportAt F I x U R).filter fun z ↦ z v = b).card / ((supportAt F I x U R).card : ℝ) := by
  exact ite_eq_left ⟨x, extensions_self F I hx U R⟩

/-- Pinning deleted subtrees has no effect on the conditional probability
at a remaining variable. -/
theorem probAt_of_support (hx : Satisfies F I x) (hy : Satisfies G J x)
    (he : ∀ z, z ∈ supportAt F I x U R ↔
      z ∈ supportAt G J x V P ∧ ∀ i ∈ U, i ∉ V → z i = x i)
    (hv : v ∈ V) (b : Bool) :
    probAt F I x U R v b = probAt G J x V P v b := by
  have ha : 0 < (supportAt F I x U R).card := card_pos.mpr ⟨x, extensions_self F I hx U R⟩
  have hb : 0 < (supportAt G J x V P).card := card_pos.mpr ⟨x, extensions_self G J hy V P⟩
  rw [probAt_eq hx, probAt_eq hy, div_eq_div_iff (Nat.cast_pos.mpr ha).ne'
    (Nat.cast_pos.mpr hb).ne', mul_comm _ ((supportAt F I x U R).card : ℝ)]
  have hsub : supportAt F I x U R ⊆ supportAt G J x V P :=
    fun z hz ↦ ((he z).mp hz).1
  have hs (y) (hy : y ∈ supportAt F I x U R) (z) (hz : z ∈ supportAt G J x V P) :
      (fun i ↦ if i ∈ V then z i else y i) ∈ supportAt F I x U R := by
    refine (he _).mpr ⟨supportAt_local hz ?_, ?_⟩
    · intro i hi
      simp [hi]
    · intro i hi h
      simpa [h] using ((he _).mp hy).2 i hi h
  exact_mod_cast exchange_count hsub hs hv b

end

end

end Papers.arxiv_2611_05981.Reveal
