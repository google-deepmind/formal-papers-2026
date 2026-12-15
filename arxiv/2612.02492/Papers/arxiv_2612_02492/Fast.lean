module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinping Su, "Every finite p-group is a
   Cerny group", arXiv:2612.02492 (v1), https://arxiv.org/abs/2612.02492. Original paper
   copyright (c) 2026 Xinping Su, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_02492.Basic
public import Mathlib.GroupTheory.PGroup
import Papers.arxiv_2612_02492.Diameter
import Papers.arxiv_2612_02492.ModuleSpan

/-!
# The fast extension (Lemma 3)

Let `G` be a finite `p`-group acting on itself through an automaton whose alphabet contains the
left translations by a generating set `A`, and assume the automaton is synchronizing. If
`S ⊆ G` satisfies `p ∤ |S|`, then some word `w` of length at most `D + 1` has
`|w⁻¹(S)| > |S|` (`exists_fast_extension`).

The proof follows the paper: a singular letter `b` misses some state, so the vector
`z(y) = |b⁻¹(y)| - 1` is nonzero over `𝔽_p`; by the annihilator form of Lemma 2
(`eq_zero_of_sum_translates`) some translate `gS` has `|b⁻¹(gS)| ≢ |S| (mod p)`; since these
numbers average to `|S|`, one of them exceeds `|S|`, and a translation word for the inverse
element moves `S` onto that translate.

The paper states the lemma for nonempty proper `S`; both conditions are implied by
`p ∤ |S|` and the conclusion, so they are not needed as hypotheses.
-/

public section

namespace Papers.arxiv_2612_02492

variable {p : ℕ} [Fact p.Prime] {K G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {δ : K → G → G} {A : Set G}

/-- The number `c(y) = |b⁻¹(y)|` of states sent to `y` by the letter `b`. -/
private def fiber (δ : K → G → G) (b : K) (y : G) : ℕ :=
  (Finset.univ.filter fun x => δ b x = y).card

private theorem card_pre_image (b : K) (S : Finset G) (g : G) :
    (pre δ [b] (S.image (g * ·))).card = ∑ s ∈ S, fiber δ b (g * s) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := δ b) (t := S.image (g * ·))
    (fun x hx => by simpa using hx),
    Finset.sum_image (fun s _ t _ h => mul_left_cancel h)]
  refine Finset.sum_congr rfl fun s hs => ?_
  unfold fiber
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pre, run_cons, run_nil]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [h]
  exact Finset.mem_image_of_mem _ hs

omit [Group G] in
private theorem sum_fiber (b : K) : ∑ y, fiber δ b y = Fintype.card G := by
  unfold fiber
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (δ b x)),
    Finset.card_univ]

/-- The numbers `|b⁻¹(gS)|` sum to `|S| · n` over `g ∈ G`. -/
private theorem sum_sum_fiber (b : K) (S : Finset G) :
    ∑ g : G, ∑ s ∈ S, fiber δ b (g * s) = S.card * Fintype.card G := by
  rw [Finset.sum_comm]
  have h : ∀ s : G, ∑ g : G, fiber δ b (g * s) = Fintype.card G := fun s => by
    rw [← sum_fiber (δ := δ) b]
    exact Fintype.sum_equiv (Equiv.mulRight s) _ _ (fun g => rfl)
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, smul_eq_mul]

/-- Some translate `gS` has `|b⁻¹(gS)| ≠ |S|` (in fact `≢ |S| (mod p)`). -/
private theorem exists_fiber_ne (hG : IsPGroup p G) (b : K) (hb : ¬ Function.Injective (δ b))
    (S : Finset G) (hS : ¬ p ∣ S.card) : ∃ g : G, ∑ s ∈ S, fiber δ b (g * s) ≠ S.card := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ x, δ b x ≠ y := by
    by_contra h
    push Not at h
    exact hb (Finite.injective_iff_surjective.mpr h)
  by_contra hall
  push Not at hall
  have hz := eq_zero_of_sum_translates hG S hS (fun y => (fiber δ b y : ZMod p) - 1)
    (fun g => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hall g,
        Nat.cast_sum]
      exact sub_eq_zero.mpr rfl)
  have hy0 : fiber δ b y = 0 := by
    unfold fiber
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ => hy x
  have hzy := congrFun hz y
  rw [hy0, Nat.cast_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at hzy
  exact one_ne_zero hzy

/-- **Lemma 3** (fast extension). Let `G` be a finite `p`-group with a generating set `A` whose
left translations are letters of a synchronizing automaton. If `p ∤ |S|`, then some word `w` of
length at most `D + 1` satisfies `|w⁻¹(S)| > |S|`. -/
theorem exists_fast_extension (hG : IsPGroup p G) [Nontrivial G]
    (hA : Subgroup.closure A = ⊤) (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x)
    (hsync : IsSynchronizing δ) (S : Finset G) (hS : ¬ p ∣ S.card) :
    ∃ w : List K, S.card < (pre δ w S).card ∧ w.length ≤ transDiam δ A + 1 := by
  obtain ⟨b, hb⟩ := exists_not_injective hsync
  obtain ⟨g, hg⟩ := exists_fiber_ne hG b hb S hS
  obtain ⟨g', hg'⟩ : ∃ g', S.card < ∑ s ∈ S, fiber δ b (g' * s) := by
    by_contra hle
    push Not at hle
    have heq := (Finset.sum_eq_sum_iff_of_le (fun g _ => hle g)).mp (by
      rw [sum_sum_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
    exact hg (heq g (Finset.mem_univ g))
  obtain ⟨w, -, hlen, hact⟩ := hasTransWord_transDiam' hA hletter g'⁻¹
  refine ⟨b :: w, ?_, ?_⟩
  · have hpre : pre δ w S = S.image (g' * ·) := by
      ext x
      rw [mem_pre, hact, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨g'⁻¹ * x, hx, mul_inv_cancel_left g' x⟩
      · rintro ⟨s, hs, rfl⟩
        rwa [inv_mul_cancel_left]
    rw [← List.singleton_append, pre_append, hpre, card_pre_image]
    exact hg'
  · rw [List.length_cons]
    omega

end Papers.arxiv_2612_02492
