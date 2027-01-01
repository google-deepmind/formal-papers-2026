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
import Papers.arxiv_2612_02492.Diameter
import Papers.arxiv_2612_02492.Krylov
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# The slow extension (Lemma 4)

Let `G` be any finite group acting on itself through an automaton whose alphabet contains the
left translations by a generating set `A`, and assume the automaton is synchronizing. Every
nonempty proper `S ⊆ G` has a word `w` of length at most `D + n - 1` with `|w⁻¹(S)| > |S|`
(`exists_slow_extension`, stated as `|w| + 1 ≤ D + n` to avoid truncated subtraction).

The proof follows the paper. Writing `P_u v = v ∘ u` for the action of a word on `ℚ^G`, the
vectors `f_g(x) = n · 1_S(g x) - |S|` (the paper's `1_S(g x) - |S| / n`, scaled by `n`) sum to
zero over `g`, while a reset word makes `∑_x (P_u f_g)(x)` nonzero for a suitable `g`. A Krylov
argument (`exists_short_act`) gives such a word with `|u| ≤ n - 1`; since the values for that
`u` sum to zero over `g`, one is positive, and a translation word for that `g` completes the
extension. The paper works over `ℝ`; the argument is identical over `ℚ`.
-/

public section

namespace Papers.arxiv_2612_02492

variable {K G : Type*} {δ : K → G → G} {A : Set G}

/-- The pullback map `v ↦ v ∘ δ c` on `ℚ^G`. -/
private noncomputable def pull (δ : K → G → G) (c : K) : (G → ℚ) →ₗ[ℚ] (G → ℚ) :=
  LinearMap.funLeft ℚ ℚ (δ c)

private theorem pull_apply (c : K) (v : G → ℚ) (x : G) : pull δ c v x = v (δ c x) := rfl

private theorem act_pull (u : List K) (v : G → ℚ) (x : G) :
    act (pull δ) u v x = v (run δ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih => rw [act_cons, pull_apply, ih, run_cons]

variable [Fintype G]

/-- The scaled vector `f_g(x) = n · 1_S(g x) - |S|`. -/
private def fvec [Group G] [DecidableEq G] (S : Finset G) (g x : G) : ℚ :=
  (Fintype.card G : ℚ) * (if g * x ∈ S then 1 else 0) - S.card

/-- The functional `v ↦ ∑_x v x`. -/
private def total : (G → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ x, v x
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

private theorem total_apply (v : G → ℚ) : total v = ∑ x, v x := rfl

variable [Group G] [DecidableEq G]

private theorem sum_ind (S : Finset G) (z : G) :
    ∑ g : G, (if g * z ∈ S then (1 : ℚ) else 0) = S.card := by
  rw [Fintype.sum_equiv (Equiv.mulRight z) (fun g => if g * z ∈ S then (1 : ℚ) else 0)
    (fun y => if y ∈ S then (1 : ℚ) else 0)
    (fun g => rfl), Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private theorem sum_fvec (S : Finset G) (z : G) : ∑ g : G, fvec S g z = 0 := by
  unfold fvec
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_self]

/-- The values `∑_x (P_u f_g)(x)` sum to zero over `g`. -/
private theorem total_act_sum (S : Finset G) (u : List K) :
    ∑ g : G, total (act (pull δ) u (fvec S g)) = 0 := by
  have h : ∀ g, total (act (pull δ) u (fvec S g)) = ∑ x, fvec S g (run δ u x) := fun g => by
    rw [total_apply]
    exact Finset.sum_congr rfl fun x _ => act_pull u _ x
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_comm]
  exact Finset.sum_eq_zero fun x _ => sum_fvec S (run δ u x)

/-- A reset word makes some value `∑_x (P_u f_g)(x)` nonzero. -/
private theorem exists_total_ne (hsync : IsSynchronizing δ) {S : Finset G} (hS0 : S.Nonempty)
    (hS1 : S.card < Fintype.card G) :
    ∃ y ∈ Set.range (fvec S), ∃ u : List K, total (act (pull δ) u y) ≠ 0 := by
  obtain ⟨u, r, hr⟩ := hsync
  obtain ⟨s, hs⟩ := hS0
  refine ⟨fvec S (s * r⁻¹), ⟨_, rfl⟩, u, ?_⟩
  have hval : ∀ x, act (pull δ) u (fvec S (s * r⁻¹)) x = Fintype.card G - S.card := by
    intro x
    rw [act_pull, hr, fvec, inv_mul_cancel_right, ite_eq_left hs, mul_one]
  rw [total_apply, Finset.sum_congr rfl fun x _ => hval x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hpos : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hlt : (S.card : ℚ) < Fintype.card G := by exact_mod_cast hS1
  exact mul_ne_zero hpos.ne' (sub_ne_zero.mpr hlt.ne')

/-- A positive value for `g` yields the extension `u` followed by a word acting as `g`. -/
private theorem card_lt_of_total_pos {S : Finset G} {u w : List K} {g : G}
    (hact : ∀ x, run δ w x = g * x) (hpos : 0 < total (act (pull δ) u (fvec S g))) :
    S.card < (pre δ (u ++ w) S).card := by
  have hpre : pre δ (u ++ w) S = Finset.univ.filter fun x => g * run δ u x ∈ S := by
    ext x
    rw [mem_pre, run_append, hact]
    simp
  have htot : total (act (pull δ) u (fvec S g)) =
      Fintype.card G * (((pre δ (u ++ w) S).card : ℚ) - S.card) := by
    rw [total_apply, Finset.sum_congr rfl fun x _ => act_pull u (fvec S g) x]
    unfold fvec
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hpre, mul_sub]
  rw [htot] at hpos
  by_contra hle
  have hle' : ((pre δ (u ++ w) S).card : ℚ) ≤ S.card := by exact_mod_cast not_lt.mp hle
  nlinarith [Nat.cast_nonneg (α := ℚ) (Fintype.card G)]

/-- **Lemma 4** (slow extension). Let `G` be a finite group with a generating set `A` whose
left translations are letters of a synchronizing automaton. Every nonempty proper `S ⊆ G` has a
word `w` with `|w⁻¹(S)| > |S|` and `|w| ≤ D + n - 1`, stated as `|w| + 1 ≤ D + n`. -/
theorem exists_slow_extension (hA : Subgroup.closure A = ⊤)
    (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x) (hsync : IsSynchronizing δ)
    (S : Finset G) (hS0 : S.Nonempty) (hS1 : S.card < Fintype.card G) :
    ∃ w : List K, S.card < (pre δ w S).card ∧
      w.length + 1 ≤ transDiam δ A + Fintype.card G := by
  obtain ⟨_, ⟨g, rfl⟩, u, hlen, hne⟩ := exists_short_act (pull δ) (Set.range (fvec S)) total
    (exists_total_ne hsync hS0 hS1)
  obtain ⟨g', -, hpos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
    (fun g => total (act (pull δ) u (fvec S g))) (total_act_sum S u)
    ⟨g, Finset.mem_univ g, hne⟩
  obtain ⟨w, -, hwlen, hact⟩ := hasTransWord_transDiam' hA hletter g'
  refine ⟨u ++ w, card_lt_of_total_pos hact hpos, ?_⟩
  rw [Module.finrank_fintype_fun_eq_card] at hlen
  rw [List.length_append]
  omega

end Papers.arxiv_2612_02492
