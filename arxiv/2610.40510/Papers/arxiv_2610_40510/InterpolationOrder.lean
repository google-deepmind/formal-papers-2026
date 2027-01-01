module

/-
Formalization of Lemmas 4.5 and 4.25 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.InterpolationStep
public import Papers.arxiv_2610_40510.InterpolationPath
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation on a uniform ordering of the half-edges

Pair consecutive positions from the left and attach independent fields from the right.
Permuting unused positions preserves the current weight, so the increments averaged over
permutations can be computed at any free position or ordered pair of distinct free positions.
-/

public section
namespace Papers.arxiv_2610_40510.Interpolation

open Finset Function
open scoped BigOperators

variable {S Θ U J : Type*} [Fintype Θ] [Fintype J] [DecidableEq J]

/-- Independent copies of the same finite law, indexed by the half-edges. -/
@[expose] noncomputable def Law.iid (p : Law Θ) (J : Type*) [Fintype J] [DecidableEq J] :
    Law (J → Θ) where
  p t := ∏ j, p.p (t j)
  nonneg _ := prod_nonneg fun _ _ => p.nonneg _
  total := by
    rw [← Fintype.prod_sum (fun _ : J => p.p)]
    simp [p.total]

private def swapAt (j : J) : Equiv.Perm ((J → Θ) × Θ) :=
  let e := fun z : (J → Θ) × Θ => (update z.1 j z.2, z.1 j)
  have he : Involutive e := by
    rintro ⟨t, a⟩
    simp [e]
  ⟨e, e, he, he⟩

private lemma iid_exchange (p : Law Θ) (j : J) (t : J → Θ) (a : Θ) :
    (p.iid J).p t * p.p a = (p.iid J).p (update t j a) * p.p (t j) := by
  change (∏ i, p.p (t i)) * p.p a = (∏ i, p.p (update t j a i)) * p.p (t j)
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => p.p (update t j a i))
    (mem_univ j), update_self]
  have he : ∏ i ∈ univ.erase j, p.p (update t j a i) = ∏ i ∈ univ.erase j, p.p (t i) :=
    prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
  rw [he]
  ring

lemma Law.resample (p : Law Θ) (j : J) (f : (J → Θ) → Θ → ℝ)
    (hf : ∀ t a, f (update t j a) a = f t a) :
    ∑ t, (p.iid J).p t * f t (t j) = ∑ t, (p.iid J).p t * ∑ a, p.p a * f t a := by
  let L := fun z : (J → Θ) × Θ => (p.iid J).p z.1 * p.p z.2 * f z.1 z.2
  let R := fun z : (J → Θ) × Θ => (p.iid J).p z.1 * p.p z.2 * f z.1 (z.1 j)
  have he : ∑ z, L z = ∑ z, R z := by
    refine Fintype.sum_equiv (swapAt j) L R ?_
    rintro ⟨t, a⟩
    change (p.iid J).p t * p.p a * f t a =
      (p.iid J).p (update t j a) * p.p (t j) * f (update t j a) (update t j a j)
    rw [iid_exchange p j t a, update_self, hf]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [L, R, mul_assoc, ← mul_sum, ← sum_mul, p.total, one_mul] at he
  exact he.symm

/-- The order of the positions before a uniform permutation is applied. -/
structure Order (J : Type*) (M : ℕ) where
  /-- Position with index `i`. Only the first `2M` values are used. -/
  atPos : ℕ → J
  /-- Distinct positions in the specified range. -/
  inj : ∀ {i j}, i < 2 * M → j < 2 * M → atPos i = atPos j → i = j
  /-- The positions exhaust the half-edges. -/
  covers : ∀ x, ∃ i < 2 * M, atPos i = x

/-- Spin configurations with a priori weights and a spin at each half-edge. -/
structure Ensemble (U J S : Type*) where
  /-- Activity product before the edges and fields are added. -/
  prior : U → ℝ
  /-- Every configuration has positive weight initially. -/
  positive : ∀ u, 0 < prior u
  /-- Spin observed at the incident vertex of a half-edge. -/
  spin : U → J → S

namespace Order

variable [Fintype S] {M : ℕ} (o : Order J M) (A : Model S Θ) (E : Ensemble U J S)
  (p : Law Θ)

/-- Weight with the first `2k` positions paired and the last `l` positions carrying fields. -/
@[expose] noncomputable def weight (σ : Equiv.Perm J) (k l : ℕ) (t : J → Θ) (u : U) : ℝ :=
  E.prior u * (∏ i ∈ range k, A.bond
    (.inl (E.spin u (σ (o.atPos (2 * i))))) (.inl (E.spin u (σ (o.atPos (2 * i + 1)))))) *
    ∏ i ∈ range l, A.bond (.inl (E.spin u (σ (o.atPos (2 * M - (i + 1))))))
      (.inr (t (σ (o.atPos (2 * M - (i + 1))))))

omit [Fintype Θ] [Fintype J] [DecidableEq J] in
lemma weight_pos (σ : Equiv.Perm J) (k l : ℕ) (t : J → Θ) (u : U) :
    0 < o.weight A E σ k l t u :=
  mul_pos (mul_pos (E.positive u) (prod_pos fun _ _ => A.bond_pos _ _))
    (prod_pos fun _ _ => A.bond_pos _ _)

omit [Fintype Θ] [Fintype J] [DecidableEq J] in
lemma weight_pair (σ : Equiv.Perm J) (k l : ℕ) :
    o.weight A E σ (k + 1) l = A.addBond E.spin (o.weight A E σ k l)
      (.inl (σ (o.atPos (2 * k)))) (.inl (σ (o.atPos (2 * k + 1)))) := by
  funext t u
  simp only [weight, prod_range_succ, Model.addBond, Sum.map_inl]
  ring

omit [Fintype Θ] [Fintype J] [DecidableEq J] in
lemma weight_site (σ : Equiv.Perm J) (k l : ℕ) (t : J → Θ) :
    let x := σ (o.atPos (2 * M - (l + 1)))
    o.weight A E σ k (l + 1) t =
      A.addBond E.spin (o.weight A E σ k l) (.inl x) (.inr (t x)) t := by
  funext u
  simp only [weight, prod_range_succ, Model.addBond, Sum.map_inl, Sum.map_inr, id_eq, mul_assoc]

/-- The positions left over between the pairs and the fields. -/
@[expose] def Free (o : Order J M) (k l : ℕ) (x : J) : Prop :=
  ∃ i, 2 * k ≤ i ∧ i + l < 2 * M ∧ o.atPos i = x

omit [Fintype J] [DecidableEq J] in
private lemma not_free_left {k l i : ℕ} (hi : i < 2 * k) (hm : 2 * k ≤ 2 * M) :
    ¬o.Free k l (o.atPos i) := by
  rintro ⟨j, hj, hj', he⟩
  have := o.inj (by omega : j < 2 * M) (by omega : i < 2 * M) he
  omega

omit [Fintype J] [DecidableEq J] in
private lemma not_free_right {k l i : ℕ} (hi : i < l) (hm : l ≤ 2 * M) :
    ¬o.Free k l (o.atPos (2 * M - (i + 1))) := by
  rintro ⟨j, hj, hj', he⟩
  have := o.inj (by omega : j < 2 * M) (by omega : 2 * M - (i + 1) < 2 * M) he
  omega

omit [Fintype Θ] [Fintype J] in
lemma weight_update (σ : Equiv.Perm J) {k l : ℕ} (hm : l ≤ 2 * M)
    {x : J} (hx : o.Free k l x) (t : J → Θ) (a : Θ) :
    o.weight A E σ k l (update t (σ x) a) = o.weight A E σ k l t := by
  funext u
  unfold weight
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hn : o.atPos (2 * M - (i + 1)) ≠ x :=
    fun he => o.not_free_right (mem_range.mp hi) hm (he.symm ▸ hx)
  rw [update_of_ne (σ.injective.ne hn)]

omit [Fintype Θ] [Fintype J] [DecidableEq J] in
lemma weight_perm (σ τ : Equiv.Perm J) {k l : ℕ} (hm : 2 * k + l ≤ 2 * M)
    (hτ : ∀ x, ¬o.Free k l x → τ x = x) :
    o.weight A E (σ * τ) k l = o.weight A E σ k l := by
  funext t u
  unfold weight
  congr 1
  · congr 1
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [Equiv.Perm.mul_apply, hτ _ (o.not_free_left
      (by omega : 2 * i < 2 * k) (by omega)), hτ _ (o.not_free_left
      (by omega : 2 * i + 1 < 2 * k) (by omega))]
  · refine prod_congr rfl fun i hi => ?_
    simp only [Equiv.Perm.mul_apply, hτ _ (o.not_free_right (mem_range.mp hi) (by omega))]

omit [Fintype J] [DecidableEq J] in
private lemma move_two {a b c d : J} {P : J → Prop} (ha : P a) (hb : P b)
    (hc : P c) (hd : P d) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm J, τ a = c ∧ τ b = d ∧ ∀ x, ¬P x → τ x = x := by
  classical
  let e := Equiv.swap a c
  have he : e a = c := Equiv.swap_apply_left _ _
  have hne : c ≠ e b := he ▸ e.injective.ne hab
  refine ⟨e.trans (Equiv.swap (e b) d), ?_, Equiv.swap_apply_left _ _, fun x hx => ?_⟩
  · rw [Equiv.trans_apply, he, Equiv.swap_apply_of_ne_of_ne hne hcd]
  · have hfix : e x = x :=
      Equiv.swap_apply_of_ne_of_ne (ne_of_apply_ne P (fun h => hx (h.symm ▸ ha)))
        (fun h => hx (h.symm ▸ hc))
    have hxb : x ≠ e b := hfix ▸ e.injective.ne (show x ≠ b from fun h => hx (h.symm ▸ hb))
    rw [Equiv.trans_apply, hfix, Equiv.swap_apply_of_ne_of_ne hxb (fun h => hx (h.symm ▸ hd))]

variable [Fintype U] (m : ℝ)

/-- Expected log fractional moment with `k` pairs and `l` sites. -/
@[expose] noncomputable def path (k l : ℕ) : ℝ :=
  𝔼 σ : Equiv.Perm J, logMoment (p.iid J) m (o.weight A E σ k l)

lemma path_pair {k l : ℕ} (hm : 2 * k + l + 2 ≤ 2 * M) {x y : J}
    (hx : o.Free k l x) (hy : o.Free k l y) (hxy : x ≠ y) :
    (𝔼 σ : Equiv.Perm J, A.pairInc E.spin (p.iid J) m
      (o.weight A E σ k l) (σ x) (σ y)) =
      o.path A E p m (k + 1) l - o.path A E p m k l := by
  have ha : o.Free k l (o.atPos (2 * k)) := ⟨_, le_rfl, by omega, rfl⟩
  have hb : o.Free k l (o.atPos (2 * k + 1)) := ⟨_, by omega, by omega, rfl⟩
  have hne : o.atPos (2 * k) ≠ o.atPos (2 * k + 1) := fun he =>
    Nat.ne_of_lt (by omega : 2 * k < 2 * k + 1) (o.inj (by omega) (by omega) he)
  obtain ⟨τ, h1, h2, ht⟩ := move_two ha hb hx hy hne hxy
  unfold path
  rw [← expect_sub_distrib]
  refine Fintype.expect_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  change _ = logMoment _ _ (o.weight A E (σ * τ) (k + 1) l) -
    logMoment _ _ (o.weight A E (σ * τ) k l)
  rw [o.weight_pair, o.weight_perm _ _ _ _ (by omega) ht,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2]
  rfl

private lemma site_next (σ : Equiv.Perm J) {k l : ℕ} (hm : 2 * k + l + 1 ≤ 2 * M) :
    A.siteInc E.spin (p.iid J) p m (o.weight A E σ k l)
        (σ (o.atPos (2 * M - (l + 1)))) =
      logMoment (p.iid J) m (o.weight A E σ k (l + 1)) -
        logMoment (p.iid J) m (o.weight A E σ k l) := by
  let x := o.atPos (2 * M - (l + 1))
  have hx : o.Free k l x := ⟨2 * M - (l + 1), by omega, by omega, rfl⟩
  let f := fun (t : J → Θ) (a : Θ) =>
    (∑ u, A.addBond E.spin (o.weight A E σ k l) (.inl (σ x)) (.inr a) t u) ^ m
  have hf (t : J → Θ) (a : Θ) : f (update t (σ x) a) a = f t a := by
    simp only [f, Model.addBond, o.weight_update A E σ (by omega) hx]
  unfold Model.siteInc logMoment
  simp only [o.weight_site]
  exact congrArg (fun v => Real.log v - _) (p.resample (σ x) f hf).symm

lemma path_site {k l : ℕ} (hm : 2 * k + l + 1 ≤ 2 * M) {x : J} (hx : o.Free k l x) :
    (𝔼 σ : Equiv.Perm J, A.siteInc E.spin (p.iid J) p m (o.weight A E σ k l) (σ x)) =
      o.path A E p m k (l + 1) - o.path A E p m k l := by
  let y := o.atPos (2 * M - (l + 1))
  let τ := Equiv.swap y x
  have hy : o.Free k l y := ⟨2 * M - (l + 1), by omega, by omega, rfl⟩
  have ht (z) (hz : ¬o.Free k l z) : τ z = z :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hz (h.symm ▸ hy)) (fun h => hz (h.symm ▸ hx))
  unfold path
  rw [← expect_sub_distrib]
  refine Fintype.expect_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  change _ = logMoment _ _ (o.weight A E (σ * τ) k (l + 1)) -
    logMoment _ _ (o.weight A E (σ * τ) k l)
  rw [← o.site_next A E p m _ hm, o.weight_perm _ _ _ _ (by omega) ht,
    Equiv.Perm.mul_apply, show τ (o.atPos (2 * M - (l + 1))) = x from Equiv.swap_apply_left _ _]

variable [Nonempty U]

lemma path_site_bounds {m : ℝ} (hm : 0 < m) (k l : ℕ) (hl : 2 * k + l + 1 ≤ 2 * M) :
    -A.cost m ≤ o.path A E p m k (l + 1) - o.path A E p m k l ∧
      o.path A E p m k (l + 1) - o.path A E p m k l ≤ 0 := by
  have hx : o.Free k l (o.atPos (2 * k)) := ⟨_, le_rfl, by omega, rfl⟩
  rw [← o.path_site A E p m hl hx]
  exact ⟨le_expect univ_nonempty fun σ _ =>
    (A.siteInc_bounds _ _ _ hm (o.weight_pos A E σ k l) _).1,
    expect_le univ_nonempty fun σ _ =>
      (A.siteInc_bounds _ _ _ hm (o.weight_pos A E σ k l) _).2⟩

lemma path_pair_nonpos {m : ℝ} (hm : 0 < m) (k l : ℕ) (hl : 2 * k + l + 2 ≤ 2 * M) :
    o.path A E p m (k + 1) l - o.path A E p m k l ≤ 0 := by
  have hx : o.Free k l (o.atPos (2 * k)) := ⟨_, le_rfl, by omega, rfl⟩
  have hy : o.Free k l (o.atPos (2 * k + 1)) := ⟨_, by omega, by omega, rfl⟩
  have hn : o.atPos (2 * k) ≠ o.atPos (2 * k + 1) := fun he =>
    Nat.ne_of_lt (by omega : 2 * k < 2 * k + 1) (o.inj (by omega) (by omega) he)
  rw [← o.path_pair A E p m hl hx hy hn]
  exact expect_le univ_nonempty fun σ _ =>
    (A.pairInc_bounds _ _ hm (o.weight_pos A E σ k l) _ _).2

lemma path_step {m : ℝ} (hm : 0 < m) (hm1 : m < 1) (k l : ℕ) (hl : 2 * k + l + 2 ≤ 2 * M) :
    o.path A E p m (k + 1) l - o.path A E p m k l + A.correction p m ≤
      2 * (o.path A E p m k (l + 1) - o.path A E p m k l) +
        A.cost m / ((2 * M - (2 * k + l) : ℕ) : ℝ) := by
  let N := 2 * M - (2 * k + l)
  have hN : 0 < N := by dsimp [N]; omega
  have hNR : 0 < (N : ℝ) := by positivity
  let x := fun i : Fin N => o.atPos (2 * k + i.val)
  have hx (i : Fin N) : o.Free k l (x i) := by
    have := i.isLt
    unfold N at this
    exact ⟨2 * k + i.val, by omega, by omega, rfl⟩
  have hinj : Injective x := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    unfold N at hi hj
    have he' := o.inj (by omega : 2 * k + i.val < 2 * M)
      (by omega : 2 * k + j.val < 2 * M) he
    exact Fin.ext (by omega)
  let X := fun (σ : Equiv.Perm J) (i j : Fin N) =>
    A.pairInc E.spin (p.iid J) m (o.weight A E σ k l) (σ (x i)) (σ (x j))
  let Y := fun (σ : Equiv.Perm J) (i : Fin N) =>
    A.siteInc E.spin (p.iid J) p m (o.weight A E σ k l) (σ (x i))
  let D := o.path A E p m (k + 1) l - o.path A E p m k l
  let L := o.path A E p m k (l + 1) - o.path A E p m k l
  have hs (σ : Equiv.Perm J) :
      ∑ i, ∑ j, X σ i j + (N : ℝ) ^ 2 * A.correction p m ≤ 2 * N * ∑ i, Y σ i := by
    have hv := A.compare_increments (fun u i => E.spin u (σ (x i))) (p.iid J) p hm hm1
      (o.weight_pos A E σ k l)
    rw [Fintype.card_fin] at hv
    exact hv
  have hX (i j : Fin N) : D - (if j = i then A.cost m else 0) ≤ 𝔼 σ, X σ i j := by
    by_cases hij : j = i
    · rw [ite_eq_left hij]
      have hd : D ≤ 0 := o.path_pair_nonpos A E p hm k l hl
      exact le_expect univ_nonempty fun σ _ =>
        (show D - A.cost m ≤ -A.cost m by linarith).trans
          (A.pairInc_bounds _ _ hm (o.weight_pos A E σ k l) _ _).1
    · rw [ite_eq_right hij, sub_zero]
      exact (o.path_pair A E p m hl (hx i) (hx j) (hinj.ne (Ne.symm hij))).ge
  have hY (i : Fin N) : (𝔼 σ, Y σ i) = L :=
    o.path_site A E p m (by omega) (hx i)
  have htot := expect_le_expect (s := univ) (fun σ _ => hs σ)
  simp only [expect_add_distrib, expect_sum_comm, ← mul_expect, expect_const univ_nonempty,
    hY, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hX i j
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true] at ht
  change D + A.correction p m ≤ 2 * L + A.cost m / (N : ℝ)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hNR)
  rw [mul_add ((N : ℝ) ^ 2) (2 * L), sq, mul_assoc _ _ (A.cost m / _),
    mul_div_cancel₀ _ hNR.ne']
  linarith

/-- All increment bounds on the interpolation triangle. -/
theorem path_bounds {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    PathBounds M (o.path A E p m) (A.cost m) (A.correction p m) where
  cost := A.cost_nonneg hm
  edge := A.correction_nonpos p hm
  field := o.path_site_bounds A E p hm
  pair k hk := sub_nonpos.mp (o.path_pair_nonpos A E p hm k 0 (by omega))
  step := o.path_step A E p hm hm1

end Order
end Papers.arxiv_2610_40510.Interpolation
