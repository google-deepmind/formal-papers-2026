module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.StabilizerAverage
public import Papers.arxiv_2610_40510.HardColoringLift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Relative entropy and transpositions

An elementary modified logarithmic Sobolev inequality for positive densities on products
of symmetric groups. Split off one image in a permutation. The log-sum inequality
controls the entropy drop by the transpositions involving that image. Choosing the
largest row of the Dirichlet form gives the factor `1 / N`.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Equiv
open scoped Finset

private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have ht := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at ht
  linarith

private lemma log_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) :
    (∑ i ∈ s, f i) * (Real.log (∑ i ∈ s, f i) - Real.log (∑ i ∈ s, g i)) ≤
      ∑ i ∈ s, f i * (Real.log (f i) - Real.log (g i)) := by
  let x := ∑ i ∈ s, f i
  let y := ∑ i ∈ s, g i
  have hx : 0 < x := sum_pos hf hs
  have hy : 0 < y := sum_pos hg hs
  have h := sum_le_sum (s := s) (f := fun i => f i - x / y * g i)
    (g := fun i => f i * (Real.log (f i) - Real.log (g i)) -
      f i * (Real.log x - Real.log y)) fun i hi => by
        have t := tangent (hf i hi) (mul_pos (div_pos hx hy) (hg i hi))
        rw [Real.log_mul (div_pos hx hy).ne' (hg i hi).ne', Real.log_div hx.ne' hy.ne'] at t
        linarith
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at h
  change x - x / y * y ≤ _ - x * _ at h
  rw [div_mul_cancel₀ _ hy.ne', sub_self, sub_nonneg] at h
  exact h

private lemma avg_log_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) :
    ((#s : ℝ)⁻¹ * ∑ i ∈ s, f i) * (Real.log ((#s : ℝ)⁻¹ * ∑ i ∈ s, f i) -
      Real.log ((#s : ℝ)⁻¹ * ∑ i ∈ s, g i)) ≤
      (#s : ℝ)⁻¹ * ∑ i ∈ s, f i * (Real.log (f i) - Real.log (g i)) := by
  have hc : 0 < (#s : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hs))
  rw [Real.log_mul hc.ne' (sum_pos hf hs).ne', Real.log_mul hc.ne' (sum_pos hg hs).ne',
    add_sub_add_left_eq_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_sum hs hf hg) hc.le

variable {G J : Type*} [Group G] [Fintype G] [Fintype J] [DecidableEq J]

private noncomputable def ent (f : G → ℝ) : ℝ := ∑ x, f x * Real.log (f x)

private noncomputable def divg (f : G → ℝ) (g : G) : ℝ :=
  ∑ x, f x * (Real.log (f x) - Real.log (f (x * g)))

private lemma divg_nonneg {f : G → ℝ} (hf : ∀ x, 0 < f x) (g : G) : 0 ≤ divg f g := by
  have h := sum_le_sum (s := univ) (fun x _ => tangent (hf x) (hf (x * g)))
  rw [sum_sub_distrib, show ∑ x, f (x * g) = ∑ x, f x from
    Equiv.sum_comp (Equiv.mulRight g) f, sub_self] at h
  exact h

omit [Group G] in
private lemma ent_drop {f g : G → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (h : ∑ x, f x = ∑ x, g x) :
    ent f - ent g ≤ ∑ x, (f x - g x) * Real.log (f x) := by
  have t := sum_le_sum (s := univ) (fun x _ => tangent (hg x) (hf x))
  simp only [sum_sub_distrib, mul_sub, h, sub_self] at t
  simp only [ent, sub_mul, sum_sub_distrib]
  linarith

variable (R : Perm J →* G)

private noncomputable def symmAvg (B : Finset J) (f : G → ℝ) (x : G) : ℝ :=
  (#(permsOn B) : ℝ)⁻¹ * ∑ σ ∈ permsOn B, f (x * R σ)

omit [Fintype G] in
private lemma symm_pos {f : G → ℝ} (hf : ∀ x, 0 < f x) (B : Finset J) (x) :
    0 < symmAvg R B f x :=
  mul_pos (inv_pos.mpr (card_permsOn_pos B))
    (sum_pos (fun _ _ => hf _) ⟨_, one_mem_permsOn _⟩)

private lemma sum_symm (B : Finset J) (f : G → ℝ) :
    ∑ x, symmAvg R B f x = ∑ x, f x := by
  simp only [symmAvg, ← mul_sum]
  rw [sum_comm, sum_congr rfl (fun σ _ => show ∑ x, f (x * R σ) = ∑ x, f x from
    Equiv.sum_comp (Equiv.mulRight (R σ)) f),
    sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (card_permsOn_pos B).ne']

omit [Fintype G] in
private lemma symm_insert {C : Finset J} {i : J} (hi : i ∉ C) (f : G → ℝ) (x) :
    symmAvg R (insert i C) f x =
      (#(insert i C) : ℝ)⁻¹ * ∑ j ∈ insert i C, symmAvg R C f (x * R (swap i j)) := by
  simp only [symmAvg, sum_permsOn_insert hi, card_permsOn_insert hi, card_insert_of_notMem hi,
    Nat.cast_add, Nat.cast_one, map_mul, mul_assoc, ← mul_sum, mul_inv]

private lemma drop_step {C : Finset J} {i : J} (hi : i ∉ C)
    {f : G → ℝ} (hf : ∀ x, 0 < f x) :
    ent (symmAvg R C f) - ent (symmAvg R (insert i C) f) ≤
      (#(insert i C) : ℝ)⁻¹ * ∑ j ∈ insert i C, divg (symmAvg R C f) (R (swap i j)) := by
  refine (ent_drop (symm_pos R hf C) (symm_pos R hf _) (by rw [sum_symm, sum_symm])).trans_eq ?_
  let g := symmAvg R C f
  have hd (j) : divg g (R (swap i j)) =
      ∑ x, (g x - g (x * R (swap i j))) * Real.log (g x) := by
    simp only [divg, mul_sub, sub_mul, sum_sub_distrib]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (R (swap i j))) _ _ fun x => ?_
    simp [mul_assoc, ← map_mul]
  change _ = _ * ∑ j ∈ insert i C, divg g (R (swap i j))
  simp_rw [hd, symm_insert R hi]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_assoc, mul_sub,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (card_pos.mpr (insert_nonempty i C)).ne')]

private lemma divg_mean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {F : ι → G → ℝ}
    (hF : ∀ i ∈ s, ∀ x, 0 < F i x) (g : G) :
    divg (fun x => (#s : ℝ)⁻¹ * ∑ i ∈ s, F i x) g ≤
      (#s : ℝ)⁻¹ * ∑ i ∈ s, divg (F i) g := by
  unfold divg
  rw [sum_comm (s := s), mul_sum]
  exact sum_le_sum fun x _ => avg_log_sum hs (fun i hi => hF i hi x)
    (fun i hi => hF i hi (x * g))

private lemma divg_relabel (f : G → ℝ) {u s t : G} (hs : t * s = s * u) :
    divg (fun x => f (x * s)) t = divg f u := by
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun x => ?_
  simp [mul_assoc, hs]

omit [Fintype G] [Group G] in
private lemma permutes {C : Finset J} {σ : Perm J} (hσ : σ ∈ permsOn C)
    {x : J} (hx : x ∈ C) : σ x ∈ C := by
  by_contra h
  exact h ((σ.injective (mem_permsOn.mp hσ (σ x) h)).symm ▸ hx)

private lemma swap_drop {C : Finset J} {i : J} (hi : i ∉ C)
    {f : G → ℝ} (hf : ∀ x, 0 < f x) :
    ∑ j ∈ insert i C, divg (symmAvg R C f) (R (swap i j)) ≤
      ∑ j ∈ insert i C, divg f (R (swap i j)) := by
  let P := permsOn C
  have he (σ : Perm J) (hσ : σ ∈ P) :
      ∑ j ∈ insert i C, divg (fun x => f (x * R σ)) (R (swap i j)) =
      ∑ j ∈ insert i C, divg f (R (swap i j)) := by
    have hσ' : σ ∈ permsOn (insert i C) := permsOn_mono (subset_insert _ _) hσ
    refine sum_bij' (fun j _ => σ⁻¹ j) (fun j _ => σ j)
      (fun _ hj => permutes (permsOn_inv hσ') hj) (fun _ hj => permutes hσ' hj)
      (fun _ _ => by simp) (fun _ _ => by simp) fun j _ => divg_relabel f ?_
    rw [← map_mul, Equiv.swap_mul_eq_mul_swap, mem_permsOn.mp (permsOn_inv hσ) i hi, map_mul]
  have h := sum_le_sum (s := insert i C) fun j _ =>
    divg_mean (s := P) ⟨_, one_mem_permsOn _⟩
      (F := fun σ x => f (x * R σ)) (fun _ _ _ => hf _) (R (swap i j))
  refine h.trans_eq ?_
  rw [← mul_sum, sum_comm, sum_congr rfl he, sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ (card_permsOn_pos C).ne']

private lemma step_arith {a b c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (ha0 : 0 ≤ a) (ha : a ≤ c * b) :
    c⁻¹ * a + (c + 1)⁻¹ * b ≤ (c + 1)⁻¹ * (a + 2 * b) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [show a = 0 from le_antisymm (by simpa using ha) ha0]
    linarith
  field_simp
  linarith

private lemma symm_ent (B : Finset J) {f : G → ℝ} (hf : ∀ x, 0 < f x) :
    ent f - ent (symmAvg R B f) ≤
      (#B : ℝ)⁻¹ * ∑ i ∈ B, ∑ j ∈ B, divg f (R (swap i j)) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hB : B = ∅
    · subst B
      simp [ent, symmAvg, permsOn_empty]
    let D (i j) := divg f (R (swap i j))
    have hn (i j) : 0 ≤ D i j := divg_nonneg hf _
    obtain ⟨i, hi, hi'⟩ := exists_max_image B (fun i => ∑ j ∈ B, D i j)
      (nonempty_iff_ne_empty.mpr hB)
    let C := B.erase i
    have hC : C ⊂ B := erase_ssubset hi
    have hci : i ∉ C := notMem_erase _ _
    have he : insert i C = B := insert_erase hi
    have hrow : ∑ j ∈ B, D i j = ∑ j ∈ C, D i j := by
      rw [← he, sum_insert hci]
      simp [D, divg, show Equiv.refl J = (1 : Perm J) from rfl]
    have hsum : ∑ x ∈ B, ∑ y ∈ B, D x y =
        (∑ x ∈ C, ∑ y ∈ C, D x y) + 2 * ∑ j ∈ B, D i j := by
      rw [hrow, ← he, sum_insert hci, sum_insert hci]
      simp_rw [sum_insert hci]
      have h0 : D i i = 0 := by simp [D, divg, show Equiv.refl J = (1 : Perm J) from rfl]
      have ht (x) : D x i = D i x := by simp only [D, swap_comm x i]
      simp only [ht, sum_add_distrib, h0]
      ring
    have hm : ∑ x ∈ C, ∑ y ∈ C, D x y ≤ (#C : ℝ) * ∑ j ∈ B, D i j := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (sum_le_sum_of_subset_of_nonneg hC.1 (fun _ _ _ => hn _ _)).trans
        (hi' x (hC.1 hx))
    have hstep := (drop_step R hci hf).trans
      (mul_le_mul_of_nonneg_left (swap_drop R hci hf) (by positivity))
    rw [he] at hstep
    have hu := add_le_add (ih C hC) hstep
    rw [sub_add_sub_cancel] at hu
    refine hu.trans ?_
    change (#C : ℝ)⁻¹ * (∑ x ∈ C, ∑ y ∈ C, D x y) + (#B : ℝ)⁻¹ * (∑ j ∈ B, D i j) ≤
      (#B : ℝ)⁻¹ * ∑ x ∈ B, ∑ y ∈ B, D x y
    have hcard : (#B : ℝ) = #C + (1 : ℝ) := by
      rw [← he, card_insert_of_notMem hci]; push_cast; rfl
    rw [hsum, hcard]
    exact step_arith (Nat.cast_nonneg _) (sum_nonneg fun _ _ => hn _ _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _) hm

private lemma symm_divg {f : G → ℝ} (hf : ∀ x, 0 < f x)
    {t : G} (hc : ∀ σ, t * R σ = R σ * t) :
    divg (symmAvg R univ f) t ≤ divg f t := by
  have h := divg_mean (s := permsOn (univ : Finset J)) ⟨_, one_mem_permsOn _⟩
    (F := fun σ x => f (x * R σ)) (fun _ _ _ => hf _) t
  refine h.trans_eq ?_
  rw [sum_congr rfl (fun σ _ => divg_relabel f (hc σ)),
    sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (card_permsOn_pos _).ne']

omit [Fintype G] in
private lemma symm_fixed (f : G → ℝ) (x : G) (σ : Perm J) :
    symmAvg R univ f (x * R σ) = symmAvg R univ f x := by
  have hp : permsOn (univ : Finset J) = univ := by ext; simp [mem_permsOn]
  simp only [symmAvg, hp, mul_assoc, ← map_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

section Product

variable {b : ℕ} (N : Fin b → ℕ)

private noncomputable def row (a : Fin b) : Perm (Fin (N a)) →* ProdPerm N :=
  MonoidHom.mulSingle (fun c => Perm (Fin (N c))) a

private lemma row_comm {a c : Fin b} (hac : a ≠ c) (σ : Perm (Fin (N a)))
    (τ : Perm (Fin (N c))) : row N a σ * row N c τ = row N c τ * row N a σ := by
  change (Pi.mulSingle a σ : ProdPerm N) * Pi.mulSingle c τ =
    (Pi.mulSingle c τ : ProdPerm N) * Pi.mulSingle a σ
  funext i
  by_cases hi : i = a
  · subst i; simp [hac]
  · simp [hi]

private noncomputable def blockCost (f : ProdPerm N → ℝ) (a : Fin b) : ℝ :=
  (N a : ℝ)⁻¹ * ∑ i : Fin (N a), ∑ j, divg f (row N a (swap i j))

private lemma symmetrize {f : ProdPerm N → ℝ} (hf : ∀ x, 0 < f x) (S : Finset (Fin b)) :
    ∃ g : ProdPerm N → ℝ, (∀ x, 0 < g x) ∧ (∑ x, g x = ∑ x, f x) ∧
      (ent f - ent g ≤ ∑ a ∈ S, blockCost N f a) ∧
      (∀ a ∈ S, ∀ x σ, g (x * row N a σ) = g x) ∧
      ∀ a ∉ S, ∀ σ, divg g (row N a σ) ≤ divg f (row N a σ) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨f, hf, rfl, by simp, by simp, fun _ _ _ => le_rfl⟩
  | @insert a S ha ih =>
    obtain ⟨g, hg, hsum, hcost, hfixed, hrem⟩ := ih
    refine ⟨symmAvg (row N a) univ g, symm_pos _ hg _, (sum_symm _ _ _).trans hsum, ?_, ?_, ?_⟩
    · rw [sum_insert ha, add_comm]
      have h := symm_ent (row N a) univ hg
      rw [card_univ, Fintype.card_fin] at h
      have hc : ent g - ent (symmAvg (row N a) univ g) ≤ blockCost N f a :=
        h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
          hrem a ha _) (by positivity))
      linarith
    · intro c hc x σ
      rcases mem_insert.mp hc with rfl | hc'
      · exact symm_fixed _ _ _ _
      have hca : c ≠ a := by rintro rfl; exact ha hc'
      simp only [symmAvg]
      congr 1
      refine sum_congr rfl fun τ _ => ?_
      rw [mul_assoc, row_comm N hca, ← mul_assoc, hfixed c hc']
    · intro c hc σ
      rw [mem_insert, not_or] at hc
      exact (symm_divg _ hg (fun τ => row_comm N hc.1 σ τ)).trans (hrem c hc.2 σ)

private lemma row_update (x : ProdPerm N) (a : Fin b) (σ : Perm (Fin (N a))) :
    x * row N a σ = Function.update x a (x a * σ) := by
  change x * Pi.mulSingle a σ = _
  funext i
  by_cases hi : i = a
  · subst i; simp
  · simp [hi]

private lemma fixed_all {g : ProdPerm N → ℝ}
    (hfixed : ∀ a ∈ univ, ∀ x σ, g (x * row N a σ) = g x)
    (x : ProdPerm N) : g x = g 1 := by
  let v (S : Finset (Fin b)) : ProdPerm N := fun a => if a ∈ S then x a else 1
  have h (S : Finset (Fin b)) : g (v S) = g 1 := by
    induction S using Finset.induction_on with
    | empty => rw [show v ∅ = 1 by ext; simp [v]]
    | @insert a S ha ih =>
      have he : v (insert a S) = v S * row N a (x a) := by
        rw [row_update]
        funext i
        by_cases hi : i = a
        · subst i; simp [v, ha]
        · simp [v, hi]
      rw [he, hfixed _ (mem_univ _), ih]
  simpa [v] using h univ

/-- Entropy of positive weights, relative to their mean, is bounded by a sum of
one-coordinate transposition divergences. No normalization of the weights is required. -/
theorem prod_perm_entropy_bound {f : ProdPerm N → ℝ} (hf : ∀ x, 0 < f x) :
    (∑ x, f x * (Real.log (f x) - Real.log (prodPermExpect N f))) ≤
      ∑ x, ∑ a, (N a : ℝ)⁻¹ * ∑ i : Fin (N a), ∑ j : Fin (N a),
        f x * (Real.log (f x) -
          Real.log (f (Function.update x a (x a * swap i j)))) := by
  obtain ⟨g, _, hsum, hcost, hfixed, _⟩ := symmetrize N hf univ
  have he : prodPermExpect N f = g 1 := by
    rw [prodPermExpect, ← hsum, sum_congr rfl (fun x _ => fixed_all N hfixed x),
      sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  have hl : ∑ x, f x * (Real.log (f x) - Real.log (prodPermExpect N f)) =
      ent f - ent g := by
    rw [he, ent, ent]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← hsum, fixed_all N hfixed]
  rw [hl]
  refine hcost.trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [blockCost, ← mul_sum]
  congr 1
  simp only [divg, row_update]
  rw [sum_comm (s := univ) (t := univ) (f := fun x i => ∑ j : Fin (N a), f x *
    (Real.log (f x) - Real.log (f (Function.update x a (x a * swap i j)))))]
  exact sum_congr rfl fun _ _ => sum_comm

end Product
end Papers.arxiv_2610_40510.PottsEntropy
