/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralMinimal
public import Papers.pisot.Pisot.SpectralDiscrepancy

public section

/-! # Uniform control of native finite-pattern averages

For a fixed level, the contribution of each full superword depends on its
parent letter up to one pattern length of error. The centered parent weights
have bounded discrepancy on every legal parent interval.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open scoped Matrix BigOperators

private theorem lenBlock (x : ℤ → Letter) (k : ℤ) (n : ℕ) :
    (block x k n).length = n := by simp [block]

private theorem atBlock (x : ℤ → Letter) (k : ℤ) (n j : ℕ) (hj : j < (block x k n).length) :
    (block x k n)[j] = x (k + (j : ℤ)) := by simp [block, ← List.map_eq_flatMap]

private theorem splitBlock (x : ℤ → Letter) (k : ℤ) (a b : ℕ) :
    block x k (a+b) = block x k a ++ block x (k+a) b := by
  apply List.ext_getElem
  · simp [lenBlock]
  · intro i hi hj
    by_cases h : i < a
    · rw [List.getElem_append_left (by simpa [lenBlock] using h), atBlock, atBlock]
    · rw [List.getElem_append_right (by simp [lenBlock]; omega), atBlock, atBlock, lenBlock]
      congr 1
      omega

private theorem legal_realized
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (hσ : IsPrimitive σ)
    {w : Word} (hw : LegalWord σ w) : ∃ (x : Subshift σ) (k : ℤ), block x.val k w.length = w := by
  obtain ⟨x⟩ := subshift_nonempty_of_primitive σ hσ
  obtain ⟨R, hR⟩ := primitive_uniform_recurrence σ hσ hw
  have hin := hR (block x.val 0 R) (x.property 0 R) (by rw [lenBlock])
  obtain ⟨s, hs, he⟩ := List.infix_iff_getElem?.mp hin
  rw [lenBlock] at hs
  refine ⟨x, s, List.ext_getElem (lenBlock ..) ?_⟩
  intro j hj hj'
  have hh := he j hj'
  rw [List.getElem?_eq_getElem (by rw [lenBlock]; omega), atBlock] at hh
  rw [atBlock]
  simpa [Nat.cast_add, add_comm] using Option.some.inj hh

private theorem prefix_pieces (S : Letter → Word) (B : ℕ) (hB : ∀ a, (S a).length ≤ B)
    (t z : Word) (h : z <+: t.flatMap S) :
    ∃ p r : Word, p <+: t ∧ z = p.flatMap S ++ r ∧ r.length ≤ B := by
  induction t generalizing z with
  | nil =>
    have hz := List.eq_nil_of_prefix_nil h
    exact ⟨[], [], List.prefix_rfl, by simpa using hz, Nat.zero_le _⟩
  | cons a t ih =>
    rw [List.flatMap_cons] at h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (S a) (t.flatMap S)) with ha | ha
    · exact ⟨[], z, List.nil_prefix, rfl, ha.length_le.trans (hB a)⟩
    · obtain ⟨u, rfl⟩ := ha
      obtain ⟨p, r, hp, hu, hr⟩ := ih u ((List.prefix_append_right_inj _).mp h)
      exact ⟨a :: p, r, List.cons_prefix_cons.mpr ⟨rfl,hp⟩, by simp [hu], hr⟩

private theorem factor_pieces (S : Letter → Word) (B : ℕ) (hB : ∀ a, (S a).length ≤ B)
    (t v : Word) (hv : v <:+: t.flatMap S) :
    ∃ l p r : Word, p <:+: t ∧ v = l ++ p.flatMap S ++ r ∧ l.length ≤ B ∧ r.length ≤ B := by
  induction t with
  | nil =>
    have h : v.length ≤ 0 := hv.length_le
    exact ⟨v, [], [], List.nil_infix, by simp, h.trans (Nat.zero_le _), Nat.zero_le _⟩
  | cons a t ih =>
    rw [List.flatMap_cons, List.infix_append_iff] at hv
    rcases hv with h | h | ⟨l,z,rfl,hl,hz⟩
    · exact ⟨v, [], [], List.nil_infix, by simp, h.length_le.trans (hB _), Nat.zero_le _⟩
    · obtain ⟨l,p,r,hp,he,hl,hr⟩ := ih h
      exact ⟨l,p,r,hp.trans (List.suffix_cons a t).isInfix,he,hl,hr⟩
    · obtain ⟨p,r,hp,he,hr⟩ := prefix_pieces S B hB _ _ hz
      exact ⟨l,p,r,hp.isInfix.trans (List.suffix_cons a t).isInfix, by simp [he],
        hl.length_le.trans (hB _),hr⟩

private def hits (w : Word) (x : ℤ → Letter) (k : ℤ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if block x (k+(j : ℤ)) w.length = w then 1 else 0

private theorem hits_bounds (w : Word) (x : ℤ → Letter) (k : ℤ) (n : ℕ) :
    0 ≤ hits w x k n ∧ hits w x k n ≤ n := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split <;> norm_num
  · calc
      _ ≤ ∑ _j ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        split <;> norm_num
      _ = _ := by simp

private theorem hits_add (w : Word) (x : ℤ → Letter) (k : ℤ) (a b : ℕ) :
    hits w x k (a+b) = hits w x k a + hits w x (k+a) b := by
  simp only [hits, Finset.sum_range_add, Nat.cast_add, add_assoc]

private def padded (v : Word) (k : ℤ) : Letter := (v[k.toNat]?).getD 0

private theorem padded_block (v : Word) : block (padded v) 0 v.length = v := by
  apply List.ext_getElem (lenBlock ..)
  intro j _ hj
  simp [atBlock, padded, List.getElem?_eq_getElem hj]

private theorem hits_change_tail (w : Word) (x y : ℤ → Letter) (k s : ℤ) (n : ℕ)
    (he : block x k n = block y s n) : |hits w x k n - hits w y s n| ≤ w.length := by
  let a := n - w.length
  let b := n - a
  have hn : a + b = n := by dsimp [a,b]; omega
  have front : hits w x k a = hits w y s a := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hwin : block x (k+j) w.length = block y (s+j) w.length := by
      apply List.ext_getElem (by simp [lenBlock])
      intro i hi _
      rw [atBlock, atBlock]
      rw [lenBlock] at hi
      have hi : j + i < n := by dsimp [a] at hj'; omega
      have hc := congrArg (fun u : Word => u[j + i]?) he
      rw [List.getElem?_eq_getElem (by rw [lenBlock]; exact hi),
        List.getElem?_eq_getElem (by rw [lenBlock]; exact hi), atBlock, atBlock] at hc
      simpa [Nat.cast_add, add_assoc] using Option.some.inj hc
    simp [hwin]
  rw [← hn, hits_add, hits_add, front, add_sub_add_left_eq_sub]
  obtain ⟨hx0,hx⟩ := hits_bounds w x (k+a) b
  obtain ⟨hy0,hy⟩ := hits_bounds w y (s+a) b
  have hbc : (b : ℝ) ≤ w.length := by exact_mod_cast (show b ≤ w.length by dsimp [a,b]; omega)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem split_match (x : ℤ → Letter) (k : ℤ) (u v : Word)
    (he : block x k (u ++ v).length = u ++ v) :
    block x k u.length = u ∧ block x (k+u.length) v.length = v := by
  rw [List.length_append, splitBlock] at he
  exact ⟨List.append_inj_left he (lenBlock ..), List.append_inj_right he (lenBlock ..)⟩

private def tileCount (w : Word) (S : Letter → Word) (a : Letter) : ℝ :=
  hits w (padded (S a)) 0 (S a).length

private theorem complete_piece_estimate (w : Word) (S : Letter → Word) (c δ : ℝ)
    (hδ : ∀ a, (w.length : ℝ) ≤ δ * (S a).length) (x : ℤ → Letter)
    (p : Word) (k : ℤ) (he : block x k (p.flatMap S).length = p.flatMap S) :
    |hits w x k (p.flatMap S).length -
      (c * (p.flatMap S).length + physicalHeight
        (fun a => tileCount w S a - c*(S a).length) (population p))|
          ≤ δ * (p.flatMap S).length := by
  induction p generalizing k with
  | nil => simp [hits, population]
  | cons a p ih =>
    rw [List.flatMap_cons] at he ⊢
    obtain ⟨ha,hp⟩ := split_match x k (S a) (p.flatMap S) he
    have one := (hits_change_tail w x (padded (S a)) k 0 _
      (ha.trans (padded_block _).symm)).trans (hδ a)
    change |hits w x k (S a).length - tileCount w S a| ≤ _ at one
    have tail := ih _ hp
    rw [List.length_append, Nat.cast_add, hits_add, population, map_add, physicalHeight_step]
    calc
      _ = |(hits w x k (S a).length - tileCount w S a) +
          (hits w x (k+(S a).length) (p.flatMap S).length -
            (c*(p.flatMap S).length + physicalHeight
              (fun b => tileCount w S b - c*(S b).length) (population p)))| := by
              congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (by linarith [one,tail])

private theorem big_common_level
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (hσ : IsPrimitive σ) (L : ℕ) :
    ∃ m, ∀ a : Letter, L ≤ (iterWord σ m [a]).length := by
  obtain ⟨t,ht⟩ := primitive_long_superwords σ hσ 0 L
  let v := iterWord σ t [0]
  have hv : LegalWord σ v := (legalWord_iff_infix ..).mpr ⟨t,0,List.infix_refl v⟩
  obtain ⟨m,hm⟩ := legalWord_in_every_superword σ hσ hv
  exact ⟨m, fun a => ht.trans (hm a).length_le⟩

private theorem bounded_parent_row
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (w : Word) (S : Letter → Word) (hS : ∀ a, 0 < (S a).length) :
    ∃ c K : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ K ∧ ∀ p : Word, LegalWord σ p →
      |physicalHeight (fun a => tileCount w S a - c*(S a).length) (population p)| ≤ K := by
  obtain ⟨f,hf,_,_,hD⟩ := native_pisot_legal_block_discrepancy σ β hprim hP
  let A := tileCount w S
  let G (a : Letter) : ℝ := (S a).length
  have hG (a : Letter) : 0 < G a := Nat.cast_pos.mpr (hS a)
  have hg : 0 < G ⬝ᵥ f := Finset.sum_pos (fun i _ => mul_pos (hG i) (hf i)) Finset.univ_nonempty
  have ha (a : Letter) : 0 ≤ A a ∧ A a ≤ G a := hits_bounds ..
  have ha0 : 0 ≤ A ⬝ᵥ f := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i).1 (hf i).le)
  have ha1 : A ⬝ᵥ f ≤ G ⬝ᵥ f := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (ha i).2 (hf i).le)
  let c := (A ⬝ᵥ f) / (G ⬝ᵥ f)
  let q (a : Letter) := A a - c * G a
  have hq : q ⬝ᵥ f = 0 := by
    simp only [q, dotProduct, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (A ⬝ᵥ f) hg.ne').symm
  obtain ⟨K,hK,h⟩ := (hD q).2
  refine ⟨c,K,div_nonneg ha0 hg.le,(div_le_one hg).mpr ha1,hK,?_⟩
  intro p hp
  obtain ⟨x,k,he⟩ := legal_realized σ hprim hp
  have hh := h x k p.length
  rw [he, show centeredLetterRow q f = q by funext i; simp [centeredLetterRow,hq]] at hh
  exact hh

private theorem legal_factorization (σ : Substitution) (m : ℕ) :
    ∃ B small : ℕ, ∀ v : Word, LegalWord σ v → small < v.length →
      ∃ l p r : Word, LegalWord σ p ∧
        v = l ++ p.flatMap (fun a => iterWord σ m [a]) ++ r ∧ l.length ≤ B ∧ r.length ≤ B := by
  let bound (n : ℕ) := ∑ a : Letter, (iterWord σ n [a]).length
  have hb (n : ℕ) (a : Letter) : (iterWord σ n [a]).length ≤ bound n :=
    Finset.single_le_sum (f := fun b : Letter => (iterWord σ n [b]).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  let small := ∑ k ∈ Finset.range m, bound k
  refine ⟨bound m, small, fun v hv hvlen => ?_⟩
  obtain ⟨k,a,hv⟩ := (legalWord_iff_infix ..).mp hv
  have hkm : m ≤ k := by
    by_contra! h
    have hs : bound k ≤ small := Finset.single_le_sum (f := bound)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    have := (hv.length_le.trans (hb k a)).trans hs
    omega
  have he : k = (k-m)+m := by omega
  rw [he, iterWord_add, iterWord_eq_flatMap σ m] at hv
  obtain ⟨l,p,r,hp,he,hl,hr⟩ := factor_pieces _ _ (hb m) _ _ hv
  exact ⟨l,p,r,(legalWord_iff_infix ..).mpr ⟨k-m,a,hp⟩,he,hl,hr⟩

/-- All sufficiently long averages of a fixed pattern lie within the prescribed
tolerance of one center, uniformly over native points and averaging times. -/
theorem native_pattern_averages_eventually_close
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (w : Word) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ x : Subshift σ,
      |(∑ j ∈ Finset.range n, (if block x.val (j : ℤ) w.length = w then (1:ℝ) else 0))
        / (n : ℝ) - c| ≤ ε := by
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  obtain ⟨L,hL⟩ := exists_nat_gt ((w.length : ℝ)/δ)
  obtain ⟨m,hm⟩ := big_common_level σ hprim (L+1)
  let S (a : Letter) := iterWord σ m [a]
  have hS (a : Letter) : 0 < (S a).length := (Nat.succ_pos _).trans_le (hm a)
  have hseam (a : Letter) : (w.length : ℝ) ≤ δ * (S a).length := by
    have hLi : (L : ℝ) ≤ (S a).length := by exact_mod_cast (Nat.le_succ L).trans (hm a)
    have := (div_lt_iff₀ hd).mp hL
    nlinarith [mul_le_mul_of_nonneg_left hLi hd.le]
  obtain ⟨c,K,hc0,hc1,hK,hparent⟩ := bounded_parent_row σ β hprim hP w S hS
  obtain ⟨B,small,hcut⟩ := legal_factorization σ m
  obtain ⟨n₀,ht⟩ := exists_nat_gt (max (small : ℝ) ((2*B+K)/δ))
  have ht0 : small < n₀ := by exact_mod_cast ((le_max_left ..).trans_lt ht : (small:ℝ) < n₀)
  refine ⟨c,n₀,by omega,fun N hge x => ?_⟩
  have hN := ht.trans_le (Nat.cast_le.mpr hge : (n₀:ℝ) ≤ N)
  have hlarge : small < N := by exact_mod_cast ((le_max_left ..).trans_lt hN : (small:ℝ) < N)
  have hedge : 2*(B:ℝ)+K ≤ δ*N := by
    have := (div_lt_iff₀ hd).mp ((le_max_right ..).trans_lt hN)
    linarith
  obtain ⟨l,p,r,hp,he,hl,hr⟩ := hcut (block x.val 0 N) (x.property 0 N) (by rwa [lenBlock])
  let v := p.flatMap S
  change block x.val 0 N = l ++ v ++ r at he
  have hn : N = l.length + v.length + r.length := by
    simpa only [lenBlock,List.length_append] using congrArg List.length he
  have he' : block x.val 0 ((l ++ v) ++ r).length = (l ++ v) ++ r := by
    simpa only [List.length_append,← hn] using he
  obtain ⟨hleft,_⟩ := split_match x.val 0 (l ++ v) r he'
  obtain ⟨_,hv⟩ := split_match x.val 0 l v hleft
  let q (a : Letter) := tileCount w S a - c*(S a).length
  have hmiddle := complete_piece_estimate w S c δ hseam x.val p (0+l.length) hv
  change |hits w x.val (0+l.length) v.length -
    (c * v.length + physicalHeight q (population p))| ≤ δ * v.length at hmiddle
  have hpop := hparent p hp
  change |physicalHeight q (population p)| ≤ K at hpop
  have H (k : ℤ) (u : Word) : |hits w x.val k u.length - c*u.length| ≤ u.length := by
    obtain ⟨h₁,h₂⟩ := hits_bounds w x.val k u.length
    have ha : 0 ≤ c*u.length := mul_nonneg hc0 (Nat.cast_nonneg _)
    have hb : c*u.length ≤ (u.length:ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg u.length (α:=ℝ))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := abs_le.mp (H 0 l)
  have h₂ := abs_le.mp hmiddle
  have h₃ := abs_le.mp hpop
  have h₄ := abs_le.mp (H (0+(l.length + v.length : ℕ)) r)
  have hB₁ : (l.length : ℝ) ≤ B := by exact_mod_cast hl
  have hB₂ : (r.length : ℝ) ≤ B := by exact_mod_cast hr
  have hmid : v.length ≤ N := by omega
  have hmid' : δ*(v.length : ℝ) ≤ δ*N := mul_le_mul_of_nonneg_left (by exact_mod_cast hmid) hd.le
  have hN' : (N:ℝ) = l.length + v.length + r.length := by exact_mod_cast hn
  have hfull : |hits w x.val 0 N - c*N| ≤ ε*N := by
    nth_rw 1 [hn]
    rw [hits_add,hits_add]
    have hprod : c*(N:ℝ) = c*l.length + c*v.length + c*r.length := by rw [hN']; ring
    have hd2 : ε*(N:ℝ) = δ*N + δ*N := by dsimp [δ]; ring
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hpos : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (∑ j ∈ Finset.range N, (if block x.val (j : ℤ) w.length = w then (1:ℝ) else 0))
      = hits w x.val 0 N by simp [hits], div_sub' hpos.ne', abs_div,
      abs_of_pos hpos, mul_comm (N:ℝ) c]
  exact (div_le_iff₀ hpos).mpr hfull

/-- At a common positive averaging time, every native point has nearly the
same frequency for the specified local pattern. -/
theorem native_pattern_averages_close
    [Nat.AtLeastTwo Papers.pisot.Pisot.Native.AlphabetSize.card]
    (σ : Substitution) (β : ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (w : Word) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, ∀ x : Subshift σ,
      |(∑ j ∈ Finset.range n, (if block x.val (j : ℤ) w.length = w then (1:ℝ) else 0))
        / (n : ℝ) - c| ≤ ε := by
  obtain ⟨c,n,hn,h⟩ := native_pattern_averages_eventually_close σ β hprim hP w ε hε
  exact ⟨n,hn,c,h n le_rfl⟩

end Papers.pisot.Pisot.Native
