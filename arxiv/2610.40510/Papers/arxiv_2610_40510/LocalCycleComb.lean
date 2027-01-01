module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.ProfileMoments

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Conditional Short-Cycle Factorial Moments in the Configuration Model (Appendix D.3)

Combinatorial core of **Lemma 5.5(3)** (proof in Appendix D.3) of Zejia Chen,
Chunyang Wang, and Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold* (arXiv:2610.40510v2):

* `shortCycleFallProd`, `shortCycleFallProd_eq_card_validTuples`, `shortCycleFallProd_le_pow`:
  joint falling-factorial cycle-count product `C_{L,n}(g) = ∏_{ℓ=1}^L (X_{ℓ,n}(g))_{j_ℓ}` and
  deterministic polynomial bound `C_{L,n}(g) ≤ (n d²)^T` for every valid pairing `g`.
* `profileTransMat`, `trace_pow_eq_sum_cycNext`: empirical profile transition matrix
  `K_{ρ, Q} = diag(ρ)⁻¹ Q` and cyclic trace expansion
  `tr(A^k) = ∑_{s : Fin k → Fin m} ∏_{t : Fin k} A(s t, s (cycNext t))`.
* `cond_shortCycleFallProd_expect_approx`: uniform `O(n⁻¹)` conditional expectation asymptotic
  `|𝔼[C_{L,n} | σ, E] - ∏_{ℓ=1}^L (λ_ℓ tr(K_{ρ,Q}^ℓ))^{j_ℓ}| ≤ C / n` over all `n ≥ 1`, spin
  assignments `σ`, and feasible edge-count matrices `E` with vertex densities bounded below by
  `c₀ > 0`, proved via `pairing_enumeration_and_edge_prob` and the disjoint/overlapping cycle-tuple
  decomposition of `BollobasWormaldShortCycles`.
-/

public section

namespace Papers.arxiv_2610_40510

open Matrix MeasureTheory ProbabilityTheory Set
open PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
open scoped BigOperators ENNReal Finset Matrix Nat ProbabilityTheory

/-- Joint falling-factorial product of short-cycle counts
`C_{L,n}(g) = ∏_{ℓ=1}^L (X_{ℓ,n}(g))_{j_ℓ}` (Appendix D.3, proof of Lemma 5.5(3)). -/
@[expose] def shortCycleFallProd (d n L : ℕ) (j : Fin L → ℕ) (g : RegPairing d n) : ℕ :=
  ∏ ℓ : Fin L, (shortCycleCount d n (ℓ.1 + 1) g).descFactorial (j ℓ)

/-- Transition kernel `K_{ρ, Q} = diag(ρ)⁻¹ Q` associated with an empirical profile `(ρ, Q)`
(Appendix D.3, planted cycle moments in the proof of Lemma 5.5(3)). -/
@[expose] noncomputable def profileTransMat {m : ℕ} (ρ : Fin m → ℝ) (Q : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ Q a b / ρ a

theorem shortCycleFallProd_eq_card_validTuples {d n L : ℕ} (j : Fin L → ℕ)
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) :
    shortCycleFallProd d n L j g =
      ((validTuples d n L j).filter
        (fun T ↦ (regPairingToConfig g hg).containsSet (tupleEdges T))).card := by
  unfold shortCycleFallProd
  simp_rw [shortCycleCount_eq_cycleCount (Nat.succ_pos _) hg]
  exact prod_descFactorial_cycleCount_eq_card d n L j (regPairingToConfig g hg)

/-- Deterministic polynomial bound on `shortCycleFallProd` for every valid pairing `g`:
`C_{L,n}(g) ≤ (n * d * d) ^ (totalEdges j)`. -/
theorem shortCycleFallProd_le_pow {d n L : ℕ} (j : Fin L → ℕ)
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) :
    shortCycleFallProd d n L j g ≤ (n * d * d) ^ (totalEdges j) := by
  rw [shortCycleFallProd_eq_card_validTuples j hg]
  have h1 : ((validTuples d n L j).filter
      (fun T ↦ (regPairingToConfig g hg).containsSet (tupleEdges T))).card ≤
      (validTuples d n L j).card := Finset.card_filter_le _ _
  have h2 : (validTuples d n L j).card ≤ (n * d * d) ^ (totalEdges j) := by
    have hsub := card_validTuples_in_subset d n L j (Finset.univ : Finset (Fin n))
    have hfilt : (validTuples d n L j).filter (fun T ↦ tupleVertices T ⊆ Finset.univ) =
        validTuples d n L j := by
      ext T; simp
    simpa [hfilt] using hsub
  exact h1.trans h2

/-- Trace of the `k`-th power of a matrix as the sum of cyclic products along `cycNext`. -/
theorem trace_pow_eq_sum_cycNext {m k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.trace (A ^ k) =
      ∑ s : Fin k → Fin m, ∏ t : Fin k, A (s t) (s (cycNext hk t)) := by
  have hpow : ∀ (r : ℕ) (a b : Fin m),
      (A ^ (r + 1)) a b =
        ∑ p : Fin r → Fin m,
          ∏ t : Fin (r + 1),
            A (if h : t.1 = 0 then a else p ⟨t.1 - 1, by omega⟩)
              (if h : t.1 = r then b else p ⟨t.1, by omega⟩) := by
    intro r
    induction r with
    | zero => intro a b; simp
    | succ r ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih, Finset.sum_mul]
      let e : (Fin (r + 1) → Fin m) ≃ (Fin m × (Fin r → Fin m)) :=
        { toFun := fun p ↦ (p (Fin.last r), fun i ↦ p i.castSucc)
          invFun := fun q ↦ Fin.snoc q.2 q.1
          left_inv := fun p ↦ by
            funext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          right_inv := fun ⟨x, p⟩ ↦ by ext <;> simp }
      rw [← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hne : t.castSucc.1 ≠ r + 1 := by simp; omega
        congr 1
        simp only [hne, ↓reduceDIte]
        split_ifs with htr
        · congr 1; ext; exact htr
        · rfl
      · simp only [e, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        congr 1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hpow r]
  let e : (Fin (r + 1) → Fin m) ≃ (Fin m × (Fin r → Fin m)) :=
    { toFun := fun s ↦ (s 0, fun i ↦ s i.succ)
      invFun := fun q ↦ Fin.cons q.1 q.2
      left_inv := fun s ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun ⟨x, p⟩ ↦ by ext <;> simp }
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv e _ _ fun s ↦ ?_).symm
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have h1 : (if h : t.1 = 0 then s 0 else s (⟨t.1 - 1, by omega⟩ : Fin r).succ) = s t := by
    split_ifs with h0
    · congr 1; ext; exact h0.symm
    · congr 1; ext; simp; omega
  have h2 : (if h : t.1 = r then s 0 else s (⟨t.1, by omega⟩ : Fin r).succ) =
      s (cycNext hk t) := by
    split_ifs with hr
    · congr 1; ext; simp [cycNext, hr]
    · congr 1; ext
      simp only [Fin.val_succ, cycNext]
      exact (Nat.mod_eq_of_lt (by omega : t.1 + 1 < r + 1)).symm
  change A (s t) (s (cycNext hk t)) =
    A (if h : t.1 = 0 then s 0 else s (⟨t.1 - 1, by omega⟩ : Fin r).succ)
      (if h : t.1 = r then s 0 else s (⟨t.1, by omega⟩ : Fin r).succ)
  rw [h1, h2]

private lemma cond_pairing_containsSet_eq_edge_prob {n d m : ℕ}
    (σ : Fin n → Fin m)
    {S : Finset (Sym2 (Fin n × Fin d))}
    (hS : IsPartialMatching S) :
    ∃ (h₁ h₂ : Fin S.card → RegHalfEdge d n),
      Function.Injective (Sum.elim h₁ h₂) ∧
      (∀ (g : RegPairing d n) (hg : SimpleGraph.IsPairing g),
        (regPairingToConfig g hg).containsSet S ↔ ∀ r : Fin S.card, g (h₁ r) = h₂ r) ∧
      (∀ (f : Fin m → Fin m → ℝ) (hf : ∀ x y, f x y = f y x),
        ∏ r : Fin S.card, f (σ (h₁ r).1) (σ (h₂ r).1) =
          ∏ p ∈ S, Sym2.lift ⟨fun x y ↦ f (σ x.1) (σ y.1), fun _ _ ↦ by simp [hf]⟩ p) := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let h₁ : Fin S.card → RegHalfEdge d n := fun r ↦
    ⟨(Quot.out (eS r).1).1.1, (Quot.out (eS r).1).1.2⟩
  let h₂ : Fin S.card → RegHalfEdge d n := fun r ↦
    ⟨(Quot.out (eS r).1).2.1, (Quot.out (eS r).1).2.2⟩
  have hout : ∀ r : Fin S.card, s((Quot.out (eS r).1).1, (Quot.out (eS r).1).2) = (eS r).1 :=
    fun r ↦ by
      have := Quot.out_eq (eS r).1
      simpa only [Sym2.mk] using this
  have hmem₁ : ∀ r : Fin S.card, (Quot.out (eS r).1).1 ∈ (eS r).1 := fun r ↦ by
    have h := Sym2.mem_mk_left (Quot.out (eS r).1).1 (Quot.out (eS r).1).2
    rwa [hout r] at h
  have hmem₂ : ∀ r : Fin S.card, (Quot.out (eS r).1).2 ∈ (eS r).1 := fun r ↦ by
    have h := Sym2.mem_mk_right (Quot.out (eS r).1).1 (Quot.out (eS r).1).2
    rwa [hout r] at h
  have hinj : Function.Injective (Sum.elim h₁ h₂) := by
    have hconv : ∀ (a b : Fin n × Fin d),
        (⟨a.1, a.2⟩ : RegHalfEdge d n) = ⟨b.1, b.2⟩ → a = b := fun a b h ↦
      Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)
    intro x y hxy
    rcases x with r₁ | r₁ <;> rcases y with r₂ | r₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    · have hpt := hconv _ _ hxy
      by_contra hne
      have hpne : (eS r₁).1 ≠ (eS r₂).1 := fun h ↦
        hne (congrArg Sum.inl (eS.injective (Subtype.ext h)))
      exact hS.2 _ (eS r₁).2 _ (eS r₂).2 hpne _ ⟨hmem₁ r₁, hpt ▸ hmem₁ r₂⟩
    · have hpt := hconv _ _ hxy
      by_cases hrr : r₁ = r₂
      · subst hrr
        have hdiag : (eS r₁).1.IsDiag := by
          rw [← hout r₁, Sym2.mk_isDiag_iff]; exact hpt
        exact False.elim (hS.1 _ (eS r₁).2 hdiag)
      · have hpne : (eS r₁).1 ≠ (eS r₂).1 := fun h ↦ hrr (eS.injective (Subtype.ext h))
        exact False.elim (hS.2 _ (eS r₁).2 _ (eS r₂).2 hpne _ ⟨hmem₁ r₁, hpt ▸ hmem₂ r₂⟩)
    · have hpt := hconv _ _ hxy
      by_cases hrr : r₁ = r₂
      · subst hrr
        have hdiag : (eS r₁).1.IsDiag := by
          rw [← hout r₁, Sym2.mk_isDiag_iff]; exact hpt.symm
        exact False.elim (hS.1 _ (eS r₁).2 hdiag)
      · have hpne : (eS r₁).1 ≠ (eS r₂).1 := fun h ↦ hrr (eS.injective (Subtype.ext h))
        exact False.elim (hS.2 _ (eS r₁).2 _ (eS r₂).2 hpne _ ⟨hmem₂ r₁, hpt ▸ hmem₁ r₂⟩)
    · have hpt := hconv _ _ hxy
      by_contra hne
      have hpne : (eS r₁).1 ≠ (eS r₂).1 := fun h ↦
        hne (congrArg Sum.inr (eS.injective (Subtype.ext h)))
      exact hS.2 _ (eS r₁).2 _ (eS r₂).2 hpne _ ⟨hmem₂ r₁, hpt ▸ hmem₂ r₂⟩
  refine ⟨h₁, h₂, hinj, fun g hg ↦ ?_, fun f hf ↦ ?_⟩
  · constructor
    · intro hcont r
      have hedge := hcont (eS r).1 (eS r).2
      rw [← hout r, PerfectMatching.hasEdge_mk] at hedge
      simp only [regPairingToConfig] at hedge
      exact Sigma.ext (congrArg Prod.fst hedge) (heq_of_eq (congrArg Prod.snd hedge))
    · intro hgr p hp
      obtain ⟨r, hr⟩ := eS.surjective ⟨p, hp⟩
      have hpr : (eS r).1 = p := congrArg Subtype.val hr
      rw [← hpr, ← hout r, PerfectMatching.hasEdge_mk]
      have h1 := hgr r
      simp only [regPairingToConfig, h₁, h₂] at h1 ⊢
      exact Prod.ext (congrArg Sigma.fst h1) (eq_of_heq (Sigma.mk.inj h1).2)
  · rw [← Finset.prod_coe_sort S]
    refine Fintype.prod_equiv eS _ _ fun r ↦ ?_
    conv_rhs => rw [← hout r]
    rfl

private lemma cond_uniform_containsSet_prob_eq {n d m : ℕ}
    (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ)
    (S : Finset (Sym2 (Fin n × Fin d))) :
    let μ := ProbabilityTheory.cond (cmMeasure d n)
      {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}
    (∀ (h₁ h₂ : Fin S.card → RegHalfEdge d n),
      (∀ (g : RegPairing d n) (hg : SimpleGraph.IsPairing g),
        (regPairingToConfig g hg).containsSet S ↔ ∀ r : Fin S.card, g (h₁ r) = h₂ r) →
      μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
        (regPairingToConfig g hg).containsSet S} =
        μ.real {g : RegPairing d n | ∀ r : Fin S.card, g (h₁ r) = h₂ r}) := by
  classical
  intro μ h₁ h₂ hiff
  let Compat := compatiblePairings d σ E
  rw [show μ = ProbabilityTheory.uniformOn (Compat : Set _) from
    cond_configPairingMeasure_profile_eq_uniformOn σ E]
  have hS₁ : ({g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
      (regPairingToConfig g hg).containsSet S} : Set _) =
      ((Finset.univ.filter fun g : RegPairing d n ↦ ∃ hg : SimpleGraph.IsPairing g,
        (regPairingToConfig g hg).containsSet S) : Set _) := by ext; simp
  have hS₂ : ({g : RegPairing d n | ∀ r : Fin S.card, g (h₁ r) = h₂ r} : Set _) =
      ((Finset.univ.filter fun g : RegPairing d n ↦ ∀ r : Fin S.card, g (h₁ r) = h₂ r) : Set _) :=
    by ext; simp
  have hinter : Compat ∩ Finset.univ.filter (fun g : RegPairing d n ↦
        ∃ hg : SimpleGraph.IsPairing g, (regPairingToConfig g hg).containsSet S) =
      Compat ∩ Finset.univ.filter (fun g : RegPairing d n ↦ ∀ r : Fin S.card, g (h₁ r) = h₂ r) := by
    ext g
    simp only [Finset.mem_inter, Compat, compatiblePairings, Finset.mem_filter,
      SimpleGraph.mem_pairingFinset, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hg, hE⟩, _, hcont⟩ ↦ ⟨⟨hg, hE⟩, (hiff g hg).mp hcont⟩,
      fun ⟨⟨hg, hE⟩, hgr⟩ ↦ ⟨⟨hg, hE⟩, hg, (hiff g hg).mpr hgr⟩⟩
  rw [measureReal_def, measureReal_def, hS₁, hS₂,
    ProbabilityTheory.uniformOn_apply_finset, ProbabilityTheory.uniformOn_apply_finset, hinter]

private lemma cond_shortCycleFallProd_eq_sum_validTuples {n d m L : ℕ}
    (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ) (j : Fin L → ℕ) :
    let μ := ProbabilityTheory.cond (cmMeasure d n)
      {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}
    ∫ g, (shortCycleFallProd d n L j g : ℝ) ∂μ =
      ∑ T ∈ validTuples d n L j,
        μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges T)} := by
  classical
  intro μ
  let Compat := compatiblePairings d σ E
  rw [show μ = ProbabilityTheory.uniformOn (Compat : Set _) from
    cond_configPairingMeasure_profile_eq_uniformOn σ E,
    Finset.integral_uniformOn_finset, smul_eq_mul]
  have hterm : ∀ T ∈ validTuples d n L j,
      (ProbabilityTheory.uniformOn (Compat : Set _)).real
        {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges T)} =
      (#Compat : ℝ)⁻¹ *
        ((Compat.filter fun g ↦ ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges T)).card : ℝ) := fun T _ ↦ by
    have hset : ({g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
        (regPairingToConfig g hg).containsSet (tupleEdges T)} : Set _) =
        ((Finset.univ.filter fun g : RegPairing d n ↦ ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges T)) : Set _) := by ext; simp
    have hinter : Compat ∩ Finset.univ.filter (fun g : RegPairing d n ↦
          ∃ hg : SimpleGraph.IsPairing g, (regPairingToConfig g hg).containsSet (tupleEdges T)) =
        Compat.filter (fun g ↦ ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges T)) := by
      ext g; simp
    rw [measureReal_def, hset, ProbabilityTheory.uniformOn_apply_finset, hinter,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hsum_nat :
      ∑ g ∈ Compat, shortCycleFallProd d n L j g =
        ∑ T ∈ validTuples d n L j,
          (Compat.filter fun g ↦ ∃ hg : SimpleGraph.IsPairing g,
            (regPairingToConfig g hg).containsSet (tupleEdges T)).card := by
    have h1 : ∑ g ∈ Compat, shortCycleFallProd d n L j g =
        ∑ g ∈ Compat,
          ((validTuples d n L j).filter fun T ↦ ∃ hg : SimpleGraph.IsPairing g,
            (regPairingToConfig g hg).containsSet (tupleEdges T)).card := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hgP : SimpleGraph.IsPairing g :=
        SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hg).1
      rw [shortCycleFallProd_eq_card_validTuples j hgP]
      congr 1; ext T; simp [hgP]
    rw [h1]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  exact_mod_cast hsum_nat

private lemma nat_pow_sub_descFactorial_le {n E : ℕ} (hn : 1 ≤ n) (hE : 1 ≤ E) :
    (n : ℝ) ^ E - (n.descFactorial E : ℝ) ≤ (E : ℝ) ^ 2 * (n : ℝ) ^ (E - 1) := by
  induction E with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      set m := k + 1
      have hm : 1 ≤ m := Nat.succ_pos k
      have hdesc_le : (n.descFactorial m : ℝ) ≤ (n : ℝ) ^ m := by
        exact_mod_cast Nat.descFactorial_le_pow n m
      by_cases hnm : n ≤ m
      · have h0 : n.descFactorial (m + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [h0, Nat.cast_zero, sub_zero, Nat.add_sub_cancel, pow_succ']
        have hn_le : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
          have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          push_cast; nlinarith
        exact mul_le_mul_of_nonneg_right hn_le (by positivity)
      · have hstep : n.descFactorial (m + 1) = (n - m) * n.descFactorial m :=
          Nat.descFactorial_succ n m
        have hstepR : (n.descFactorial (m + 1) : ℝ) =
            ((n : ℝ) - (m : ℝ)) * (n.descFactorial m : ℝ) := by
          rw [hstep, Nat.cast_mul, Nat.cast_sub (by omega : m ≤ n)]
        have hih := ih hm
        have hpow_eq : (n : ℝ) * (n : ℝ) ^ (m - 1) = (n : ℝ) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
        rw [hstepR, Nat.add_sub_cancel, pow_succ']
        have h1 : (n : ℝ) * (n : ℝ) ^ m - ((n : ℝ) - (m : ℝ)) * (n.descFactorial m : ℝ) =
            (n : ℝ) * ((n : ℝ) ^ m - (n.descFactorial m : ℝ)) +
              (m : ℝ) * (n.descFactorial m : ℝ) := by ring
        rw [h1]
        have h2 : (n : ℝ) * ((n : ℝ) ^ m - (n.descFactorial m : ℝ)) ≤
            (m : ℝ) ^ 2 * (n : ℝ) ^ m := by
          calc (n : ℝ) * ((n : ℝ) ^ m - (n.descFactorial m : ℝ))
              ≤ (n : ℝ) * ((m : ℝ) ^ 2 * (n : ℝ) ^ (m - 1)) :=
                  mul_le_mul_of_nonneg_left hih (by positivity)
            _ = (m : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ) ^ (m - 1)) := by ring
            _ = (m : ℝ) ^ 2 * (n : ℝ) ^ m := by rw [hpow_eq]
        have h3 : (m : ℝ) * (n.descFactorial m : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hdesc_le (by positivity)
        have h4 : ((m : ℝ) ^ 2 + (m : ℝ)) * (n : ℝ) ^ m ≤
            (((m + 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; nlinarith
        linarith

private lemma cond_overlapTuples_sum_le_div_n {d m L : ℕ} (hd : 1 ≤ d) (j : Fin L → ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (n : ℕ) (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ),
        1 ≤ n →
        IsFeasibleProfile n d m (vertexSpinCount σ) E →
        (∀ a : Fin m, c₀ ≤ (vertexSpinCount σ a : ℝ) / (n : ℝ)) →
        ∑ T ∈ overlapTuples d n L j,
          (ProbabilityTheory.cond (cmMeasure d n)
            {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}).real
            {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
              (regPairingToConfig g hg).containsSet (tupleEdges T)} ≤ K / (n : ℝ) := by
  classical
  let E_tot := totalEdges j
  choose C_e hC_e_nn hC_e using fun e : Fin E_tot ↦
    pairing_enumeration_and_edge_prob (d := d) (m := m) (e := e.1 + 1) hd (Nat.succ_pos e.1) hc₀
  let C_max : ℝ := ∑ e : Fin E_tot, C_e e
  have hC_max_nn : 0 ≤ C_max := Finset.sum_nonneg fun e _ ↦ hC_e_nn e
  let B : ℝ := max 1 (c₀ ^ 2)⁻¹
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let M : ℝ := B ^ E_tot + C_max
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨(∑ v ∈ Finset.range E_tot, ((v * d * d : ℕ) : ℝ) ^ E_tot) * M, by positivity, ?_⟩
  intro n σ E hn hfeas hc_lb
  let μ := ProbabilityTheory.cond (cmMeasure d n)
    {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}
  let S_real := (overlapTuples d n L j).filter (fun T ↦ IsPartialMatching (tupleEdges T))
  have hsum_eq :
      ∑ T ∈ overlapTuples d n L j,
        μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges T)} =
      ∑ T ∈ S_real,
        μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges T)} := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hnot ↦ ?_
    have hnm : ¬ IsPartialMatching (tupleEdges T) := fun hm ↦
      hnot (Finset.mem_filter.mpr ⟨hT, hm⟩)
    have hempty : {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
        (regPairingToConfig g hg).containsSet (tupleEdges T)} = ∅ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hg, hcont⟩
      exact hnm (isPartialMatching_of_containsSet hcont)
    rw [hempty, measureReal_empty]
  rw [hsum_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hdn_ge_n : (n : ℝ) ≤ ((d * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left n (by omega)
  have hQ_le1 : ∀ x y : Fin m, (E x y : ℝ) / ((d * n : ℕ) : ℝ) ≤ 1 := fun x y ↦ by
    rw [div_le_one (by positivity)]
    have h1 : E x y ≤ d * vertexSpinCount σ x :=
      (Finset.single_le_sum (f := E x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans_eq
        (hfeas.2.2.1 x)
    have h2 : vertexSpinCount σ x ≤ n :=
      (Finset.single_le_sum (f := vertexSpinCount σ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ x)).trans_eq hfeas.1
    exact_mod_cast h1.trans (Nat.mul_le_mul_left d h2)
  have hterm : ∀ T ∈ S_real,
      μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
        (regPairingToConfig g hg).containsSet (tupleEdges T)} ≤
        M * ((n : ℝ) ^ ((tupleVertices T).card + 1))⁻¹ := fun T hT ↦ by
    rcases Finset.mem_filter.mp hT with ⟨hTov, hm⟩
    obtain ⟨hv_lt, he_le⟩ := overlapTuple_vertices_lt_edges hTov hm
    set e := (tupleEdges T).card
    have he_pos : 1 ≤ e := by omega
    obtain ⟨h₁, h₂, hinj, hiff, _⟩ := cond_pairing_containsSet_eq_edge_prob σ hm
    rw [cond_uniform_containsSet_prob_eq σ E (tupleEdges T) h₁ h₂ hiff]
    let ei : Fin E_tot := ⟨e - 1, by omega⟩
    have hei_eq : ei.1 + 1 = e := by dsimp only [ei]; omega
    have hinj' : Function.Injective
        (Sum.elim (fun r : Fin (ei.1 + 1) ↦ h₁ (r.cast hei_eq))
          (fun r : Fin (ei.1 + 1) ↦ h₂ (r.cast hei_eq))) := by
      intro x y hxy
      have h1 : (Equiv.sumCongr (finCongr hei_eq) (finCongr hei_eq)) x =
          (Equiv.sumCongr (finCongr hei_eq) (finCongr hei_eq)) y :=
        hinj (by rcases x with r | r <;> rcases y with r' | r' <;> exact hxy)
      exact (Equiv.sumCongr (finCongr hei_eq) (finCongr hei_eq)).injective h1
    have hbound := hC_e ei n σ E (fun r ↦ h₁ (r.cast hei_eq)) (fun r ↦ h₂ (r.cast hei_eq)) hn hfeas
      hinj' (fun r ↦ ⟨hc_lb _, hc_lb _⟩)
    have hset_eq : {ℳ : RegPairing d n | ∀ r : Fin (ei.1 + 1),
        ℳ (h₁ (r.cast hei_eq)) = h₂ (r.cast hei_eq)} =
        {ℳ : RegPairing d n | ∀ r : Fin e, ℳ (h₁ r) = h₂ r} := by
      ext ℳ; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h r ↦ by simpa using h (r.cast hei_eq.symm), fun h r ↦ h _⟩
    rw [hset_eq] at hbound
    have hprob_le : μ.real {ℳ : RegPairing d n | ∀ r : Fin e, ℳ (h₁ r) = h₂ r} ≤
        (((d * n : ℕ) : ℝ) ^ (ei.1 + 1))⁻¹ *
          ((∏ r : Fin (ei.1 + 1),
              ((E (σ (h₁ (r.cast hei_eq)).1) (σ (h₂ (r.cast hei_eq)).1) : ℝ) /
                  ((d * n : ℕ) : ℝ)) /
                (((vertexSpinCount σ (σ (h₁ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)) *
                  ((vertexSpinCount σ (σ (h₂ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)))) +
            C_e ei / (n : ℝ)) := by
      have h1 := (abs_sub_le_iff.mp hbound).1
      linarith
    have hprod_le : (∏ r : Fin (ei.1 + 1),
        ((E (σ (h₁ (r.cast hei_eq)).1) (σ (h₂ (r.cast hei_eq)).1) : ℝ) / ((d * n : ℕ) : ℝ)) /
          (((vertexSpinCount σ (σ (h₁ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)) *
            ((vertexSpinCount σ (σ (h₂ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)))) ≤ B ^ E_tot := by
      have hle_e : (∏ r : Fin (ei.1 + 1),
          ((E (σ (h₁ (r.cast hei_eq)).1) (σ (h₂ (r.cast hei_eq)).1) : ℝ) / ((d * n : ℕ) : ℝ)) /
            (((vertexSpinCount σ (σ (h₁ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)) *
              ((vertexSpinCount σ (σ (h₂ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)))) ≤
          ∏ _r : Fin (ei.1 + 1), B := by
        refine Finset.prod_le_prod₀ (fun r _ ↦ by positivity) fun r _ ↦ ?_
        have hden : c₀ ^ 2 ≤ ((vertexSpinCount σ (σ (h₁ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)) *
            ((vertexSpinCount σ (σ (h₂ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)) := by
          rw [sq]; exact mul_le_mul (hc_lb _) (hc_lb _) hc₀.le (by positivity)
        calc ((E (σ (h₁ (r.cast hei_eq)).1) (σ (h₂ (r.cast hei_eq)).1) : ℝ) / ((d * n : ℕ) : ℝ)) /
              (((vertexSpinCount σ (σ (h₁ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)) *
                ((vertexSpinCount σ (σ (h₂ (r.cast hei_eq)).1) : ℝ) / (n : ℝ)))
            ≤ 1 / c₀ ^ 2 := div_le_div₀ zero_le_one (hQ_le1 _ _) (sq_pos_of_pos hc₀) hden
          _ = (c₀ ^ 2)⁻¹ := one_div _
          _ ≤ B := le_max_right _ _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle_e
      exact hle_e.trans (pow_le_pow_right₀ hB_ge1 (by omega))
    have hCe_le : C_e ei / (n : ℝ) ≤ C_max :=
      (div_le_self (hC_e_nn ei) hn_ge1).trans
        (Finset.single_le_sum (fun k _ ↦ hC_e_nn k) (Finset.mem_univ ei))
    have hinv_le : (((d * n : ℕ) : ℝ) ^ (ei.1 + 1))⁻¹ ≤
        ((n : ℝ) ^ ((tupleVertices T).card + 1))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      calc (n : ℝ) ^ ((tupleVertices T).card + 1)
          ≤ (n : ℝ) ^ (ei.1 + 1) := pow_le_pow_right₀ hn_ge1 (by omega)
        _ ≤ ((d * n : ℕ) : ℝ) ^ (ei.1 + 1) := pow_le_pow_left₀ hn_pos.le hdn_ge_n _
    calc μ.real {ℳ : RegPairing d n | ∀ r : Fin e, ℳ (h₁ r) = h₂ r}
        ≤ (((d * n : ℕ) : ℝ) ^ (ei.1 + 1))⁻¹ * M :=
            hprob_le.trans (mul_le_mul_of_nonneg_left (add_le_add hprod_le hCe_le) (by positivity))
      _ ≤ ((n : ℝ) ^ ((tupleVertices T).card + 1))⁻¹ * M :=
            mul_le_mul_of_nonneg_right hinv_le hM_nn
      _ = M * ((n : ℝ) ^ ((tupleVertices T).card + 1))⁻¹ := mul_comm _ _
  have hmaps : ∀ T ∈ S_real, (tupleVertices T).card ∈ Finset.range E_tot := fun T hT ↦ by
    rcases Finset.mem_filter.mp hT with ⟨hTov, hm⟩
    obtain ⟨hv_lt, he_le⟩ := overlapTuple_vertices_lt_edges hTov hm
    exact Finset.mem_range.mpr (by omega)
  calc ∑ T ∈ S_real, μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
        (regPairingToConfig g hg).containsSet (tupleEdges T)}
      ≤ ∑ T ∈ S_real, M * ((n : ℝ) ^ ((tupleVertices T).card + 1))⁻¹ := Finset.sum_le_sum hterm
    _ = ∑ v ∈ Finset.range E_tot,
          ∑ T ∈ S_real.filter (fun T ↦ (tupleVertices T).card = v),
            M * ((n : ℝ) ^ ((tupleVertices T).card + 1))⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ v ∈ Finset.range E_tot,
          ((S_real.filter (fun T ↦ (tupleVertices T).card = v)).card : ℝ) *
            (M * ((n : ℝ) ^ (v + 1))⁻¹) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hcongr : ∑ T ∈ S_real.filter (fun T ↦ (tupleVertices T).card = v),
              M * ((n : ℝ) ^ ((tupleVertices T).card + 1))⁻¹ =
            ∑ _T ∈ S_real.filter (fun T ↦ (tupleVertices T).card = v),
              M * ((n : ℝ) ^ (v + 1))⁻¹ :=
          Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ Finset.range E_tot, (((v * d * d : ℕ) : ℝ) ^ E_tot * M) / (n : ℝ) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hsub : S_real.filter (fun T ↦ (tupleVertices T).card = v) ⊆
            (Finset.powersetCard v (Finset.univ : Finset (Fin n))).biUnion
              (fun V ↦ (validTuples d n L j).filter (fun T ↦ tupleVertices T ⊆ V)) := by
          intro T hT
          simp only [Finset.mem_filter, S_real, overlapTuples] at hT
          refine Finset.mem_biUnion.mpr ⟨tupleVertices T,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT.2⟩,
            Finset.mem_filter.mpr ⟨hT.1.1.1, Finset.Subset.rfl⟩⟩
        have hcard_nat : (S_real.filter (fun T ↦ (tupleVertices T).card = v)).card ≤
            n ^ v * (v * d * d) ^ E_tot := by
          calc (S_real.filter (fun T ↦ (tupleVertices T).card = v)).card
              ≤ ((Finset.powersetCard v (Finset.univ : Finset (Fin n))).biUnion
                  (fun V ↦ (validTuples d n L j).filter (fun T ↦ tupleVertices T ⊆ V))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ V ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
                  ((validTuples d n L j).filter (fun T ↦ tupleVertices T ⊆ V)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _V ∈ Finset.powersetCard v (Finset.univ : Finset (Fin n)),
                  (v * d * d) ^ E_tot :=
                Finset.sum_le_sum fun V hV ↦ by
                  simpa [(Finset.mem_powersetCard.mp hV).2] using
                    card_validTuples_in_subset d n L j V
            _ = n.choose v * (v * d * d) ^ E_tot := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul]
            _ ≤ n ^ v * (v * d * d) ^ E_tot :=
                Nat.mul_le_mul_right _ (Nat.choose_le_pow n v)
        have hcard_real : ((S_real.filter (fun T ↦ (tupleVertices T).card = v)).card : ℝ) ≤
            (n : ℝ) ^ v * ((v * d * d : ℕ) : ℝ) ^ E_tot := by exact_mod_cast hcard_nat
        calc ((S_real.filter (fun T ↦ (tupleVertices T).card = v)).card : ℝ) *
              (M * ((n : ℝ) ^ (v + 1))⁻¹)
            ≤ ((n : ℝ) ^ v * ((v * d * d : ℕ) : ℝ) ^ E_tot) * (M * ((n : ℝ) ^ (v + 1))⁻¹) :=
              mul_le_mul_of_nonneg_right hcard_real (by positivity)
          _ = (((v * d * d : ℕ) : ℝ) ^ E_tot * M) / (n : ℝ) := by
              rw [pow_succ]; field_simp [hn_pos.ne']
    _ = ((∑ v ∈ Finset.range E_tot, ((v * d * d : ℕ) : ℝ) ^ E_tot) * M) / (n : ℝ) := by
        rw [← Finset.sum_div, ← Finset.sum_mul]

private lemma cond_disjointTuples_sum_approx {d m L : ℕ} (hd : 1 ≤ d) (j : Fin L → ℕ)
    (hE_pos : 1 ≤ totalEdges j) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (n : ℕ) (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ),
        1 ≤ n →
        IsFeasibleProfile n d m (vertexSpinCount σ) E →
        (∀ a : Fin m, c₀ ≤ (vertexSpinCount σ a : ℝ) / (n : ℝ)) →
        |(∑ T ∈ disjointTuples d n L j,
            (ProbabilityTheory.cond (cmMeasure d n)
              {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}).real
              {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
                (regPairingToConfig g hg).containsSet (tupleEdges T)}) -
          ∏ ℓ : Fin L, (cyclePoissonMean d (ℓ.1 + 1) *
            Matrix.trace ((profileTransMat (profileVertexDensity n m (vertexSpinCount σ))
              (profileEdgeDensity n d m E)) ^ (ℓ.1 + 1))) ^ (j ℓ)| ≤ K / (n : ℝ) := by
  classical
  let E_tot := totalEdges j
  let D : ℕ := ∏ ℓ : Fin L, (2 * (ℓ.1 + 1)) ^ (j ℓ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Finset.prod_pos fun ℓ _ ↦ pow_pos (by omega) _
  let lamProd : ℝ := ∏ ℓ : Fin L, cyclePoissonMean d (ℓ.1 + 1) ^ (j ℓ)
  have hlamProd_eq : lamProd = ((d : ℝ) - 1) ^ E_tot / (D : ℝ) := by
    simp only [lamProd, cyclePoissonMean, div_pow, Finset.prod_div_distrib, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, E_tot, totalEdges, D]
    congr 1; push_cast; rfl
  have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
  have hlamProd_nn : 0 ≤ lamProd := by rw [hlamProd_eq]; positivity
  obtain ⟨C_edge, hC_edge_nn, hC_edge⟩ :=
    pairing_enumeration_and_edge_prob (d := d) (m := m) (e := E_tot) hd hE_pos hc₀
  let B : ℝ := max 1 (c₀ ^ 2)⁻¹
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  let K : ℝ := lamProd * (C_edge + (E_tot : ℝ) ^ 2 * B ^ E_tot)
  refine ⟨K, by positivity, ?_⟩
  intro n σ E hn hfeas hc_lb
  let μ := ProbabilityTheory.cond (cmMeasure d n)
    {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}
  let ρ := profileVertexDensity n m (vertexSpinCount σ)
  let Q := profileEdgeDensity n d m E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_pos : ∀ a : Fin m, 0 < ρ a := fun a ↦ lt_of_lt_of_le hc₀ (hc_lb a)
  have hQ_le1 : ∀ x y : Fin m, Q x y ≤ 1 := fun x y ↦ by
    dsimp only [Q, profileEdgeDensity]
    rw [div_le_one (by positivity)]
    have h1 : E x y ≤ d * vertexSpinCount σ x :=
      (Finset.single_le_sum (f := E x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans_eq
        (hfeas.2.2.1 x)
    have h2 : vertexSpinCount σ x ≤ n :=
      (Finset.single_le_sum (f := vertexSpinCount σ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ x)).trans_eq hfeas.1
    exact_mod_cast h1.trans (Nat.mul_le_mul_left d h2)
  let OrientedTuple := ∀ ℓ : Fin L, Fin (j ℓ) → CycleSpec d n (ℓ.1 + 1)
  let proj : OrientedTuple → CycleTuple d n L j :=
    fun O ℓ a ↦ (O ℓ a).edges (Nat.succ_pos ℓ.1)
  let S_disj : Finset OrientedTuple :=
    Finset.univ.filter (fun O ↦ proj O ∈ disjointTuples d n L j)
  let Idx := Σ ℓ : Fin L, Fin (j ℓ) × Fin (ℓ.1 + 1)
  let OffDiag := {p : Fin d × Fin d // p.1 ≠ p.2}
  have hIdx_card : Fintype.card Idx = E_tot := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, E_tot, totalEdges,
      mul_comm]
  have hOffDiag_card : Fintype.card OffDiag = d * (d - 1) := by
    have hcompl : Fintype.card OffDiag =
        Fintype.card (Fin d × Fin d) - Fintype.card {p : Fin d × Fin d // p.1 = p.2} := by
      simpa only [OffDiag] using Fintype.card_subtype_compl (fun p : Fin d × Fin d ↦ p.1 = p.2)
    have hdiag : Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d := by
      let ed : {p : Fin d × Fin d // p.1 = p.2} ≃ Fin d :=
        { toFun := fun p ↦ p.1.1
          invFun := fun x ↦ ⟨(x, x), rfl⟩
          left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (by simpa using h))
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr ed, Fintype.card_fin]
    rw [hcompl, hdiag, Fintype.card_prod, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  -- Step 1: Fiberwise rewrite over oriented cycle tuples (`D` orientations per disjoint tuple).
  have hfiber_sum : ∀ F : CycleTuple d n L j → ℝ,
      ∑ T ∈ disjointTuples d n L j, F T = (D : ℝ)⁻¹ * ∑ O ∈ S_disj, F (proj O) := fun F ↦ by
    have hfib_card : ∀ T ∈ disjointTuples d n L j,
        ((Finset.univ : Finset OrientedTuple).filter (fun O ↦ proj O = T)).card = D := by
      intro T hT
      simp only [disjointTuples, validTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      let e1 : {O : OrientedTuple // proj O = T} ≃
          ∀ ℓ : Fin L, ∀ a : Fin (j ℓ),
            {c : CycleSpec d n (ℓ.1 + 1) // c.edges (Nat.succ_pos ℓ.1) = T ℓ a} :=
        { toFun := fun ⟨O, hO⟩ ℓ a ↦ ⟨O ℓ a, congrFun (congrFun hO ℓ) a⟩
          invFun := fun f ↦ ⟨fun ℓ a ↦ (f ℓ a).1, funext fun ℓ ↦ funext fun a ↦ (f ℓ a).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e1]
      simp only [Fintype.card_pi, D]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      have hconst : ∀ a : Fin (j ℓ),
          Fintype.card {c : CycleSpec d n (ℓ.1 + 1) // c.edges (Nat.succ_pos ℓ.1) = T ℓ a} =
            2 * (ℓ.1 + 1) := fun a ↦ by
        rw [Fintype.card_subtype]
        convert CycleSpec.card_fibers_edges (Nat.succ_pos ℓ.1) ((hT.1 ℓ).1 a)
      simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_O : ∑ O ∈ S_disj, F (proj O) = (D : ℝ) * ∑ T ∈ disjointTuples d n L j, F T := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := disjointTuples d n L j)
        (fun O hO ↦ (Finset.mem_filter.mp hO).2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hfilt : S_disj.filter (fun O ↦ proj O = T) =
          Finset.univ.filter (fun O ↦ proj O = T) := by
        ext O; simp only [S_disj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hT, h⟩⟩
      rw [hfilt, Finset.sum_congr rfl fun O hO ↦ by rw [(Finset.mem_filter.mp hO).2],
        Finset.sum_const, nsmul_eq_mul, hfib_card T hT]
    rw [hsum_O, inv_mul_cancel_left₀ hD_pos.ne']
  -- Step 2: Bijection `{O // O ∈ S_disj} ≃ (Idx ↪ Fin n) × (Idx → OffDiag)`.
  have hmem_S : ∀ O : OrientedTuple,
      O ∈ S_disj ↔ Function.Injective (fun x : Idx ↦ (O x.1 x.2.1).verts x.2.2) := by
    intro O
    simp only [S_disj, disjointTuples, validTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hdisj⟩ ⟨i₁, a₁, t₁⟩ ⟨i₂, a₂, t₂⟩ heq
      dsimp only at heq
      by_cases hia : (i₁, a₁.1) = (i₂, a₂.1)
      · have hi : i₁ = i₂ := congrArg Prod.fst hia
        subst hi
        have ha : a₁ = a₂ := Fin.ext (congrArg Prod.snd hia)
        subst ha
        have ht : t₁ = t₂ := (O i₁ a₁).verts_inj heq
        subst ht; rfl
      · exfalso
        have hd' := hdisj i₁ a₁ i₂ a₂ hia
        simp only [proj, ← CycleSpec.vertexSet_eq_edgeVertices] at hd'
        exact Finset.disjoint_left.mp hd'
          (Finset.mem_image_of_mem _ (Finset.mem_univ t₁))
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t₂))
    · intro hinj
      have hdisj : IsVertexDisjoint (proj O) := by
        intro i₁ a₁ i₂ a₂ hia
        simp only [proj, ← CycleSpec.vertexSet_eq_edgeVertices]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨t₁, _, ht₁⟩
        rcases Finset.mem_image.mp hv2 with ⟨t₂, _, ht₂⟩
        have heq : (⟨i₁, (a₁, t₁)⟩ : Idx) = ⟨i₂, (a₂, t₂)⟩ :=
          hinj (by dsimp only; rw [ht₁, ht₂])
        cases heq; exact hia rfl
      refine ⟨fun i ↦ ⟨fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun a₁ a₂ he ↦ ?_⟩, hdisj⟩
      by_contra hne
      have hd' := hdisj i a₁ i a₂ fun h ↦ hne (Fin.ext (congrArg Prod.snd h))
      rw [congrArg edgeVertices he] at hd'
      simp only [proj, ← CycleSpec.vertexSet_eq_edgeVertices] at hd'
      exact Finset.disjoint_left.mp hd'
        (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, Nat.succ_pos i.1⟩ : Fin (i.1 + 1))))
        (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, Nat.succ_pos i.1⟩ : Fin (i.1 + 1))))
  let e_disj : {O : OrientedTuple // O ∈ S_disj} ≃ (Idx ↪ Fin n) × (Idx → OffDiag) :=
    { toFun := fun ⟨O, hO⟩ ↦
        (⟨fun x ↦ (O x.1 x.2.1).verts x.2.2, (hmem_S O).mp hO⟩,
         fun x ↦ ⟨((O x.1 x.2.1).inPort x.2.2, (O x.1 x.2.1).outPort x.2.2),
           (O x.1 x.2.1).port_ne x.2.2⟩)
      invFun := fun ⟨f, p⟩ ↦
        ⟨fun i a ↦
          { verts := fun t ↦ f ⟨i, (a, t)⟩
            verts_inj := fun t₁ t₂ h ↦ by
              have h' := f.injective h
              exact congrArg (fun z : Fin (j i) × Fin (i.1 + 1) ↦ z.2)
                (eq_of_heq (Sigma.mk.inj h').2)
            inPort := fun t ↦ (p ⟨i, (a, t)⟩).1.1
            outPort := fun t ↦ (p ⟨i, (a, t)⟩).1.2
            port_ne := fun t ↦ (p ⟨i, (a, t)⟩).2 },
         (hmem_S _).mpr f.injective⟩
      left_inv := fun ⟨O, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun a ↦ CycleSpec.ext rfl rfl rfl)
      right_inv := fun ⟨f, p⟩ ↦ Prod.ext (by ext ⟨i, a, t⟩; rfl)
        (funext fun ⟨i, a, t⟩ ↦ Subtype.ext (Prod.ext rfl rfl)) }
  -- Step 3: Per-oriented-tuple edge inclusion approximation.
  let spinWeight : (Idx → Fin m) → ℝ := fun s ↦
    ∏ x : Idx, Q (s x) (s ⟨x.1, (x.2.1, cycNext (Nat.succ_pos x.1.1) x.2.2)⟩) /
      (ρ (s x) * ρ (s ⟨x.1, (x.2.1, cycNext (Nat.succ_pos x.1.1) x.2.2)⟩))
  have hspinWeight_bounds : ∀ s : Idx → Fin m, 0 ≤ spinWeight s ∧ spinWeight s ≤ B ^ E_tot := by
    intro s
    refine ⟨Finset.prod_nonneg fun x _ ↦ by
        dsimp only [Q, profileEdgeDensity, ρ, profileVertexDensity]; positivity, ?_⟩
    calc spinWeight s
        ≤ ∏ _x : Idx, B := by
          refine Finset.prod_le_prod₀ (fun x _ ↦ by
            dsimp only [Q, profileEdgeDensity, ρ, profileVertexDensity]; positivity) fun x _ ↦ ?_
          have hden : c₀ ^ 2 ≤ ρ (s x) *
              ρ (s ⟨x.1, (x.2.1, cycNext (Nat.succ_pos x.1.1) x.2.2)⟩) := by
            rw [sq]; exact mul_le_mul (hc_lb _) (hc_lb _) hc₀.le (hρ_pos _).le
          calc Q (s x) (s ⟨x.1, (x.2.1, cycNext (Nat.succ_pos x.1.1) x.2.2)⟩) /
                (ρ (s x) * ρ (s ⟨x.1, (x.2.1, cycNext (Nat.succ_pos x.1.1) x.2.2)⟩))
              ≤ 1 / c₀ ^ 2 := div_le_div₀ zero_le_one (hQ_le1 _ _) (sq_pos_of_pos hc₀) hden
            _ = (c₀ ^ 2)⁻¹ := one_div _
            _ ≤ B := le_max_right _ _
      _ = B ^ E_tot := by rw [Finset.prod_const, Finset.card_univ, hIdx_card]
  have hO_approx : ∀ O ∈ S_disj,
      |μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
          (regPairingToConfig g hg).containsSet (tupleEdges (proj O))} -
        (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ *
          spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2))| ≤
        (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ * (C_edge / (n : ℝ)) := by
    intro O hO
    have hO_inj : Function.Injective (fun x : Idx ↦ (O x.1 x.2.1).verts x.2.2) :=
      (hmem_S O).mp hO
    let eIdx : Fin E_tot ≃ Idx := (Fintype.equivFinOfCardEq hIdx_card).symm
    let h₁ : Fin E_tot → RegHalfEdge d n := fun r ↦
      ⟨(O (eIdx r).1 (eIdx r).2.1).verts (eIdx r).2.2,
        (O (eIdx r).1 (eIdx r).2.1).outPort (eIdx r).2.2⟩
    let h₂ : Fin E_tot → RegHalfEdge d n := fun r ↦
      ⟨(O (eIdx r).1 (eIdx r).2.1).verts (cycNext (Nat.succ_pos (eIdx r).1.1) (eIdx r).2.2),
        (O (eIdx r).1 (eIdx r).2.1).inPort (cycNext (Nat.succ_pos (eIdx r).1.1) (eIdx r).2.2)⟩
    have hinj_h : Function.Injective (Sum.elim h₁ h₂) := by
      intro a b hab
      rcases a with r₁ | r₁ <;> rcases b with r₂ | r₂ <;>
        simp only [Sum.elim_inl, Sum.elim_inr, h₁, h₂] at hab
      · have hv := hO_inj (congrArg Sigma.fst hab)
        exact congrArg Sum.inl (eIdx.injective hv)
      · exfalso
        have hv : eIdx r₁ =
            ⟨(eIdx r₂).1, ((eIdx r₂).2.1, cycNext (Nat.succ_pos (eIdx r₂).1.1) (eIdx r₂).2.2)⟩ :=
          hO_inj (congrArg Sigma.fst hab)
        have hport : (O (eIdx r₁).1 (eIdx r₁).2.1).outPort (eIdx r₁).2.2 =
            (O (eIdx r₂).1 (eIdx r₂).2.1).inPort
              (cycNext (Nat.succ_pos (eIdx r₂).1.1) (eIdx r₂).2.2) :=
          eq_of_heq (Sigma.mk.inj hab).2
        rw [hv] at hport
        exact (O (eIdx r₂).1 (eIdx r₂).2.1).port_ne _ hport.symm
      · exfalso
        have hv : ⟨(eIdx r₁).1,
              ((eIdx r₁).2.1, cycNext (Nat.succ_pos (eIdx r₁).1.1) (eIdx r₁).2.2)⟩ = eIdx r₂ :=
          hO_inj (congrArg Sigma.fst hab)
        have hport : (O (eIdx r₁).1 (eIdx r₁).2.1).inPort
              (cycNext (Nat.succ_pos (eIdx r₁).1.1) (eIdx r₁).2.2) =
            (O (eIdx r₂).1 (eIdx r₂).2.1).outPort (eIdx r₂).2.2 :=
          eq_of_heq (Sigma.mk.inj hab).2
        rw [← hv] at hport
        exact (O (eIdx r₁).1 (eIdx r₁).2.1).port_ne _ hport
      · have hv : (⟨(eIdx r₁).1,
              ((eIdx r₁).2.1, cycNext (Nat.succ_pos (eIdx r₁).1.1) (eIdx r₁).2.2)⟩ : Idx) =
            ⟨(eIdx r₂).1,
              ((eIdx r₂).2.1, cycNext (Nat.succ_pos (eIdx r₂).1.1) (eIdx r₂).2.2)⟩ :=
          hO_inj (congrArg Sigma.fst hab)
        have h1 : (eIdx r₁).1 = (eIdx r₂).1 := by simpa using congrArg Sigma.fst hv
        have heq_idx : eIdx r₁ = eIdx r₂ := by
          rcases h1_eq : eIdx r₁ with ⟨i₁, a₁, t₁⟩
          rcases h2_eq : eIdx r₂ with ⟨i₂, a₂, t₂⟩
          rw [h1_eq, h2_eq] at hv h1
          dsimp only at h1; subst h1
          have hpair := eq_of_heq (Sigma.mk.inj hv).2
          have ha : a₁ = a₂ := congrArg Prod.fst hpair
          have ht : t₁ = t₂ := by
            have := congrArg (cycPrev (Nat.succ_pos i₁.1)) (congrArg Prod.snd hpair)
            simpa only [cycPrev_cycNext] using this
          subst ha; subst ht; rfl
        exact congrArg Sum.inr (eIdx.injective heq_idx)
    have hiff_O : ∀ (g : RegPairing d n) (hg : SimpleGraph.IsPairing g),
        (regPairingToConfig g hg).containsSet (tupleEdges (proj O)) ↔
          ∀ r : Fin E_tot, g (h₁ r) = h₂ r := fun g hg ↦ by
      constructor
      · intro hcont r
        have hp : (O (eIdx r).1 (eIdx r).2.1).edge (Nat.succ_pos (eIdx r).1.1) (eIdx r).2.2 ∈
            tupleEdges (proj O) :=
          Finset.mem_biUnion.mpr ⟨(eIdx r).1, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨(eIdx r).2.1, Finset.mem_univ _,
              Finset.mem_image_of_mem _ (Finset.mem_univ (eIdx r).2.2)⟩⟩
        have hedge := hcont _ hp
        simp only [CycleSpec.edge, PerfectMatching.hasEdge_mk, regPairingToConfig] at hedge
        exact Sigma.ext (congrArg Prod.fst hedge) (heq_of_eq (congrArg Prod.snd hedge))
      · intro hgr p hp
        rcases Finset.mem_biUnion.mp hp with ⟨ℓ, _, hp⟩
        rcases Finset.mem_biUnion.mp hp with ⟨a, _, hp⟩
        rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
        have h1 := hgr (eIdx.symm ⟨ℓ, (a, t)⟩)
        dsimp only [h₁, h₂] at h1
        rw [Equiv.apply_symm_apply] at h1
        simp only [CycleSpec.edge, PerfectMatching.hasEdge_mk, regPairingToConfig]
        exact Prod.ext (congrArg Sigma.fst h1) (eq_of_heq (Sigma.mk.inj h1).2)
    have hprob_eq : μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
        (regPairingToConfig g hg).containsSet (tupleEdges (proj O))} =
        μ.real {g : RegPairing d n | ∀ r : Fin E_tot, g (h₁ r) = h₂ r} := by
      have hcard : (tupleEdges (proj O)).card = E_tot :=
        (disjointTuple_edges_card_and_matching (Finset.mem_filter.mp hO).2).2
      have hstep := cond_uniform_containsSet_prob_eq σ E (tupleEdges (proj O))
        (fun r ↦ h₁ (r.cast hcard)) (fun r ↦ h₂ (r.cast hcard))
        (fun g hg ↦ (hiff_O g hg).trans
          ⟨fun h r ↦ h _, fun h r ↦ by simpa using h (r.cast hcard.symm)⟩)
      refine hstep.trans ?_
      congr 1; ext g; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h r ↦ by simpa using h (r.cast hcard.symm), fun h r ↦ h _⟩
    rw [hprob_eq]
    have hprod_eq : ∏ r : Fin E_tot,
        ((E (σ (h₁ r).1) (σ (h₂ r).1) : ℝ) / ((d * n : ℕ) : ℝ)) /
          (((vertexSpinCount σ (σ (h₁ r).1) : ℝ) / (n : ℝ)) *
            ((vertexSpinCount σ (σ (h₂ r).1) : ℝ) / (n : ℝ))) =
        spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2)) :=
      Fintype.prod_equiv eIdx _ _ fun r ↦ by
        simp only [h₁, h₂, ρ, Q, profileVertexDensity, profileEdgeDensity, Nat.cast_mul]
    rw [← hprod_eq]
    exact hC_edge n σ E h₁ h₂ hn hfeas hinj_h (fun r ↦ ⟨hc_lb _, hc_lb _⟩)
  -- Step 4: Sum over `O ∈ S_disj` and compare with the unrestricted sum over `Idx → Fin n`.
  have hsum_O_diff :
      |(D : ℝ)⁻¹ * (∑ O ∈ S_disj,
          μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
            (regPairingToConfig g hg).containsSet (tupleEdges (proj O))}) -
        (D : ℝ)⁻¹ * (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ *
          ∑ O ∈ S_disj, spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2))| ≤
        lamProd * C_edge / (n : ℝ) := by
    rw [mul_assoc (D : ℝ)⁻¹, ← mul_sub, Finset.mul_sum S_disj,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hD_pos)]
    have hcard_S : (S_disj.card : ℝ) ≤ (n : ℝ) ^ E_tot * ((d : ℝ) * ((d : ℝ) - 1)) ^ E_tot := by
      have hcard_nat : S_disj.card = n.descFactorial E_tot * (d * (d - 1)) ^ E_tot := by
        rw [← Fintype.card_coe, Fintype.card_congr e_disj, Fintype.card_prod,
          Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, hIdx_card, hOffDiag_card]
      have hle_nat : S_disj.card ≤ n ^ E_tot * (d * (d - 1)) ^ E_tot :=
        hcard_nat ▸ Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n E_tot)
      have hcast : (S_disj.card : ℝ) ≤ ((n ^ E_tot * (d * (d - 1)) ^ E_tot : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      simpa [Nat.cast_sub hd] using hcast
    calc (D : ℝ)⁻¹ * |∑ O ∈ S_disj,
          (μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
            (regPairingToConfig g hg).containsSet (tupleEdges (proj O))} -
          (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ *
            spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2)))|
        ≤ (D : ℝ)⁻¹ * ∑ O ∈ S_disj,
            (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ * (C_edge / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hO_approx)) (by positivity)
      _ = (D : ℝ)⁻¹ * ((S_disj.card : ℝ) * ((((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ * (C_edge / (n : ℝ)))) :=
          by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ)⁻¹ * (((n : ℝ) ^ E_tot * ((d : ℝ) * ((d : ℝ) - 1)) ^ E_tot) *
            ((((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ * (C_edge / (n : ℝ)))) := by
          gcongr
      _ = lamProd * C_edge / (n : ℝ) := by
          rw [hlamProd_eq, Nat.cast_mul, mul_pow, mul_pow]
          field_simp [hd_pos.ne', hn_pos.ne', hD_pos.ne']
  -- Step 5: Factor out the ports `(Idx → OffDiag)` from the `S_disj` sum.
  have hS_lead : (D : ℝ)⁻¹ * (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ *
      ∑ O ∈ S_disj, spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2)) =
      lamProd * ((n : ℝ) ^ E_tot)⁻¹ * ∑ f : Idx ↪ Fin n, spinWeight (fun x ↦ σ (f x)) := by
    have hsum_e : ∑ O ∈ S_disj, spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2)) =
        (((d * (d - 1)) ^ E_tot : ℕ) : ℝ) * ∑ f : Idx ↪ Fin n, spinWeight (fun x ↦ σ (f x)) := by
      rw [← Finset.sum_coe_sort S_disj]
      rw [Fintype.sum_equiv e_disj _ (fun q ↦ spinWeight (fun x ↦ σ (q.1 x))) fun ⟨O, hO⟩ ↦ rfl]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hIdx_card, hOffDiag_card,
        nsmul_eq_mul]
    rw [hsum_e, hlamProd_eq]
    push_cast [Nat.cast_sub hd]
    rw [mul_pow, mul_pow]
    field_simp [hd_pos.ne', hn_pos.ne', hD_pos.ne']
  -- Step 6: Compare `∑ f : Idx ↪ Fin n` with `∑ f : Idx → Fin n`.
  have hinj_vs_all :
      |((n : ℝ) ^ E_tot)⁻¹ * (∑ f : Idx ↪ Fin n, spinWeight (fun x ↦ σ (f x))) -
        ((n : ℝ) ^ E_tot)⁻¹ * (∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x)))| ≤
        (E_tot : ℝ) ^ 2 * B ^ E_tot / (n : ℝ) := by
    have hsub_sum : (∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x))) -
        (∑ f : Idx ↪ Fin n, spinWeight (fun x ↦ σ (f x))) =
        ∑ f ∈ (Finset.univ : Finset (Idx → Fin n)).filter (fun f ↦ ¬ Function.Injective f),
          spinWeight (fun x ↦ σ (f x)) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Idx → Fin n))
        Function.Injective (fun f ↦ spinWeight (fun x ↦ σ (f x)))).symm
      have hinj_eq : ∑ f ∈ (Finset.univ : Finset (Idx → Fin n)).filter Function.Injective,
            spinWeight (fun x ↦ σ (f x)) =
          ∑ f : Idx ↪ Fin n, spinWeight (fun x ↦ σ (f x)) := by
        rw [← Finset.sum_coe_sort]
        let eEmb : {f : Idx → Fin n // f ∈ Finset.univ.filter Function.Injective} ≃
            (Idx ↪ Fin n) :=
          { toFun := fun f ↦ ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
            invFun := fun f ↦ ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact Fintype.sum_equiv eEmb _ _ fun _ ↦ rfl
      linarith
    have hcard_noninj :
        (((Finset.univ : Finset (Idx → Fin n)).filter (fun f ↦ ¬ Function.Injective f)).card : ℝ) =
        (n : ℝ) ^ E_tot - (n.descFactorial E_tot : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Idx → Fin n))) Function.Injective
      have hall : (Finset.univ : Finset (Idx → Fin n)).card = n ^ E_tot := by
        simp [hIdx_card]
      have hinj_c : ((Finset.univ : Finset (Idx → Fin n)).filter Function.Injective).card =
          n.descFactorial E_tot := by
        rw [← Fintype.card_coe]
        let eEmb : {f : Idx → Fin n // f ∈ Finset.univ.filter Function.Injective} ≃
            (Idx ↪ Fin n) :=
          { toFun := fun f ↦ ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
            invFun := fun f ↦ ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr eEmb, Fintype.card_embedding_eq, Fintype.card_fin, hIdx_card]
      have hcast : ((n.descFactorial E_tot : ℕ) : ℝ) +
          (((Finset.univ : Finset (Idx → Fin n)).filter
            (fun f ↦ ¬ Function.Injective f)).card : ℝ) = ((n ^ E_tot : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n.descFactorial E_tot +
          ((Finset.univ : Finset (Idx → Fin n)).filter
            (fun f ↦ ¬ Function.Injective f)).card = n ^ E_tot)
      push_cast at hcast; linarith
    have hnonneg : 0 ≤ ∑ f ∈ (Finset.univ : Finset (Idx → Fin n)).filter
        (fun f ↦ ¬ Function.Injective f), spinWeight (fun x ↦ σ (f x)) :=
      Finset.sum_nonneg fun f _ ↦ (hspinWeight_bounds _).1
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm, hsub_sum,
      abs_of_nonneg hnonneg]
    calc ((n : ℝ) ^ E_tot)⁻¹ *
          ∑ f ∈ (Finset.univ : Finset (Idx → Fin n)).filter (fun f ↦ ¬ Function.Injective f),
            spinWeight (fun x ↦ σ (f x))
        ≤ ((n : ℝ) ^ E_tot)⁻¹ *
          ∑ _f ∈ (Finset.univ : Finset (Idx → Fin n)).filter (fun f ↦ ¬ Function.Injective f),
            B ^ E_tot :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ (hspinWeight_bounds _).2)
            (by positivity)
      _ = ((n : ℝ) ^ E_tot)⁻¹ * (((n : ℝ) ^ E_tot - (n.descFactorial E_tot : ℝ)) * B ^ E_tot) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_noninj]
      _ ≤ ((n : ℝ) ^ E_tot)⁻¹ * (((E_tot : ℝ) ^ 2 * (n : ℝ) ^ (E_tot - 1)) * B ^ E_tot) := by
          gcongr; exact nat_pow_sub_descFactorial_le hn hE_pos
      _ = (E_tot : ℝ) ^ 2 * B ^ E_tot / (n : ℝ) := by
          have hpow : (n : ℝ) ^ E_tot = (n : ℝ) ^ (E_tot - 1) * (n : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hE_pos]
          rw [hpow]; field_simp [hn_pos.ne']
  -- Step 7: Exact evaluation of the unrestricted sum over `Idx → Fin n` as the product of traces.
  have hall_eval : lamProd * ((n : ℝ) ^ E_tot)⁻¹ *
      (∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x))) =
      ∏ ℓ : Fin L, (cyclePoissonMean d (ℓ.1 + 1) *
        Matrix.trace ((profileTransMat ρ Q) ^ (ℓ.1 + 1))) ^ (j ℓ) := by
    have hfib : ∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x)) =
        ∑ s : Idx → Fin m, (∏ x : Idx, (vertexSpinCount σ (s x) : ℝ)) * spinWeight s := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Idx → Fin n ↦ fun x : Idx ↦ σ (f x))
        (t := (Finset.univ : Finset (Idx → Fin m))) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcongr : ∑ f ∈ Finset.univ.filter (fun f : Idx → Fin n ↦ (fun x ↦ σ (f x)) = s),
            spinWeight (fun x ↦ σ (f x)) =
          ∑ _f ∈ Finset.univ.filter (fun f : Idx → Fin n ↦ (fun x ↦ σ (f x)) = s),
            spinWeight s :=
        Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_f : (Finset.univ.filter (fun f : Idx → Fin n ↦ (fun x ↦ σ (f x)) = s)).card =
          ∏ x : Idx, vertexSpinCount σ (s x) := by
        have heq : Finset.univ.filter (fun f : Idx → Fin n ↦ (fun x ↦ σ (f x)) = s) =
            Fintype.piFinset fun x : Idx ↦ Finset.univ.filter fun v : Fin n ↦ σ v = s x := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
        rw [heq, Fintype.card_piFinset]; rfl
      exact_mod_cast hcard_f
    have hinner : ((n : ℝ) ^ E_tot)⁻¹ * ∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x)) =
        ∏ ℓ : Fin L, (Matrix.trace ((profileTransMat ρ Q) ^ (ℓ.1 + 1))) ^ (j ℓ) := by
      rw [hfib, Finset.mul_sum]
      have hterm_s : ∀ s : Idx → Fin m,
          ((n : ℝ) ^ E_tot)⁻¹ * ((∏ x : Idx, (vertexSpinCount σ (s x) : ℝ)) * spinWeight s) =
            ∏ ℓ : Fin L, ∏ a : Fin (j ℓ), ∏ t : Fin (ℓ.1 + 1),
              profileTransMat ρ Q (s ⟨ℓ, (a, t)⟩)
                (s ⟨ℓ, (a, cycNext (Nat.succ_pos ℓ.1) t)⟩) := fun s ↦ by
        have hρ_prod : ((n : ℝ) ^ E_tot)⁻¹ * (∏ x : Idx, (vertexSpinCount σ (s x) : ℝ)) =
            ∏ x : Idx, ρ (s x) := by
          have h1 : (∏ x : Idx, (vertexSpinCount σ (s x) : ℝ)) =
              (n : ℝ) ^ E_tot * ∏ x : Idx, ρ (s x) := by
            calc ∏ x : Idx, (vertexSpinCount σ (s x) : ℝ)
                = ∏ x : Idx, ((n : ℝ) * ρ (s x)) :=
                    Finset.prod_congr rfl fun x _ ↦ by
                      simp only [ρ, profileVertexDensity]; field_simp [hn_pos.ne']
              _ = (n : ℝ) ^ E_tot * ∏ x : Idx, ρ (s x) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hIdx_card]
          rw [h1, inv_mul_cancel_left₀ (pow_ne_zero _ hn_pos.ne')]
        rw [← mul_assoc, hρ_prod]
        dsimp only [spinWeight]
        rw [← Finset.prod_mul_distrib]
        change (∏ x : (Σ ℓ : Fin L, Fin (j ℓ) × Fin (ℓ.1 + 1)),
          ρ (s x) * (Q (s x) (s ⟨x.1, (x.2.1, cycNext (Nat.succ_pos x.1.1) x.2.2)⟩) /
            (ρ (s x) * ρ (s ⟨x.1, (x.2.1, cycNext (Nat.succ_pos x.1.1) x.2.2)⟩)))) = _
        rw [Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        let hcyc_equiv : Fin (ℓ.1 + 1) ≃ Fin (ℓ.1 + 1) :=
          ⟨cycNext (Nat.succ_pos ℓ.1), cycPrev (Nat.succ_pos ℓ.1),
            cycPrev_cycNext (Nat.succ_pos ℓ.1), cycNext_cycPrev (Nat.succ_pos ℓ.1)⟩
        have hshift : ∏ t : Fin (ℓ.1 + 1), ρ (s ⟨ℓ, (a, t)⟩) =
            ∏ t : Fin (ℓ.1 + 1), ρ (s ⟨ℓ, (a, cycNext (Nat.succ_pos ℓ.1) t)⟩) :=
          (Fintype.prod_equiv hcyc_equiv
            (fun t ↦ ρ (s ⟨ℓ, (a, cycNext (Nat.succ_pos ℓ.1) t)⟩))
            (fun t ↦ ρ (s ⟨ℓ, (a, t)⟩)) fun _ ↦ rfl).symm
        rw [hshift, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp only [profileTransMat, Matrix.of_apply]
        have hne1 := (hρ_pos (s ⟨ℓ, (a, t)⟩)).ne'
        have hne2 := (hρ_pos (s ⟨ℓ, (a, cycNext (Nat.succ_pos ℓ.1) t)⟩)).ne'
        field_simp [hne1, hne2]
      simp_rw [hterm_s]
      let eFun : (Idx → Fin m) ≃ (∀ ℓ : Fin L, Fin (j ℓ) → Fin (ℓ.1 + 1) → Fin m) :=
        { toFun := fun s ℓ a t ↦ s ⟨ℓ, (a, t)⟩
          invFun := fun g x ↦ g x.1 x.2.1 x.2.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let Fℓ : ∀ ℓ : Fin L, (Fin (j ℓ) → Fin (ℓ.1 + 1) → Fin m) → ℝ := fun ℓ g ↦
        ∏ a : Fin (j ℓ), ∏ t : Fin (ℓ.1 + 1),
          profileTransMat ρ Q (g a t) (g a (cycNext (Nat.succ_pos ℓ.1) t))
      refine (Fintype.sum_equiv eFun _ (fun g ↦ ∏ ℓ : Fin L, Fℓ ℓ (g ℓ))
        (fun _ ↦ rfl)).trans ?_
      rw [← Fintype.prod_sum Fℓ]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      let Fa : Fin (j ℓ) → (Fin (ℓ.1 + 1) → Fin m) → ℝ := fun _ c ↦
        ∏ t : Fin (ℓ.1 + 1), profileTransMat ρ Q (c t) (c (cycNext (Nat.succ_pos ℓ.1) t))
      change ∑ g : Fin (j ℓ) → Fin (ℓ.1 + 1) → Fin m, ∏ a : Fin (j ℓ), Fa a (g a) = _
      rw [← Fintype.prod_sum Fa]
      simp_rw [Fa, ← trace_pow_eq_sum_cycNext (Nat.succ_pos ℓ.1) (profileTransMat ρ Q)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_assoc, hinner]
    simp only [lamProd, ← Finset.prod_mul_distrib, ← mul_pow]
  -- Step 8: Combine the two triangle-inequality bounds.
  rw [hfiber_sum, ← hall_eval]
  have hstep2 :
      |(D : ℝ)⁻¹ * (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ *
          (∑ O ∈ S_disj, spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2))) -
        lamProd * ((n : ℝ) ^ E_tot)⁻¹ *
          (∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x)))| ≤
        lamProd * ((E_tot : ℝ) ^ 2 * B ^ E_tot / (n : ℝ)) := by
    rw [hS_lead, mul_assoc lamProd, mul_assoc lamProd, ← mul_sub, abs_mul,
      abs_of_nonneg hlamProd_nn]
    exact mul_le_mul_of_nonneg_left hinj_vs_all hlamProd_nn
  calc |(D : ℝ)⁻¹ * (∑ O ∈ S_disj,
          μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
            (regPairingToConfig g hg).containsSet (tupleEdges (proj O))}) -
        lamProd * ((n : ℝ) ^ E_tot)⁻¹ *
          (∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x)))|
      ≤ |(D : ℝ)⁻¹ * (∑ O ∈ S_disj,
            μ.real {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
              (regPairingToConfig g hg).containsSet (tupleEdges (proj O))}) -
          (D : ℝ)⁻¹ * (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ *
            (∑ O ∈ S_disj, spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2)))| +
        |(D : ℝ)⁻¹ * (((d * n : ℕ) : ℝ) ^ E_tot)⁻¹ *
            (∑ O ∈ S_disj, spinWeight (fun x : Idx ↦ σ ((O x.1 x.2.1).verts x.2.2))) -
          lamProd * ((n : ℝ) ^ E_tot)⁻¹ *
            (∑ f : Idx → Fin n, spinWeight (fun x ↦ σ (f x)))| :=
        abs_sub_le _ _ _
    _ ≤ lamProd * C_edge / (n : ℝ) + lamProd * ((E_tot : ℝ) ^ 2 * B ^ E_tot / (n : ℝ)) :=
        add_le_add hsum_O_diff hstep2
    _ = K / (n : ℝ) := by dsimp only [K]; ring

/-- **Conditional Profile Short-Cycle Factorial Moment Asymptotic (Appendix D.3, Lemma 5.5(3))**:
for fixed `d ≥ 1`, `m`, `L`, `j : Fin L → ℕ`, and `c₀ > 0`, there exists `C ≥ 0` such that
uniformly over all `n ≥ 1`, spin assignments `σ : Fin n → Fin m`, and feasible edge-count matrices
`E` whose vertex densities satisfy `ρ_a ≥ c₀` for all `a`,
`|𝔼[C_{L,n} | σ, E] - ∏_{ℓ=1}^L (λ_ℓ tr(K_{ρ, Q}^ℓ))^{j_ℓ}| ≤ C / n`. -/
theorem cond_shortCycleFallProd_expect_approx {d m L : ℕ} (hd : 1 ≤ d) (j : Fin L → ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (σ : Fin n → Fin m) (E : Fin m → Fin m → ℕ),
        1 ≤ n →
        IsFeasibleProfile n d m (vertexSpinCount σ) E →
        (∀ a : Fin m, c₀ ≤ (vertexSpinCount σ a : ℝ) / (n : ℝ)) →
        |(∫ g, (shortCycleFallProd d n L j g : ℝ) ∂(ProbabilityTheory.cond (cmMeasure d n)
            {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E})) -
          ∏ ℓ : Fin L, (cyclePoissonMean d (ℓ.1 + 1) *
            Matrix.trace ((profileTransMat (profileVertexDensity n m (vertexSpinCount σ))
              (profileEdgeDensity n d m E)) ^ (ℓ.1 + 1))) ^ (j ℓ)| ≤ C / (n : ℝ) := by
  by_cases hE0 : totalEdges j = 0
  · refine ⟨0, le_rfl, fun n σ E hn hfeas _ ↦ ?_⟩
    have hj0 : ∀ ℓ : Fin L, j ℓ = 0 := fun ℓ ↦ by
      have hle : (ℓ.1 + 1) * j ℓ ≤ totalEdges j :=
        Finset.single_le_sum (f := fun i : Fin L ↦ (i.1 + 1) * j i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)
      rw [hE0] at hle
      exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_left (Nat.succ_ne_zero ℓ.1)
    have hfall1 : ∀ g : RegPairing d n, (shortCycleFallProd d n L j g : ℝ) = 1 := fun g ↦ by
      simp [shortCycleFallProd, hj0]
    have hprod1 : ∏ ℓ : Fin L, (cyclePoissonMean d (ℓ.1 + 1) *
        Matrix.trace ((profileTransMat (profileVertexDensity n m (vertexSpinCount σ))
          (profileEdgeDensity n d m E)) ^ (ℓ.1 + 1))) ^ (j ℓ) = 1 := by
      simp [hj0]
    rw [cond_configPairingMeasure_profile_eq_uniformOn, Finset.integral_uniformOn_finset,
      hprod1]
    simp_rw [hfall1, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    have hpos : (0 : ℝ) < (#(compatiblePairings d σ E) : ℝ) := by
      have hmul := card_compatiblePairings_mul d σ E hfeas
      have hprod_pos : 0 < (∏ x : Fin m, (d * vertexSpinCount σ x)!) :=
        Finset.prod_pos fun x _ ↦ Nat.factorial_pos _
      have hne : #(compatiblePairings d σ E) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hmul; omega
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [inv_mul_cancel₀ hpos.ne', sub_self, abs_zero, zero_div]
  · have hE_pos : 1 ≤ totalEdges j := Nat.pos_of_ne_zero hE0
    obtain ⟨K₁, hK₁_nn, hK₁⟩ := cond_disjointTuples_sum_approx (d := d) (m := m) hd j hE_pos hc₀
    obtain ⟨K₂, hK₂_nn, hK₂⟩ := cond_overlapTuples_sum_le_div_n (d := d) (m := m) hd j hc₀
    refine ⟨K₁ + K₂, add_nonneg hK₁_nn hK₂_nn, fun n σ E hn hfeas hc_lb ↦ ?_⟩
    rw [cond_shortCycleFallProd_eq_sum_validTuples σ E j,
      show ∑ T ∈ validTuples d n L j,
          (ProbabilityTheory.cond (cmMeasure d n)
            {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}).real
            {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
              (regPairingToConfig g hg).containsSet (tupleEdges T)} =
        (∑ T ∈ disjointTuples d n L j,
          (ProbabilityTheory.cond (cmMeasure d n)
            {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}).real
            {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
              (regPairingToConfig g hg).containsSet (tupleEdges T)}) +
        (∑ T ∈ overlapTuples d n L j,
          (ProbabilityTheory.cond (cmMeasure d n)
            {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}).real
            {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
              (regPairingToConfig g hg).containsSet (tupleEdges T)}) from
        (Finset.sum_filter_add_sum_filter_not (validTuples d n L j) IsVertexDisjoint _).symm]
    have hov_nn : 0 ≤ ∑ T ∈ overlapTuples d n L j,
        (ProbabilityTheory.cond (cmMeasure d n)
          {g : RegPairing d n | halfEdgeEdgeCount (fun h ↦ σ h.1) g = E}).real
          {g : RegPairing d n | ∃ hg : SimpleGraph.IsPairing g,
            (regPairingToConfig g hg).containsSet (tupleEdges T)} :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    calc |(∑ T ∈ disjointTuples d n L j, _) + (∑ T ∈ overlapTuples d n L j, _) - _|
        = |((∑ T ∈ disjointTuples d n L j, _) - _) + (∑ T ∈ overlapTuples d n L j, _)| := by
          ring_nf
      _ ≤ |(∑ T ∈ disjointTuples d n L j, _) - _| + |∑ T ∈ overlapTuples d n L j, _| :=
          abs_add_le _ _
      _ ≤ K₁ / (n : ℝ) + K₂ / (n : ℝ) :=
          add_le_add (hK₁ n σ E hn hfeas hc_lb)
            (by rw [abs_of_nonneg hov_nn]; exact hK₂ n σ E hn hfeas hc_lb)
      _ = (K₁ + K₂) / (n : ℝ) := (add_div _ _ _).symm

end Papers.arxiv_2610_40510
