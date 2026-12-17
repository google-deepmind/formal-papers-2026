module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinning
public import Papers.arxiv_2610_40510.RevealedEntropyOverlap

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Partial-Pairing Edge Coupling, Cavity Observables, and Mask-Fiber Identities (Appendix E.3)

Combinatorial and algebraic foundations for Step 2 of Appendix E.3 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. Unmatched half-edges (`unmatchedHalfEdges`), injective `k`-tuples (`injTuples`,
   `unmatchedTuples`), without-replacement vs i.i.d. averaging (`abs_inj_tuples_avg_sub_iid_le`),
   edge insertion (`insertEdge`), and exact constant-fiber coupling from `CM_{n,d,j}` to
   `CM_{n,d,j+1}` (`card_partialPairingFinset_succ`, `cmPartialMeasure_succ_avg`).
2. Cavity free-energy and increment observables (`gFreeEnergy`, `edgeCondMean`, `edgeIncTerm`,
   `vertexWeight`, `vertexCondMeanRev`, `vertexCondMeanUnrev`, `vertexIncTerm`), uniform bounds
   (`abs_edgeIncTerm_le`, `abs_vertexIncTerm_le`, `abs_gFreeEnergy_le`), exact unmatched spin
   marginal comparison (`unmatched_spin_marginal_l1_le`), finite weighted Cauchy–Schwarz
   (`plantedPartial_cov_le_of_sq_bound`), and exact mask-fiber `𝔼[Ψ log x] = 𝔼[x log x]`
   identities (`edge_mask_fiber_log_eq`, `vertex_mask_fiber_log_rev_eq`,
   `vertex_mask_fiber_log_unrev_eq`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Unmatched Half-Edges, Without-Replacement Tuples, and Edge Insertion -/

section UnmatchedTuplesAndEdgeInsertion

/-- Unmatched half-edges `{x | g x = x}` of a partial pairing `g`. -/
@[expose] def unmatchedHalfEdges {d n : ℕ} (g : RegPairing d n) : Finset (RegHalfEdge d n) :=
  Finset.univ.filter fun x : RegHalfEdge d n => g x = x

@[simp]
theorem mem_unmatchedHalfEdges {d n : ℕ} {g : RegPairing d n} {x : RegHalfEdge d n} :
    x ∈ unmatchedHalfEdges g ↔ g x = x := by
  simp [unmatchedHalfEdges]

/-- A `j`-edge partial pairing on `d * n` half-edges has `d * n - 2 * j` unmatched half-edges. -/
theorem card_unmatchedHalfEdges {d n j : ℕ} {g : RegPairing d n}
    (hg : IsPartialPairingJ g j) :
    #(unmatchedHalfEdges g) = d * n - 2 * j := by
  have hcard_tot : Fintype.card (RegHalfEdge d n) = d * n := by
    simp [RegHalfEdge, mul_comm]
  have hsum : #(Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x) +
      #(Finset.univ.filter fun x : RegHalfEdge d n => g x = x) = d * n := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    have hunion : (Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x) ∪
        (Finset.univ.filter fun x : RegHalfEdge d n => g x = x) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (ne_or_eq (g x) x)
    rw [hunion, Finset.card_univ, hcard_tot]
  have h2 := hg.2
  change #(Finset.univ.filter fun x : RegHalfEdge d n => g x = x) = d * n - 2 * j
  omega

/-- Ordered injective `k`-tuples of distinct elements of a finite set `S`. -/
@[expose] def injTuples {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (k : ℕ) :
    Finset (Fin k → α) :=
  Finset.univ.filter fun e : Fin k → α => (∀ i, e i ∈ S) ∧ Function.Injective e

@[simp]
theorem mem_injTuples {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α} {k : ℕ}
    {e : Fin k → α} :
    e ∈ injTuples S k ↔ (∀ i, e i ∈ S) ∧ Function.Injective e := by
  simp [injTuples]

/-- Number of ordered injective `k`-tuples in `S` equals `(#S).descFactorial k`. -/
theorem card_injTuples {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (k : ℕ) :
    #(injTuples S k) = Nat.descFactorial #S k := by
  induction k with
  | zero =>
    have huniv : injTuples S 0 = Finset.univ := by
      ext e; simp [injTuples, Function.Injective]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      Nat.descFactorial_zero]
  | succ k ih =>
    let proj : (Fin (k + 1) → α) → (Fin k → α) := fun e i => e i.castSucc
    have hmaps : ∀ e ∈ injTuples S (k + 1), proj e ∈ injTuples S k := fun e he => by
      rcases mem_injTuples.mp he with ⟨hmem, hinj⟩
      exact mem_injTuples.mpr ⟨fun i => hmem i.castSucc,
        fun i₁ i₂ h => Fin.castSucc_injective k (hinj h)⟩
    have hfib : ∀ e₀ ∈ injTuples S k,
        #((injTuples S (k + 1)).filter fun e => proj e = e₀) = #S - k := fun e₀ he₀ => by
      rcases mem_injTuples.mp he₀ with ⟨hmem₀, hinj₀⟩
      have hbij : #((injTuples S (k + 1)).filter fun e => proj e = e₀) =
          #(S \ Finset.univ.image e₀) :=
        Finset.card_bij (fun e _ => e (Fin.last k))
          (fun e he => by
            rcases Finset.mem_filter.mp he with ⟨he', hproj⟩
            rcases mem_injTuples.mp he' with ⟨hmem, hinj⟩
            refine Finset.mem_sdiff.mpr ⟨hmem (Fin.last k), ?_⟩
            intro him
            rcases Finset.mem_image.mp him with ⟨i, _, hi⟩
            have h1 : e i.castSucc = e (Fin.last k) := by
              have := congrFun hproj i; dsimp only [proj] at this; exact this.trans hi
            exact (Fin.castSucc_lt_last i).ne (hinj h1))
          (fun e₁ he₁ e₂ he₂ hlast => by
            have hp1 := (Finset.mem_filter.mp he₁).2
            have hp2 := (Finset.mem_filter.mp he₂).2
            funext i
            refine Fin.lastCases hlast (fun j => ?_) i
            exact (congrFun hp1 j).trans (congrFun hp2 j).symm)
          (fun x hx => by
            rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
            let e : Fin (k + 1) → α := Fin.snoc e₀ x
            have he_mem : e ∈ injTuples S (k + 1) := by
              refine mem_injTuples.mpr ⟨fun i => ?_, fun i₁ i₂ h => ?_⟩
              · refine Fin.lastCases ?_ (fun j => ?_) i
                · simpa [e] using hxS
                · simpa [e] using hmem₀ j
              · revert h
                refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;>
                  refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
                · intro _; rfl
                · intro h'; simp only [e, Fin.snoc_last, Fin.snoc_castSucc] at h'
                  exact absurd (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, h'.symm⟩) hxnot
                · intro h'; simp only [e, Fin.snoc_last, Fin.snoc_castSucc] at h'
                  exact absurd (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, h'⟩) hxnot
                · intro h'; simp only [e, Fin.snoc_castSucc] at h'
                  exact congrArg Fin.castSucc (hinj₀ h')
            have he_proj : proj e = e₀ := by
              funext j; simp [proj, e]
            exact ⟨e, Finset.mem_filter.mpr ⟨he_mem, he_proj⟩, by simp [e]⟩)
      have him_sub : Finset.univ.image e₀ ⊆ S := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hmem₀ i
      rw [hbij, Finset.card_sdiff_of_subset him_sub,
        Finset.card_image_of_injective _ hinj₀, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul, ih, mul_comm, Nat.descFactorial_succ]

/-- Ordered injective `k`-tuples of distinct unmatched half-edges of `g`. -/
@[expose] def unmatchedTuples {d n : ℕ} (g : RegPairing d n) (k : ℕ) :
    Finset (Fin k → RegHalfEdge d n) :=
  injTuples (unmatchedHalfEdges g) k

@[simp]
theorem mem_unmatchedTuples {d n : ℕ} {g : RegPairing d n} {k : ℕ}
    {e : Fin k → RegHalfEdge d n} :
    e ∈ unmatchedTuples g k ↔ (∀ i, g (e i) = e i) ∧ Function.Injective e := by
  simp [unmatchedTuples]

theorem card_unmatchedTuples {d n : ℕ} (g : RegPairing d n) (k : ℕ) :
    #(unmatchedTuples g k) = Nat.descFactorial #(unmatchedHalfEdges g) k :=
  card_injTuples (unmatchedHalfEdges g) k

private lemma one_sub_descFactorial_div_pow_le {U k : ℕ} (hU : 0 < U) (hk : k ≤ U) :
    1 - (Nat.descFactorial U k : ℝ) / (U : ℝ) ^ k ≤ (k : ℝ) ^ 2 / (U : ℝ) := by
  have hUR : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  induction k with
  | zero => simp
  | succ k ih =>
    have hkU : k ≤ U := by omega
    have hih := ih hkU
    have hdesc_le : (Nat.descFactorial U k : ℝ) / (U : ℝ) ^ k ≤ 1 := by
      rw [div_le_one (pow_pos hUR k)]
      have hnat : ∀ m : ℕ, Nat.descFactorial U m ≤ U ^ m := fun m => by
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [Nat.descFactorial_succ, pow_succ']
          exact Nat.mul_le_mul (Nat.sub_le U r) ihr
      exact_mod_cast hnat k
    have hdesc_nn : 0 ≤ (Nat.descFactorial U k : ℝ) / (U : ℝ) ^ k := by positivity
    have hratio : (Nat.descFactorial U (k + 1) : ℝ) / (U : ℝ) ^ (k + 1) =
        (1 - (k : ℝ) / (U : ℝ)) * ((Nat.descFactorial U k : ℝ) / (U : ℝ) ^ k) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkU, pow_succ']
      field_simp [hUR.ne']
    have hstep : 1 - (Nat.descFactorial U (k + 1) : ℝ) / (U : ℝ) ^ (k + 1) ≤
        (1 - (Nat.descFactorial U k : ℝ) / (U : ℝ) ^ k) + (k : ℝ) / (U : ℝ) := by
      rw [hratio]
      have hk_nn : 0 ≤ (k : ℝ) / (U : ℝ) := by positivity
      nlinarith
    have hquad : (k : ℝ) ^ 2 / (U : ℝ) + (k : ℝ) / (U : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (U : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hUR.le
      push_cast; nlinarith
    linarith

/-- **Universal without-replacement vs i.i.d. averaging bound**: for any bounded function `F`
on `k`-tuples from `S` (`|F| ≤ B`, `0 < #S`, `k ≤ #S`), averaging over injective `k`-tuples
differs from averaging over all `k`-tuples in `S` by at most `2 B k² / #S`. -/
theorem abs_inj_tuples_avg_sub_iid_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : ℕ) (hS : 0 < #S) (hk : k ≤ #S)
    {F : (Fin k → α) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ e : Fin k → α, (∀ i, e i ∈ S) → |F e| ≤ B) :
    let All := Finset.univ.filter fun e : Fin k → α => ∀ i, e i ∈ S
    |(#(injTuples S k) : ℝ)⁻¹ * ∑ e ∈ injTuples S k, F e -
      ((#S : ℝ) ^ k)⁻¹ * ∑ e ∈ All, F e| ≤ 2 * B * ((k : ℝ) ^ 2 / (#S : ℝ)) := by
  intro All
  have hsub : injTuples S k ⊆ All := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_injTuples.mp he).1⟩
  have hcard_all : #All = (#S) ^ k := by
    have hbij : #All = Fintype.card (Fin k → {x : α // x ∈ S}) :=
      Finset.card_bij (fun e he i => ⟨e i, (Finset.mem_filter.mp he).2 i⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun e₁ _ e₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
        (fun f _ => ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (f i).2⟩,
          funext fun _ => Subtype.ext rfl⟩)
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hA_eq : #(injTuples S k) = Nat.descFactorial #S k := card_injTuples S k
  have hA_pos : (0 : ℝ) < (#(injTuples S k) : ℝ) := by
    rw [hA_eq]; exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
  have hN_pos : (0 : ℝ) < (#S : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hS) k
  have hA_le_N : (#(injTuples S k) : ℝ) ≤ (#S : ℝ) ^ k := by
    rw [← Nat.cast_pow, ← hcard_all]; exact_mod_cast Finset.card_le_card hsub
  have hsplit : ∑ e ∈ All, F e = (∑ e ∈ injTuples S k, F e) + ∑ e ∈ All \ injTuples S k, F e := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hdiff : (#(injTuples S k) : ℝ)⁻¹ * ∑ e ∈ injTuples S k, F e -
      ((#S : ℝ) ^ k)⁻¹ * ∑ e ∈ All, F e =
      ((#(injTuples S k) : ℝ)⁻¹ - ((#S : ℝ) ^ k)⁻¹) * ∑ e ∈ injTuples S k, F e -
        ((#S : ℝ) ^ k)⁻¹ * ∑ e ∈ All \ injTuples S k, F e := by
    rw [hsplit]; ring
  rw [hdiff]
  have h1_nn : 0 ≤ (#(injTuples S k) : ℝ)⁻¹ - ((#S : ℝ) ^ k)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hA_pos hA_le_N)
  have hb1 : |∑ e ∈ injTuples S k, F e| ≤ (#(injTuples S k) : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e he =>
      hF e (mem_injTuples.mp he).1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hb2 : |∑ e ∈ All \ injTuples S k, F e| ≤ ((#S : ℝ) ^ k - (#(injTuples S k) : ℝ)) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e he =>
      hF e (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
          Nat.cast_sub (Finset.card_le_card hsub), hcard_all, Nat.cast_pow]))
  have htri : |((#(injTuples S k) : ℝ)⁻¹ - ((#S : ℝ) ^ k)⁻¹) * ∑ e ∈ injTuples S k, F e -
      ((#S : ℝ) ^ k)⁻¹ * ∑ e ∈ All \ injTuples S k, F e| ≤
      2 * B * (1 - (#(injTuples S k) : ℝ) / (#S : ℝ) ^ k) := by
    calc |((#(injTuples S k) : ℝ)⁻¹ - ((#S : ℝ) ^ k)⁻¹) * ∑ e ∈ injTuples S k, F e -
            ((#S : ℝ) ^ k)⁻¹ * ∑ e ∈ All \ injTuples S k, F e|
        ≤ |((#(injTuples S k) : ℝ)⁻¹ - ((#S : ℝ) ^ k)⁻¹) * ∑ e ∈ injTuples S k, F e| +
          |((#S : ℝ) ^ k)⁻¹ * ∑ e ∈ All \ injTuples S k, F e| := abs_sub _ _
      _ = ((#(injTuples S k) : ℝ)⁻¹ - ((#S : ℝ) ^ k)⁻¹) * |∑ e ∈ injTuples S k, F e| +
          ((#S : ℝ) ^ k)⁻¹ * |∑ e ∈ All \ injTuples S k, F e| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1_nn, abs_of_pos (inv_pos.mpr hN_pos)]
      _ ≤ ((#(injTuples S k) : ℝ)⁻¹ - ((#S : ℝ) ^ k)⁻¹) * ((#(injTuples S k) : ℝ) * B) +
          ((#S : ℝ) ^ k)⁻¹ * (((#S : ℝ) ^ k - (#(injTuples S k) : ℝ)) * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 h1_nn)
            (mul_le_mul_of_nonneg_left hb2 (inv_pos.mpr hN_pos).le)
      _ = 2 * B * (1 - (#(injTuples S k) : ℝ) / (#S : ℝ) ^ k) := by
          field_simp [hA_pos.ne', hN_pos.ne']; ring
  refine htri.trans ?_
  rw [hA_eq]
  exact mul_le_mul_of_nonneg_left (one_sub_descFactorial_div_pow_le hS hk) (by positivity)

/-- Insert one new paired edge between two unmatched half-edges `x, y` of `g`. -/
@[expose] def insertEdge {d n : ℕ} (g : RegPairing d n) (x y : RegHalfEdge d n) :
    RegPairing d n :=
  Equiv.swap x y * g

theorem insertEdge_apply_left {d n : ℕ} {g : RegPairing d n} {x y : RegHalfEdge d n}
    (hx : g x = x) : insertEdge g x y x = y := by
  simp [insertEdge, Equiv.Perm.mul_apply, hx]

theorem insertEdge_apply_right {d n : ℕ} {g : RegPairing d n} {x y : RegHalfEdge d n}
    (hy : g y = y) : insertEdge g x y y = x := by
  simp [insertEdge, Equiv.Perm.mul_apply, hy]

theorem insertEdge_apply_of_ne {d n : ℕ} {g : RegPairing d n} (hg : IsPartialPairing g)
    {x y z : RegHalfEdge d n} (hx : g x = x) (hy : g y = y) (hzx : z ≠ x) (hzy : z ≠ y) :
    insertEdge g x y z = g z := by
  have hgx : g z ≠ x := fun h => hzx (by simpa [hg z, hx] using congrArg g h)
  have hgy : g z ≠ y := fun h => hzy (by simpa [hg z, hy] using congrArg g h)
  simp [insertEdge, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hgx hgy]

/-- Inserting an edge between two distinct unmatched half-edges turns a `j`-edge partial pairing
into a `(j + 1)`-edge partial pairing. -/
theorem isPartialPairingJ_insertEdge {d n j : ℕ} {g : RegPairing d n}
    (hg : IsPartialPairingJ g j) {x y : RegHalfEdge d n}
    (hx : g x = x) (hy : g y = y) (hxy : x ≠ y) :
    IsPartialPairingJ (insertEdge g x y) (j + 1) := by
  have hinv : IsPartialPairing (insertEdge g x y) := fun z => by
    by_cases hzx : z = x
    · subst hzx; rw [insertEdge_apply_left hx, insertEdge_apply_right hy]
    · by_cases hzy : z = y
      · subst hzy; rw [insertEdge_apply_right hy, insertEdge_apply_left hx]
      · have hgx : g z ≠ x := fun h => hzx (by simpa [hg.1 z, hx] using congrArg g h)
        have hgy : g z ≠ y := fun h => hzy (by simpa [hg.1 z, hy] using congrArg g h)
        rw [insertEdge_apply_of_ne hg.1 hx hy hzx hzy,
          insertEdge_apply_of_ne hg.1 hx hy hgx hgy, hg.1 z]
  refine ⟨hinv, ?_⟩
  have hmoved : (Finset.univ.filter fun z : RegHalfEdge d n => insertEdge g x y z ≠ z) =
      insert x (insert y (Finset.univ.filter fun z : RegHalfEdge d n => g z ≠ z)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx; simp [insertEdge_apply_left hx, hxy.symm]
    · by_cases hzy : z = y
      · subst hzy; simp [insertEdge_apply_right hy, hxy]
      · simp [insertEdge_apply_of_ne hg.1 hx hy hzx hzy, hzx, hzy]
  have hxnot : x ∉ insert y (Finset.univ.filter fun z : RegHalfEdge d n => g z ≠ z) := by
    simp [hxy, hx]
  have hynot : y ∉ Finset.univ.filter (fun z : RegHalfEdge d n => g z ≠ z) := by simp [hy]
  rw [hmoved, Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynot, hg.2]
  omega

theorem partialPairingEdges_insertEdge {d n : ℕ} {g : RegPairing d n}
    (hg : IsPartialPairing g) {x y : RegHalfEdge d n}
    (hx : g x = x) (hy : g y = y) (hxy : x ≠ y) :
    partialPairingEdges (insertEdge g x y) = insert s(x, y) (partialPairingEdges g) ∧
      s(x, y) ∉ partialPairingEdges g := by
  refine ⟨?_, ?_⟩
  · ext e; simp only [mem_partialPairingEdges_iff, Finset.mem_insert]
    constructor
    · rintro ⟨z, hzne, rfl⟩
      by_cases hzx : z = x
      · subst hzx; left; rw [insertEdge_apply_left hx]
      · by_cases hzy : z = y
        · subst hzy; left; rw [insertEdge_apply_right hy, Sym2.eq_swap]
        · right; rw [insertEdge_apply_of_ne hg hx hy hzx hzy] at hzne ⊢
          exact ⟨z, hzne, rfl⟩
    · rintro (rfl | ⟨z, hzne, rfl⟩)
      · exact ⟨x, by rw [insertEdge_apply_left hx]; exact hxy.symm,
          by rw [insertEdge_apply_left hx]⟩
      · have hzx : z ≠ x := fun h => hzne (h ▸ hx)
        have hzy : z ≠ y := fun h => hzne (h ▸ hy)
        exact ⟨z, by rw [insertEdge_apply_of_ne hg hx hy hzx hzy]; exact hzne,
          by rw [insertEdge_apply_of_ne hg hx hy hzx hzy]⟩
  · intro hmem
    rcases mem_partialPairingEdges_iff.mp hmem with ⟨z, hzne, hz⟩
    rcases Sym2.eq_iff.mp hz with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hzne hx
    · exact hzne hy

theorem partialEdgeWeight_insertEdge {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) {g : RegPairing d n} (hg : IsPartialPairing g) (t : ℝ)
    (σ : Fin n → Ω) {x y : RegHalfEdge d n} (hx : g x = x) (hy : g y = y) (hxy : x ≠ y) :
    partialEdgeWeight bk (insertEdge g x y) t σ =
      partialEdgeWeight bk g t σ * (bk.M (t : ℂ) (σ x.1) (σ y.1)).re := by
  rcases partialPairingEdges_insertEdge hg hx hy hxy with ⟨hins, hnot⟩
  rw [partialEdgeWeight, partialEdgeWeight, hins, Finset.prod_insert hnot, mul_comm]; rfl

theorem partialConfigWeight_insertEdge {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) {g : RegPairing d n} (hg : IsPartialPairing g) (t : ℝ)
    (σ : Fin n → Ω) {x y : RegHalfEdge d n} (hx : g x = x) (hy : g y = y) (hxy : x ≠ y) :
    partialConfigWeight bk (insertEdge g x y) t σ =
      partialConfigWeight bk g t σ * (bk.M (t : ℂ) (σ x.1) (σ y.1)).re := by
  simp only [partialConfigWeight, partialEdgeWeight_insertEdge bk hg t σ hx hy hxy, mul_assoc]

private lemma insertEdge_fiber_card (d n j : ℕ) :
    let P0 := partialPairingFinset (RegHalfEdge d n) j
    let P1 := partialPairingFinset (RegHalfEdge d n) (j + 1)
    let Dom := P0.sigma fun g => unmatchedTuples g 2
    let phi : (Σ _g : RegPairing d n, Fin 2 → RegHalfEdge d n) → RegPairing d n :=
      fun p => insertEdge p.1 (p.2 0) (p.2 1)
    (∀ p ∈ Dom, phi p ∈ P1) ∧
      (∀ g' ∈ P1, #(Dom.filter fun p => phi p = g') = 2 * (j + 1)) := by
  intro P0 P1 Dom phi
  refine ⟨fun p hp => ?_, fun g' hg' => ?_⟩
  · rcases Finset.mem_sigma.mp hp with ⟨hg, he⟩
    rcases mem_unmatchedTuples.mp he with ⟨hfix, hinj⟩
    exact mem_partialPairingFinset.mpr (isPartialPairingJ_insertEdge
      (mem_partialPairingFinset.mp hg) (hfix 0) (hfix 1) (hinj.ne (by decide)))
  · have hg'J := mem_partialPairingFinset.mp hg'
    have hbij : #(Dom.filter fun p => phi p = g') =
        #(Finset.univ.filter fun x : RegHalfEdge d n => g' x ≠ x) :=
      Finset.card_bij (fun p _ => p.2 0)
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpDom, hphi⟩
          rcases Finset.mem_sigma.mp hpDom with ⟨_, he⟩
          rcases mem_unmatchedTuples.mp he with ⟨hfix, hinj⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hphi]; dsimp only [phi]
          rw [insertEdge_apply_left (hfix 0)]; exact (hinj.ne (by decide)).symm)
        (fun p₁ hp₁ p₂ hp₂ hx0 => by
          rcases Finset.mem_filter.mp hp₁ with ⟨hp₁Dom, hphi₁⟩
          rcases Finset.mem_filter.mp hp₂ with ⟨hp₂Dom, hphi₂⟩
          rcases Finset.mem_sigma.mp hp₁Dom with ⟨_, he₁⟩
          rcases Finset.mem_sigma.mp hp₂Dom with ⟨_, he₂⟩
          rcases mem_unmatchedTuples.mp he₁ with ⟨hfix₁, _⟩
          rcases mem_unmatchedTuples.mp he₂ with ⟨hfix₂, _⟩
          have hx1 : p₁.2 1 = p₂.2 1 := by
            have h1 : g' (p₁.2 0) = p₁.2 1 := by
              rw [← hphi₁]; dsimp only [phi]; exact insertEdge_apply_left (hfix₁ 0)
            have h2 : g' (p₂.2 0) = p₂.2 1 := by
              rw [← hphi₂]; dsimp only [phi]; exact insertEdge_apply_left (hfix₂ 0)
            rw [← h1, hx0, h2]
          have he_eq : p₁.2 = p₂.2 := funext fun i => by fin_cases i <;> assumption
          have hg_eq : p₁.1 = p₂.1 := by
            have h := hphi₁.trans hphi₂.symm
            dsimp only [phi, insertEdge] at h; rw [hx0, hx1] at h; exact mul_left_cancel h
          cases p₁; cases p₂; dsimp only at hg_eq he_eq; subst hg_eq; subst he_eq; rfl)
        (fun x hx => by
          have hgx : g' x ≠ x := (Finset.mem_filter.mp hx).2
          let g : RegPairing d n := Equiv.swap x (g' x) * g'
          have hgx_fix : g x = x := by simp [g, Equiv.Perm.mul_apply]
          have hggx_fix : g (g' x) = g' x := by simp [g, Equiv.Perm.mul_apply, hg'J.1 x]
          have hne_eq : ∀ z, z ≠ x → z ≠ g' x → g z = g' z := fun z hzx hzgx => by
            have h1 : g' z ≠ x := fun h => hzgx (by simpa [hg'J.1 z] using congrArg g' h)
            have h2 : g' z ≠ g' x := fun h => hzx (g'.injective h)
            simp [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hg_inv : IsPartialPairing g := fun z => by
            by_cases hzx : z = x
            · subst hzx; simp [hgx_fix]
            · by_cases hzgx : z = g' x
              · subst hzgx; simp [hggx_fix]
              · have h1 : g' z ≠ x := fun h => hzgx (by simpa [hg'J.1 z] using congrArg g' h)
                have h2 : g' z ≠ g' x := fun h => hzx (g'.injective h)
                rw [hne_eq z hzx hzgx, hne_eq (g' z) h1 h2, hg'J.1 z]
          have hmoved : (Finset.univ.filter fun z : RegHalfEdge d n => g' z ≠ z) =
              insert x (insert (g' x) (Finset.univ.filter fun z : RegHalfEdge d n => g z ≠ z)) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hzx : z = x
            · subst hzx; simp [hgx]
            · by_cases hzgx : z = g' x
              · subst hzgx; simp [hg'J.1 x, hgx.symm]
              · simp [hne_eq z hzx hzgx, hzx, hzgx]
          have hg_J : IsPartialPairingJ g j := by
            refine ⟨hg_inv, ?_⟩
            have h1 := hg'J.2
            rw [hmoved, Finset.card_insert_of_notMem (by simp [hgx.symm, hgx_fix]),
              Finset.card_insert_of_notMem (by simp [hggx_fix])] at h1
            omega
          let e : Fin 2 → RegHalfEdge d n := ![x, g' x]
          have he_mem : e ∈ unmatchedTuples g 2 := by
            refine mem_unmatchedTuples.mpr ⟨fun i => by fin_cases i <;> simp [e, hgx_fix, hggx_fix],
              fun i₁ i₂ h => by
                fin_cases i₁ <;> fin_cases i₂
                · rfl
                · exact absurd h.symm hgx
                · exact absurd h hgx
                · rfl⟩
          exact ⟨⟨g, e⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
            ⟨mem_partialPairingFinset.mpr hg_J, he_mem⟩, by
              dsimp only [phi, insertEdge, g, e]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩,
            rfl⟩)
    rw [hbij, hg'J.2]

/-- Exact fiber-cardinality recursion for partial pairings:
`#(P(j + 1)) * (2 * (j + 1)) = #(P(j)) * ((d * n - 2 * j) * (d * n - 2 * j - 1))`. -/
theorem card_partialPairingFinset_succ (d n j : ℕ) :
    #(partialPairingFinset (RegHalfEdge d n) (j + 1)) * (2 * (j + 1)) =
      #(partialPairingFinset (RegHalfEdge d n) j) * ((d * n - 2 * j) * (d * n - 2 * j - 1)) := by
  obtain ⟨hmaps, hfib⟩ := insertEdge_fiber_card d n j
  let Dom := (partialPairingFinset (RegHalfEdge d n) j).sigma fun g => unmatchedTuples g 2
  have hcard_dom : #Dom = #(partialPairingFinset (RegHalfEdge d n) j) *
      ((d * n - 2 * j) * (d * n - 2 * j - 1)) := by
    rw [Finset.card_sigma]
    have heach : ∀ g ∈ partialPairingFinset (RegHalfEdge d n) j,
        #(unmatchedTuples g 2) = (d * n - 2 * j) * (d * n - 2 * j - 1) := fun g hg => by
      rw [card_unmatchedTuples, card_unmatchedHalfEdges (mem_partialPairingFinset.mp hg),
        Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  rw [← hcard_dom, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul]

/-- Exact edge-insertion coupling law from `CM_{n,d,j}` to `CM_{n,d,j+1}`:
drawing `g ~ CM_{n,d,j}` and uniformly inserting an edge between two distinct unmatched half-edges
produces `CM_{n,d,j+1}`. -/
theorem cmPartialMeasure_succ_avg {d n j : ℕ} (hj : 2 * (j + 1) ≤ d * n)
    (F : RegPairing d n → ℝ) :
    ∫ g', F g' ∂cmPartialMeasure d n (j + 1) =
      ∫ g, ((#(unmatchedTuples g 2) : ℝ)⁻¹ *
        ∑ e ∈ unmatchedTuples g 2, F (insertEdge g (e 0) (e 1))) ∂cmPartialMeasure d n j := by
  have hj0 : 2 * j ≤ d * n := by omega
  let P0 := partialPairingFinset (RegHalfEdge d n) j
  let P1 := partialPairingFinset (RegHalfEdge d n) (j + 1)
  let Dom := P0.sigma fun g => unmatchedTuples g 2
  let phi : (Σ _g : RegPairing d n, Fin 2 → RegHalfEdge d n) → RegPairing d n :=
    fun p => insertEdge p.1 (p.2 0) (p.2 1)
  obtain ⟨hmaps, hfib⟩ := insertEdge_fiber_card d n j
  have havg := avg_comp_of_const_fiber (s := Dom) (t := P1) (f := phi) (c := 2 * (j + 1))
    (by omega) hmaps hfib F
  have hcard_unm : ∀ g ∈ P0, #(unmatchedTuples g 2) = (d * n - 2 * j) * (d * n - 2 * j - 1) :=
    fun g hg => by
      rw [card_unmatchedTuples, card_unmatchedHalfEdges (mem_partialPairingFinset.mp hg),
        Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  have hcard_dom : #Dom = #P0 * ((d * n - 2 * j) * (d * n - 2 * j - 1)) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl hcard_unm, Finset.sum_const, smul_eq_mul]
  have hint_cm : ∀ (m : ℕ) (hm : 2 * m ≤ d * n) (G : RegPairing d n → ℝ),
      ∫ g, G g ∂cmPartialMeasure d n m =
        (#(partialPairingFinset (RegHalfEdge d n) m) : ℝ)⁻¹ *
          ∑ g ∈ partialPairingFinset (RegHalfEdge d n) m, G g := fun m hm G => by
    have := isProbabilityMeasure_cmPartialMeasure hm
    rw [integral_fintype Integrable.of_finite]
    have hcm : ∀ g : RegPairing d n, (cmPartialMeasure d n m).real {g} =
        if g ∈ partialPairingFinset (RegHalfEdge d n) m then
          (#(partialPairingFinset (RegHalfEdge d n) m) : ℝ)⁻¹ else 0 := fun g => by
      rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
      split_ifs <;> simp
    simp only [smul_eq_mul, hcm, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
    have hfilt : Finset.univ.filter (fun g : RegPairing d n =>
        g ∈ partialPairingFinset (RegHalfEdge d n) m) = partialPairingFinset (RegHalfEdge d n) m :=
      by ext g; simp
    rw [hfilt]
  rw [hint_cm (j + 1) hj F, hint_cm j hj0, ← havg, hcard_dom, Nat.cast_mul, mul_inv,
    Finset.sum_sigma, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hcard_unm g hg]; ring

end UnmatchedTuplesAndEdgeInsertion

/-! ### 2. Cavity Increment Observables, Polynomial Reweighting, and Step 2(a) -/

section EdgeIncrementAndReweighting

/-- Expected combined revealed free energy `g_{n,j} = 𝔼_{ℚ_{n,j} ⊗ Ber(s)^n}[F]`
(Appendix E.3, Step 2). -/
@[expose] noncomputable def gFreeEnergy (d n j : ℕ) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (t s : ℝ) : ℝ :=
  ∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
    ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))

/-- Conditional mean `x_e = 𝔼[M_{ς(e₀), ς(e₁)} | g, σ_U]` of an inserted edge under the pinned
Gibbs law `μ_g(· | σ_U)`. -/
@[expose] noncomputable def edgeCondMean {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) (ξ : Fin n → Bool)
    (e : Fin 2 → RegHalfEdge d n) : ℝ :=
  ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * (bk.M (t : ℂ) (ς (e 0).1) (ς (e 1).1)).re

/-- Edge-insertion cavity increment `A_e(n, j) = 𝔼_{ℚ_{n,j}, U, e}[x_e log x_e]`
(Appendix E.3, Step 2(a)). -/
@[expose] noncomputable def edgeIncTerm (d n j : ℕ) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (t s : ℝ) : ℝ :=
  ∫ x, ((#(unmatchedTuples x.1.1 2) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples x.1.1 2,
        edgeCondMean bk x.1.1 t x.1.2 x.2 e * Real.log (edgeCondMean bk x.1.1 t x.1.2 x.2 e))
    ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))

/-- Reweighting factor `Ψ_{(k,l)} = M_{aa}^k ∏_{i=1}^l M_{a, σ(e_i)}` for adding a vertex of
spin `a` with `k` self-loops and `l` external edges into `e`. -/
@[expose] noncomputable def vertexWeight {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) (k l : ℕ) (σ : Fin n → Ω) (e : Fin l → RegHalfEdge d n)
    (a : Ω) : ℝ :=
  ((bk.M (t : ℂ) a a).re) ^ k * ∏ i : Fin l, (bk.M (t : ℂ) a (σ (e i).1)).re

/-- Conditional mean `x_rev(a) = 𝔼[Ψ_{(k,l)}(ς, e, a) | g, σ_U]` when the new vertex is revealed
with spin `a`. -/
@[expose] noncomputable def vertexCondMeanRev {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) (ξ : Fin n → Bool)
    (k l : ℕ) (e : Fin l → RegHalfEdge d n) (a : Ω) : ℝ :=
  ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * vertexWeight bk t k l ς e a

/-- Conditional mean `x_unrev = ∑_a π_a x_rev(a)` when the new vertex is not revealed. -/
@[expose] noncomputable def vertexCondMeanUnrev {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) (ξ : Fin n → Bool)
    (k l : ℕ) (e : Fin l → RegHalfEdge d n) : ℝ :=
  ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexCondMeanRev bk g t σ ξ k l e a

/-- Vertex-addition cavity increment `A_l(n, j)` for `l` external loop-free edges
(Appendix E.3, Step 2(a)–(b)). -/
@[expose] noncomputable def vertexIncTerm (d n j : ℕ) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (t s : ℝ) (l : ℕ) : ℝ :=
  ∫ x, ((#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples x.1.1 l,
        ((1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e *
            Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e)) +
          s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a *
              Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a))))
    ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))

/-- Elementary bound `|x log x| ≤ 1 + B²` on `[0, B]`. -/
theorem abs_mul_log_le {x B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    |x * Real.log x| ≤ 1 + B ^ 2 := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [Real.log_zero, mul_zero, abs_zero]; positivity
  · by_cases hx1 : x ≤ 1
    · have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx1
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hxpos.le hlog_np)]
      have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hxpos)
      rw [one_div, Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hxpos.le
      rw [mul_sub, mul_inv_cancel₀ hxpos.ne', mul_one] at h2
      nlinarith [sq_nonneg B]
    · push Not at hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      rw [abs_of_nonneg (mul_nonneg hxpos.le hlog_nn)]
      have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hxpos]
      have hsq : x * Real.log x ≤ x * x := mul_le_mul_of_nonneg_left hlog_le hxpos.le
      have hxB2 : x * x ≤ B ^ 2 := by nlinarith
      linarith

/-- Convenient uniform upper bound `M_max ≥ 1` on all real entries of `bk.M (t : ℂ)`. -/
@[expose] noncomputable def kernelMax {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (t : ℝ) : ℝ :=
  1 + ∑ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re

theorem one_le_kernelMax {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) : 1 ≤ kernelMax bk t := by
  unfold kernelMax
  have hnn : 0 ≤ ∑ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hk.M_nonneg a b
  linarith

theorem M_re_le_kernelMax {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a b : Ω) : (bk.M (t : ℂ) a b).re ≤ kernelMax bk t := by
  unfold kernelMax
  have h1 : (bk.M (t : ℂ) a b).re ≤ ∑ b' : Ω, (bk.M (t : ℂ) a b').re :=
    Finset.single_le_sum (fun b' _ => hk.M_nonneg a b') (Finset.mem_univ b)
  have h2 : ∑ b' : Ω, (bk.M (t : ℂ) a b').re ≤ ∑ a' : Ω, ∑ b' : Ω, (bk.M (t : ℂ) a' b').re :=
    Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => hk.M_nonneg a' b')
      (Finset.mem_univ a)
  linarith

theorem pinnedGibbsProb_nonneg {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (ς : Fin n → Ω) :
    0 ≤ pinnedGibbsProb bk g t σ ξ ς := by
  unfold pinnedGibbsProb
  split_ifs
  · positivity
  · exact div_nonneg (hk.partialConfigWeight_nonneg g ς)
      (Finset.sum_nonneg fun τ _ => hk.partialConfigWeight_nonneg g τ)
  · exact le_rfl

theorem pinnedGibbsProb_sum_eq_one {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) :
    ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς = 1 := by
  have : Nonempty Ω := hk.nonempty
  unfold pinnedGibbsProb
  split_ifs with hZ
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hZ

theorem edgeCondMean_nonneg_and_le {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (e : Fin 2 → RegHalfEdge d n) :
    0 ≤ edgeCondMean bk g t σ ξ e ∧ edgeCondMean bk g t σ ξ e ≤ kernelMax bk t := by
  refine ⟨Finset.sum_nonneg fun ς _ => mul_nonneg (pinnedGibbsProb_nonneg hk g σ ξ ς)
    (hk.M_nonneg _ _), ?_⟩
  calc edgeCondMean bk g t σ ξ e
      ≤ ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * kernelMax bk t :=
        Finset.sum_le_sum fun ς _ => mul_le_mul_of_nonneg_left
          (M_re_le_kernelMax hk _ _) (pinnedGibbsProb_nonneg hk g σ ξ ς)
    _ = kernelMax bk t := by rw [← Finset.sum_mul, pinnedGibbsProb_sum_eq_one hk, one_mul]

theorem vertexCondMeanRev_nonneg_and_le {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (k l : ℕ)
    (e : Fin l → RegHalfEdge d n) (a : Ω) :
    0 ≤ vertexCondMeanRev bk g t σ ξ k l e a ∧
      vertexCondMeanRev bk g t σ ξ k l e a ≤ (kernelMax bk t) ^ (k + l) := by
  have hMmax : 0 ≤ kernelMax bk t := (one_le_kernelMax hk).trans' zero_le_one
  have hvw : ∀ ς : Fin n → Ω, 0 ≤ vertexWeight bk t k l ς e a ∧
      vertexWeight bk t k l ς e a ≤ (kernelMax bk t) ^ (k + l) := fun ς => by
    refine ⟨mul_nonneg (pow_nonneg (hk.M_nonneg a a) k)
      (Finset.prod_nonneg fun i _ => hk.M_nonneg a _), ?_⟩
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (hk.M_nonneg a a) (M_re_le_kernelMax hk a a) k)
      ((Finset.prod_le_prod₀ (fun i _ => hk.M_nonneg a _)
        (fun i _ => M_re_le_kernelMax hk a _)).trans_eq (by simp))
      (Finset.prod_nonneg fun i _ => hk.M_nonneg a _) (pow_nonneg hMmax k)
  refine ⟨Finset.sum_nonneg fun ς _ => mul_nonneg (pinnedGibbsProb_nonneg hk g σ ξ ς) (hvw ς).1, ?_⟩
  calc vertexCondMeanRev bk g t σ ξ k l e a
      ≤ ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * (kernelMax bk t) ^ (k + l) :=
        Finset.sum_le_sum fun ς _ => mul_le_mul_of_nonneg_left (hvw ς).2
          (pinnedGibbsProb_nonneg hk g σ ξ ς)
    _ = (kernelMax bk t) ^ (k + l) := by
        rw [← Finset.sum_mul, pinnedGibbsProb_sum_eq_one hk, one_mul]

theorem vertexCondMeanUnrev_nonneg_and_le {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (k l : ℕ)
    (e : Fin l → RegHalfEdge d n) :
    0 ≤ vertexCondMeanUnrev bk g t σ ξ k l e ∧
      vertexCondMeanUnrev bk g t σ ξ k l e ≤ (kernelMax bk t) ^ (k + l) := by
  refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hk.π_nonneg a)
    (vertexCondMeanRev_nonneg_and_le hk g σ ξ k l e a).1, ?_⟩
  calc vertexCondMeanUnrev bk g t σ ξ k l e
      ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * (kernelMax bk t) ^ (k + l) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (vertexCondMeanRev_nonneg_and_le hk g σ ξ k l e a).2 (hk.π_nonneg a)
    _ = (kernelMax bk t) ^ (k + l) := by rw [← Finset.sum_mul, hk.π_sum, one_mul]

/-- Uniform bound on `|edgeIncTerm d n j bk t s|`. -/
theorem abs_edgeIncTerm_le {d n j : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω]
    {bk : BetheKernel Ω} {t s : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 < partialFirstMoment d n j bk t) :
    |edgeIncTerm d n j bk t s| ≤ 1 + (kernelMax bk t) ^ 2 := by
  have : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have : IsProbabilityMeasure (revealMeasure n s) := isProbabilityMeasure_revealMeasure n hs0 hs1
  let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
  have hpt : ∀ x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool),
      |(#(unmatchedTuples x.1.1 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 2,
          edgeCondMean bk x.1.1 t x.1.2 x.2 e *
            Real.log (edgeCondMean bk x.1.1 t x.1.2 x.2 e)| ≤
        1 + (kernelMax bk t) ^ 2 := fun x => by
    by_cases h0 : #(unmatchedTuples x.1.1 2) = 0
    · simp only [h0, Nat.cast_zero, inv_zero, zero_mul, abs_zero]; positivity
    · have hpos : (0 : ℝ) < (#(unmatchedTuples x.1.1 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun e _ => abs_mul_log_le
          (edgeCondMean_nonneg_and_le hk x.1.1 x.1.2 x.2 e).1
          (edgeCondMean_nonneg_and_le hk x.1.1 x.1.2 x.2 e).2))
        (inv_pos.mpr hpos).le).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
  rw [edgeIncTerm]
  calc |∫ x, _ ∂P| ≤ ∫ x, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _x, (1 + (kernelMax bk t) ^ 2) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const _) (ae_of_all _ hpt)
    _ = 1 + (kernelMax bk t) ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- Uniform bound on `|vertexIncTerm d n j bk t s l|`. -/
theorem abs_vertexIncTerm_le {d n j l : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω]
    {bk : BetheKernel Ω} {t s : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 < partialFirstMoment d n j bk t) :
    |vertexIncTerm d n j bk t s l| ≤ 1 + ((kernelMax bk t) ^ l) ^ 2 := by
  have : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have : IsProbabilityMeasure (revealMeasure n s) := isProbabilityMeasure_revealMeasure n hs0 hs1
  let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
  let B : ℝ := 1 + ((kernelMax bk t) ^ l) ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hpt : ∀ x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool),
      |(#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 l,
          ((1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e *
              Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e)) +
            s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
              (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a *
                Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a)))| ≤ B := fun x => by
    by_cases h0 : #(unmatchedTuples x.1.1 l) = 0
    · simp only [h0, Nat.cast_zero, inv_zero, zero_mul, abs_zero]; exact hB_nn
    · have hpos : (0 : ℝ) < (#(unmatchedTuples x.1.1 l) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      have heach : ∀ e ∈ unmatchedTuples x.1.1 l,
          |(1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e *
              Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e)) +
            s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
              (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a *
                Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a))| ≤ B := fun e _ => by
        have h1 : |vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e *
            Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e)| ≤ B := by
          have hb := vertexCondMeanUnrev_nonneg_and_le hk x.1.1 x.1.2 x.2 0 l e
          rw [zero_add] at hb
          exact abs_mul_log_le hb.1 hb.2
        have h2 : |∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a *
              Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a))| ≤ B := by
          calc |∑ a : Ω, (bk.π (t : ℂ) a).re *
                  (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a *
                    Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a))|
              ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * B :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
                  rw [abs_mul, abs_of_nonneg (hk.π_nonneg a)]
                  have hb := vertexCondMeanRev_nonneg_and_le hk x.1.1 x.1.2 x.2 0 l e a
                  rw [zero_add] at hb
                  exact mul_le_mul_of_nonneg_left (abs_mul_log_le hb.1 hb.2) (hk.π_nonneg a))
            _ = B := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
        calc |(1 - s) * _ + s * _|
            ≤ |(1 - s) * _| + |s * _| := abs_add_le _ _
          _ = (1 - s) * |_| + s * |_| := by
              rw [abs_mul (1 - s), abs_mul s, abs_of_nonneg (sub_nonneg.mpr hs1),
                abs_of_nonneg hs0]
          _ ≤ (1 - s) * B + s * B := add_le_add
              (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs1))
              (mul_le_mul_of_nonneg_left h2 hs0)
          _ = B := by ring
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum heach)) (inv_pos.mpr hpos).le).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
  rw [vertexIncTerm]
  calc |∫ x, _ ∂P| ≤ ∫ x, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _x, B ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const _) (ae_of_all _ hpt)
    _ = B := by rw [integral_const, probReal_univ, one_smul]

/-- Uniform linear bound `|gFreeEnergy d n j bk t s| ≤ B_g * n` on all supported partial pairings.
-/
theorem abs_gFreeEnergy_le {d : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    ∃ B_g : ℝ, 0 < B_g ∧
      ∀ (n j : ℕ) (s : ℝ), 2 * j ≤ d * n → 0 ≤ s → s ≤ 1 →
        0 < partialFirstMoment d n j bk t →
        |gFreeEnergy d n j bk t s| ≤ B_g * (n : ℝ) := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨π_min, hπ_min_pos, hπ_min_le⟩ : ∃ π_min : ℝ, 0 < π_min ∧
      ∀ a : Ω, π_min ≤ (bk.π (t : ℂ) a).re := by
    obtain ⟨a₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun a => (bk.π (t : ℂ) a).re)
      Finset.univ_nonempty
    exact ⟨(bk.π (t : ℂ) a₀).re, hk.π_pos a₀, fun a => hmin a (Finset.mem_univ a)⟩
  have hπ_min_le1 : π_min ≤ 1 := by
    obtain ⟨a₀⟩ := hk.nonempty; exact (hπ_min_le a₀).trans (hk.π_le_one a₀)
  let PosPairs : Finset (Ω × Ω) := Finset.univ.filter fun p => 0 < (bk.M (t : ℂ) p.1 p.2).re
  have hPos_ne : PosPairs.Nonempty := by
    obtain ⟨a₀⟩ := hk.nonempty
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ b : Ω, (bk.M (t : ℂ) a₀ b).re * (bk.π (t : ℂ) b).re = 0 :=
      Finset.sum_eq_zero fun b _ => by
        have hnp : ¬ 0 < (bk.M (t : ℂ) a₀ b).re := fun h => by
          have : (a₀, b) ∈ PosPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        have hzero : (bk.M (t : ℂ) a₀ b).re = 0 := le_antisymm (not_lt.mp hnp) (hk.M_nonneg a₀ b)
        simp [hzero]
    linarith [hk.M_row_sum a₀]
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image PosPairs
    (fun p => (bk.M (t : ℂ) p.1 p.2).re) hPos_ne
  let m_pos : ℝ := min 1 (bk.M (t : ℂ) p₀.1 p₀.2).re
  have hm_pos : 0 < m_pos := lt_min zero_lt_one (Finset.mem_filter.mp hp₀).2
  have hm_le1 : m_pos ≤ 1 := min_le_left _ _
  have hm_all : ∀ a b : Ω, 0 < (bk.M (t : ℂ) a b).re → m_pos ≤ (bk.M (t : ℂ) a b).re :=
    fun a b hab => (min_le_right _ _).trans (hp₀_min (a, b) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hab⟩))
  let Mmax : ℝ := kernelMax bk t
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  let B_g : ℝ := 1 + 2 * (-Real.log π_min) + (d : ℝ) * (-Real.log m_pos + Real.log Mmax)
  have hBg_pos : 0 < B_g := by
    have h1 : 0 ≤ -Real.log π_min := neg_nonneg.mpr (Real.log_nonpos hπ_min_pos.le hπ_min_le1)
    have h2 : 0 ≤ -Real.log m_pos := neg_nonneg.mpr (Real.log_nonpos hm_pos.le hm_le1)
    have h3 : 0 ≤ Real.log Mmax := Real.log_nonneg hMmax1
    dsimp only [B_g]; positivity
  refine ⟨B_g, hBg_pos, fun n j s hj2 hs0 hs1 ha_pos => ?_⟩
  have hprob_q : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hprob_b : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  have hprob_r : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0 hs1
  let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
  have hpt : ∀ g : RegPairing d n, IsPartialPairingJ g j → ∀ σ : Fin n → Ω,
      0 < partialConfigWeight bk g t σ → ∀ ξ : Fin n → Bool,
        |pinnedFreeEnergy bk t (g, σ, ξ)| ≤ B_g * (n : ℝ) := fun g hg σ hcw ξ => by
    have hcard_e : #(partialPairingEdges g) = j := hg.card_edges
    have hj_le_dn : j ≤ d * n := by omega
    have hpin_ge : π_min ^ n * m_pos ^ (d * n) ≤ pinnedPartitionFn bk g t σ ξ := by
      have hself : partialConfigWeight bk g t σ ≤ pinnedPartitionFn bk g t σ ξ :=
        Finset.single_le_sum (fun ς _ => hk.partialConfigWeight_nonneg g ς)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
      have hπ_ge : π_min ^ n ≤ ∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re := by
        calc π_min ^ n = ∏ _v : Fin n, π_min := by simp
          _ ≤ ∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re :=
              Finset.prod_le_prod₀ (fun _ _ => hπ_min_pos.le) (fun v _ => hπ_min_le (σ v))
      have hedge_pos : 0 < partialEdgeWeight bk g t σ := by
        by_contra hle; push Not at hle
        have h0 : partialEdgeWeight bk g t σ = 0 :=
          le_antisymm hle (hk.partialEdgeWeight_nonneg g σ)
        rw [partialConfigWeight, h0, mul_zero] at hcw; exact lt_irrefl 0 hcw
      have hedge_ge : m_pos ^ (d * n) ≤ partialEdgeWeight bk g t σ := by
        calc m_pos ^ (d * n) ≤ m_pos ^ j :=
              pow_le_pow_of_le_one hm_pos.le hm_le1 hj_le_dn
          _ = ∏ _e ∈ partialPairingEdges g, m_pos := by rw [Finset.prod_const, hcard_e]
          _ ≤ partialEdgeWeight bk g t σ :=
              Finset.prod_le_prod₀ (fun _ _ => hm_pos.le) fun e he => by
                induction e using Sym2.ind with
                | _ x y =>
                  refine hm_all (σ x.1) (σ y.1) ?_
                  by_contra hnp
                  have h0 : (bk.M (t : ℂ) (σ x.1) (σ y.1)).re = 0 :=
                    le_antisymm (not_lt.mp hnp) (hk.M_nonneg _ _)
                  have hprod0 : partialEdgeWeight bk g t σ = 0 :=
                    Finset.prod_eq_zero he h0
                  linarith
      exact (mul_le_mul hπ_ge hedge_ge (pow_nonneg hm_pos.le _)
        (Finset.prod_nonneg fun v _ => hk.π_nonneg _)).trans hself
    have hpin_le : pinnedPartitionFn bk g t σ ξ ≤ Mmax ^ (d * n) := by
      have hle_Z : pinnedPartitionFn bk g t σ ξ ≤ partialPartitionFn bk g t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun ς _ _ => hk.partialConfigWeight_nonneg g ς
      have hZ_le : partialPartitionFn bk g t ≤ Mmax ^ (d * n) := by
        have hπ_sum_prod : ∑ ς : Fin n → Ω, ∏ v : Fin n, (bk.π (t : ℂ) (ς v)).re = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Ω) => (bk.π (t : ℂ) a).re)]; simp [hk.π_sum]
        calc partialPartitionFn bk g t
            ≤ ∑ ς : Fin n → Ω, (∏ v : Fin n, (bk.π (t : ℂ) (ς v)).re) * Mmax ^ (d * n) :=
              Finset.sum_le_sum fun ς _ => mul_le_mul_of_nonneg_left (by
                calc partialEdgeWeight bk g t ς
                    ≤ ∏ _e ∈ partialPairingEdges g, Mmax :=
                      Finset.prod_le_prod₀ (fun e _ => by
                        induction e using Sym2.ind with | _ x y => exact hk.M_nonneg _ _)
                        (fun e _ => by
                          induction e using Sym2.ind with | _ x y => exact M_re_le_kernelMax hk _ _)
                  _ = Mmax ^ j := by rw [Finset.prod_const, hcard_e]
                  _ ≤ Mmax ^ (d * n) := pow_le_pow_right₀ hMmax1 hj_le_dn)
                (Finset.prod_nonneg fun v _ => hk.π_nonneg _)
          _ = Mmax ^ (d * n) := by rw [← Finset.sum_mul, hπ_sum_prod, one_mul]
      exact hle_Z.trans hZ_le
    have hpin_pos : 0 < pinnedPartitionFn bk g t σ ξ :=
      lt_of_lt_of_le (mul_pos (pow_pos hπ_min_pos n) (pow_pos hm_pos (d * n))) hpin_ge
    have hlog_ge : (n : ℝ) * Real.log π_min + ((d * n : ℕ) : ℝ) * Real.log m_pos ≤
        Real.log (pinnedPartitionFn bk g t σ ξ) := by
      have h := Real.log_le_log (mul_pos (pow_pos hπ_min_pos n) (pow_pos hm_pos (d * n))) hpin_ge
      rw [Real.log_mul (pow_pos hπ_min_pos n).ne' (pow_pos hm_pos (d * n)).ne',
        Real.log_pow, Real.log_pow] at h
      exact h
    have hlog_le : Real.log (pinnedPartitionFn bk g t σ ξ) ≤ ((d * n : ℕ) : ℝ) * Real.log Mmax := by
      have h := Real.log_le_log hpin_pos hpin_le
      rwa [Real.log_pow] at h
    have hsub_le : 0 ≤ -(∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
        Real.log ((bk.π (t : ℂ) (σ v)).re)) ∧
        -(∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
          Real.log ((bk.π (t : ℂ) (σ v)).re)) ≤ (n : ℝ) * (-Real.log π_min) := by
      refine ⟨neg_nonneg.mpr (Finset.sum_nonpos fun v _ =>
        Real.log_nonpos (hk.π_pos _).le (hk.π_le_one _)), ?_⟩
      rw [← Finset.sum_neg_distrib]
      calc ∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
              -Real.log ((bk.π (t : ℂ) (σ v)).re)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true), (-Real.log π_min) :=
            Finset.sum_le_sum fun v _ => neg_le_neg (Real.log_le_log hπ_min_pos (hπ_min_le (σ v)))
        _ = (#(Finset.univ.filter (fun v : Fin n => ξ v = true)) : ℝ) * (-Real.log π_min) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (-Real.log π_min) :=
            mul_le_mul_of_nonneg_right (by
              have hle : #(Finset.univ.filter (fun v : Fin n => ξ v = true)) ≤ n :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              exact_mod_cast hle) (neg_nonneg.mpr (Real.log_nonpos hπ_min_pos.le hπ_min_le1))
    rw [pinnedFreeEnergy, abs_le]
    have hdnR : ((d * n : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := Nat.cast_mul d n
    rw [hdnR] at hlog_ge hlog_le
    have h1 : 0 ≤ -Real.log π_min := neg_nonneg.mpr (Real.log_nonpos hπ_min_pos.le hπ_min_le1)
    have h2 : 0 ≤ -Real.log m_pos := neg_nonneg.mpr (Real.log_nonpos hm_pos.le hm_le1)
    have h3 : 0 ≤ Real.log Mmax := Real.log_nonneg hMmax1
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    constructor <;> dsimp only [B_g] <;> nlinarith
  rw [gFreeEnergy, revealMeasure, integral_prod_pi_eq_sum (plantedPartialMeasure d n j bk t)
    (fun _ : Fin n => bernoulliBoolMeasure s)
    (fun x => pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2))]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  calc |∑ y : RegPairing d n × (Fin n → Ω), ∑ ξ : Fin n → Bool,
          (plantedPartialMeasure d n j bk t).real {y} *
            (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
            pinnedFreeEnergy bk t (y.1, y.2, ξ)|
      ≤ ∑ y : RegPairing d n × (Fin n → Ω), ∑ ξ : Fin n → Bool,
          (plantedPartialMeasure d n j bk t).real {y} *
            (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) *
            (B_g * (n : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ => ?_))
        have hw_nn : 0 ≤ (plantedPartialMeasure d n j bk t).real {y} *
            ∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v} :=
          mul_nonneg measureReal_nonneg (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
        by_cases hy0 : (plantedPartialMeasure d n j bk t).real {y} = 0
        · simp [hy0]
        · have hypos : 0 < (plantedPartialMeasure d n j bk t).real {y} :=
            lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0)
          have hgJ : IsPartialPairingJ y.1 j :=
            plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg ha_pos hypos
          have hcw : 0 < partialConfigWeight bk y.1 t y.2 := by
            rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos] at hypos
            by_contra hle; push Not at hle
            have h0 : partialConfigWeight bk y.1 t y.2 = 0 :=
              le_antisymm hle (hk.partialConfigWeight_nonneg y.1 y.2)
            simp [h0] at hypos
          rw [abs_mul, abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_left (hpt y.1 hgJ y.2 hcw ξ) hw_nn
    _ = B_g * (n : ℝ) := by
        have hsum_one : ∑ y : RegPairing d n × (Fin n → Ω), ∑ ξ : Fin n → Bool,
            (plantedPartialMeasure d n j bk t).real {y} *
              (∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) * (1 : ℝ) = 1 := by
          have h := integral_prod_pi_eq_sum (plantedPartialMeasure d n j bk t)
            (fun _ : Fin n => bernoulliBoolMeasure s) (fun _ => (1 : ℝ))
          simp_rw [Finset.mul_sum, ← mul_assoc] at h
          rw [← h, integral_const, probReal_univ, smul_eq_mul, mul_one]
        simp_rw [← Finset.sum_mul]
        calc (∑ y : RegPairing d n × (Fin n → Ω), ∑ ξ : Fin n → Bool,
                (plantedPartialMeasure d n j bk t).real {y} *
                  ∏ v : Fin n, (bernoulliBoolMeasure s).real {ξ v}) * (B_g * (n : ℝ))
            = 1 * (B_g * (n : ℝ)) := by
              congr 1; simpa only [mul_one] using hsum_one
          _ = B_g * (n : ℝ) := one_mul _

/-- Exact unmatched-half-edge spin marginal `χ_a = U_a / (d n - 2 j)` satisfies
`((d n - 2 j) / n) * ‖χ - π‖₁ ≤ ‖profileOf g σ - profileCenter d n j bk t‖₁`. -/
theorem unmatched_spin_marginal_l1_le {d n j : ℕ} (hn : 1 ≤ n) (hj2 : 2 * j < d * n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ}
    {g : RegPairing d n} (hg : IsPartialPairingJ g j) (σ : Fin n → Ω) :
    let U : ℕ := d * n - 2 * j
    let χ : Ω → ℝ := fun a => ((intProfileOf g σ).uCount a : ℝ) / (U : ℝ)
    (∀ a, 0 ≤ χ a) ∧ (∑ a : Ω, χ a = 1) ∧
      ((U : ℝ) / (n : ℝ)) * ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| ≤
        profileL1Dist (profileOf g σ) (profileCenter d n j bk t) := by
  intro U χ
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_u : ∑ a : Ω, (intProfileOf g σ).uCount a = U := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := unmatchedHalfEdges g) (t := Finset.univ)
      (f := fun x : RegHalfEdge d n => σ x.1) (fun _ _ => Finset.mem_univ _)
    rw [card_unmatchedHalfEdges hg] at hfib
    dsimp only [U]
    rw [hfib]
    refine Finset.sum_congr rfl fun a _ => congrArg Finset.card ?_
    ext x; simp [unmatchedHalfEdges]
  refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) hU_pos.le, ?_, ?_⟩
  · simp only [χ, ← Finset.sum_div, ← Nat.cast_sum, hsum_u, div_self hU_pos.ne']
  · have hcoef : ((d : ℝ) - 2 * (j : ℝ) / (n : ℝ)) = (U : ℝ) / (n : ℝ) := by
      have hcast : (U : ℝ) = (d : ℝ) * (n : ℝ) - 2 * (j : ℝ) := by
        dsimp only [U]; rw [Nat.cast_sub (by omega : 2 * j ≤ d * n), Nat.cast_mul, Nat.cast_mul,
          Nat.cast_ofNat]
      rw [hcast]; field_simp [hn_pos.ne']
    have heq : ((U : ℝ) / (n : ℝ)) * ∑ a : Ω, |χ a - (bk.π (t : ℂ) a).re| =
        ∑ a : Ω, |(profileOf g σ).u a - (profileCenter d n j bk t).u a| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← abs_of_pos (div_pos hU_pos hn_pos), ← abs_mul]
      congr 1
      simp only [profileOf, profileOfInt, profileCenter, χ, hcoef]
      field_simp [hU_pos.ne', hn_pos.ne']
    rw [heq]; unfold profileL1Dist
    have h1 : 0 ≤ ∑ a : Ω, |(profileOf g σ).ρ a - (profileCenter d n j bk t).ρ a| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ a : Ω, ∑ b : Ω, |(profileOf g σ).W a b - (profileCenter d n j bk t).W a b| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

/-- Finite weighted Cauchy–Schwarz inequality for covariance on `ℚ_{n,j} ⊗ Ber(s)^n`:
for any function `H(g, σ)` depending only on `(g, σ)` and any center `c₀`,
`|𝔼[H * (F - g_{n,j})]| ≤ √(𝔼[(H - c₀)²]) * √(Var(F))`. -/
theorem plantedPartial_cov_le_of_sq_bound {d n j : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 < partialFirstMoment d n j bk t)
    (H : RegPairing d n × (Fin n → Ω) → ℝ) (c₀ : ℝ) :
    let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
    |∫ x, H x.1 * (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s) ∂P| ≤
      Real.sqrt (∫ y, (H y - c₀) ^ 2 ∂plantedPartialMeasure d n j bk t) *
        Real.sqrt (∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s) ^ 2
          ∂P) := by
  intro P
  have : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have : IsProbabilityMeasure (revealMeasure n s) := isProbabilityMeasure_revealMeasure n hs0 hs1
  let A : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) → ℝ := fun x => H x.1 - c₀
  let B : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) → ℝ := fun x =>
    pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s
  have hB_mean : ∫ x, B x ∂P = 0 := by
    simp only [B, integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul, gFreeEnergy]
    exact sub_self _
  have hshift : ∫ x, H x.1 * B x ∂P = ∫ x, A x * B x ∂P := by
    have h1 : ∀ x, H x.1 * B x = A x * B x + c₀ * B x := fun x => by dsimp only [A]; ring
    simp_rw [h1]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hB_mean,
      mul_zero, add_zero]
  have hAsq : ∫ x, (A x) ^ 2 ∂P = ∫ y, (H y - c₀) ^ 2 ∂plantedPartialMeasure d n j bk t := by
    rw [show P = (plantedPartialMeasure d n j bk t).prod (revealMeasure n s) from rfl,
      integral_prod _ Integrable.of_finite]
    simp only [A, integral_const, probReal_univ, one_smul]
  rw [hshift, ← hAsq]
  have hA2_nn : 0 ≤ ∫ x, (A x) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hB2_nn : 0 ≤ ∫ x, (B x) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hcs_sq : (∫ x, A x * B x ∂P) ^ 2 ≤ (∫ x, (A x) ^ 2 ∂P) * ∫ x, (B x) ^ 2 ∂P := by
    by_cases hA0 : ∫ x, (A x) ^ 2 ∂P = 0
    · have hquad : ∀ r : ℝ, 0 ≤ 2 * r * (∫ x, A x * B x ∂P) + ∫ x, (B x) ^ 2 ∂P := fun r => by
        have hnn : 0 ≤ ∫ x, (r * A x + B x) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
        have hexp : ∀ x, (r * A x + B x) ^ 2 = r ^ 2 * (A x) ^ 2 + 2 * r * (A x * B x) +
            (B x) ^ 2 := fun x => by ring
        simp_rw [hexp] at hnn
        rw [integral_add (Integrable.of_finite) Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const_mul, hA0, mul_zero, zero_add] at hnn
        exact hnn
      have hAB0 : ∫ x, A x * B x ∂P = 0 := by
        by_contra hne
        have h := hquad (-((∫ x, (B x) ^ 2 ∂P) + 1) / (2 * ∫ x, A x * B x ∂P))
        have hrew : 2 * (-((∫ x, (B x) ^ 2 ∂P) + 1) / (2 * ∫ x, A x * B x ∂P)) *
            (∫ x, A x * B x ∂P) + ∫ x, (B x) ^ 2 ∂P = -1 := by field_simp [hne]; ring
        linarith
      rw [hAB0, hA0]; norm_num
    · have hApos : 0 < ∫ x, (A x) ^ 2 ∂P := lt_of_le_of_ne hA2_nn (Ne.symm hA0)
      let r : ℝ := -(∫ x, A x * B x ∂P) / (∫ x, (A x) ^ 2 ∂P)
      have hnn : 0 ≤ ∫ x, (r * A x + B x) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
      have hexp : ∀ x, (r * A x + B x) ^ 2 = r ^ 2 * (A x) ^ 2 + 2 * r * (A x * B x) +
          (B x) ^ 2 := fun x => by ring
      simp_rw [hexp] at hnn
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul] at hnn
      have hmul := mul_nonneg hApos.le hnn
      have hrew : (∫ x, (A x) ^ 2 ∂P) *
          (r ^ 2 * (∫ x, (A x) ^ 2 ∂P) + 2 * r * (∫ x, A x * B x ∂P) + ∫ x, (B x) ^ 2 ∂P) =
          (∫ x, (A x) ^ 2 ∂P) * (∫ x, (B x) ^ 2 ∂P) - (∫ x, A x * B x ∂P) ^ 2 := by
        dsimp only [r]; field_simp [hApos.ne']; ring
      linarith
  rw [← Real.sqrt_mul hA2_nn]
  exact Real.abs_le_sqrt hcs_sq

private lemma mask_fiber_log_eq_general {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (ξ : Fin n → Bool) (ψ : (Fin n → Ω) → ℝ) :
    let condMean (σ : Fin n → Ω) : ℝ := ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * ψ ς
    ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ * ψ σ * Real.log (condMean σ) =
      ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ * (condMean σ * Real.log (condMean σ)) := by
  classical
  intro condMean
  have hL := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Ω)))
    (t := (Finset.univ : Finset (Fin n → Option Ω))) (g := revealMask ξ)
    (fun _ _ => Finset.mem_univ _)
    (f := fun σ => partialConfigWeight bk g t σ * ψ σ * Real.log (condMean σ))).symm
  have hR := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Ω)))
    (t := (Finset.univ : Finset (Fin n → Option Ω))) (g := revealMask ξ)
    (fun _ _ => Finset.mem_univ _)
    (f := fun σ => partialConfigWeight bk g t σ * (condMean σ * Real.log (condMean σ)))).symm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun m _ => ?_
  let Fm := Finset.univ.filter fun σ : Fin n → Ω => revealMask ξ σ = m
  let Zm : ℝ := ∑ σ ∈ Fm, partialConfigWeight bk g t σ
  have hfilt_eq : ∀ σ ∈ Fm,
      Finset.univ.filter (fun ς : Fin n → Ω => ∀ v, ξ v = true → ς v = σ v) = Fm := fun σ hσ => by
    have hm : revealMask ξ σ = m := (Finset.mem_filter.mp hσ).2
    ext ς; simp only [Fm, Finset.mem_filter, Finset.mem_univ, true_and, ← hm, funext_iff,
      revealMask]
    exact ⟨fun h v => by by_cases hv : ξ v = true <;> simp [hv, h v],
      fun h v hv => by simpa [hv] using h v⟩
  by_cases hZ0 : Zm = 0
  · have hzero : ∀ σ ∈ Fm, partialConfigWeight bk g t σ = 0 := fun σ hσ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hk.partialConfigWeight_nonneg g τ).mp hZ0 σ hσ
    rw [Finset.sum_eq_zero fun σ hσ => by simp [hzero σ hσ],
      Finset.sum_eq_zero fun σ hσ => by simp [hzero σ hσ]]
  · let xm : ℝ := (∑ ς ∈ Fm, partialConfigWeight bk g t ς * ψ ς) / Zm
    have hconst : ∀ σ ∈ Fm, condMean σ = xm := fun σ hσ => by
      have hpin : pinnedPartitionFn bk g t σ ξ = Zm := by
        unfold pinnedPartitionFn; rw [hfilt_eq σ hσ]
      dsimp only [condMean]; unfold pinnedGibbsProb
      simp only [hpin, hZ0, ↓reduceIte, ite_mul, zero_mul, ← Finset.sum_filter, hfilt_eq σ hσ,
        div_mul_eq_mul_div, ← Finset.sum_div]
      rfl
    have hL' : ∑ σ ∈ Fm, partialConfigWeight bk g t σ * ψ σ * Real.log (condMean σ) =
        (∑ σ ∈ Fm, partialConfigWeight bk g t σ * ψ σ) * Real.log xm := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ hσ => by rw [hconst σ hσ]
    have hR' : ∑ σ ∈ Fm, partialConfigWeight bk g t σ * (condMean σ * Real.log (condMean σ)) =
        Zm * (xm * Real.log xm) := by
      dsimp only [Zm]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ hσ => by rw [hconst σ hσ]
    have hnum : ∑ σ ∈ Fm, partialConfigWeight bk g t σ * ψ σ = Zm * xm := by
      dsimp only [xm]; exact (mul_div_cancel₀ _ hZ0).symm
    change ∑ σ ∈ Fm, _ = ∑ σ ∈ Fm, _
    rw [hL', hR', hnum]; ring

/-- Exact mask-fiber identity for edge insertion:
`∑ σ, w(g, σ) * M(σ (e 0).1, σ (e 1).1) * log x_e = ∑ σ, w(g, σ) * x_e * log x_e`. -/
theorem edge_mask_fiber_log_eq {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (ξ : Fin n → Bool) (e : Fin 2 → RegHalfEdge d n) :
    ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
        (bk.M (t : ℂ) (σ (e 0).1) (σ (e 1).1)).re *
        Real.log (edgeCondMean bk g t σ ξ e) =
      ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
        (edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e)) :=
  mask_fiber_log_eq_general hk g ξ (fun ς => (bk.M (t : ℂ) (ς (e 0).1) (ς (e 1).1)).re)

/-- Exact mask-fiber identity for revealed vertex addition (`b_new = true`, fixed spin `a`). -/
theorem vertex_mask_fiber_log_rev_eq {d n k l : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (ξ : Fin n → Bool) (e : Fin l → RegHalfEdge d n) (a : Ω) :
    ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ * vertexWeight bk t k l σ e a *
        Real.log (vertexCondMeanRev bk g t σ ξ k l e a) =
      ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
        (vertexCondMeanRev bk g t σ ξ k l e a *
          Real.log (vertexCondMeanRev bk g t σ ξ k l e a)) :=
  mask_fiber_log_eq_general hk g ξ (fun ς => vertexWeight bk t k l ς e a)

/-- Exact mask-fiber identity for unrevealed vertex addition (`b_new = false`, averaged over `a`).
-/
theorem vertex_mask_fiber_log_unrev_eq {d n k l : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (ξ : Fin n → Bool) (e : Fin l → RegHalfEdge d n) :
    ∑ σ : Fin n → Ω, ∑ a : Ω, partialConfigWeight bk g t σ * (bk.π (t : ℂ) a).re *
        vertexWeight bk t k l σ e a *
        Real.log (vertexCondMeanUnrev bk g t σ ξ k l e) =
      ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ *
        (vertexCondMeanUnrev bk g t σ ξ k l e *
          Real.log (vertexCondMeanUnrev bk g t σ ξ k l e)) := by
  let ψ : (Fin n → Ω) → ℝ := fun ς => ∑ a : Ω, (bk.π (t : ℂ) a).re * vertexWeight bk t k l ς e a
  have hcond : ∀ σ : Fin n → Ω, vertexCondMeanUnrev bk g t σ ξ k l e =
      ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * ψ ς := fun σ => by
    unfold vertexCondMeanUnrev vertexCondMeanRev
    simp_rw [ψ, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ς _ => Finset.sum_congr rfl fun a _ => by ring
  have hgen := mask_fiber_log_eq_general hk g ξ ψ
  simp_rw [← hcond] at hgen
  rw [← hgen]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [ψ, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

end EdgeIncrementAndReweighting

end Papers.arxiv_2610_40510
