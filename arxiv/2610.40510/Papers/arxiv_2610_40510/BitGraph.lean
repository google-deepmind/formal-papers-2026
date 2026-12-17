module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitData
public import Papers.arxiv_2610_40510.PatelRegts

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup

/-!
# Correctness of the graph encoding and the induced subgraph calculations

The proofs identify the vertices indexed by a list, the subsets indexed by binary masks and the
colourings indexed by base-`q` digits. The ordered test on endpoints makes the edge count agree
with the unordered edges of a simple graph.
-/

public section

namespace Papers.arxiv_2610_40510.BitCounting

variable {n : ℕ}

/-- One bit per ordered pair of vertices, in row-major order. -/
@[expose] def matrixBits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  (List.range (n * n)).map fun i =>
    if h : i / n < n ∧ i % n < n then decide (G.Adj ⟨_, h.1⟩ ⟨_, h.2⟩) else false

@[simp] lemma matrixBits_length (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (matrixBits G).length = n * n := by simp [matrixBits]

@[simp] lemma matrixBits_order (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    gOrder (matrixBits G) = n := by simp [gOrder, Nat.sqrt_eq]

@[simp] lemma matrixBits_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    gAdj (matrixBits G) u v = true ↔ G.Adj u v := by
  have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
  have hi : u.val * n + v.val < n * n :=
    (Nat.add_lt_add_left v.isLt _).trans_le (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n u.isLt)
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  rw [gAdj, matrixBits_order, List.getD_eq_getElem?_getD, matrixBits, List.getElem?_map,
    List.getElem?_range hi]
  simp [hdiv, hmod, u.isLt, v.isLt]

/-- The canonical increasing list for a vertex set. -/
@[expose] def vertices (S : Finset (Fin n)) : List ℕ :=
  (List.range n).filter fun i => decide (i ∈ S.image Fin.val)

lemma nodup_vertices (S : Finset (Fin n)) : (vertices S).Nodup :=
  List.nodup_range.filter _

lemma mem_vertices_iff {S : Finset (Fin n)} {i : ℕ} :
    i ∈ vertices S ↔ ∃ u ∈ S, u.val = i := by
  simp only [vertices, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_image]
  exact ⟨And.right, fun h => ⟨by obtain ⟨u, _, rfl⟩ := h; exact u.isLt, h⟩⟩

@[simp] lemma mem_vertices {S : Finset (Fin n)} {u : Fin n} : u.val ∈ vertices S ↔ u ∈ S := by
  rw [mem_vertices_iff]
  exact ⟨fun ⟨_, h, he⟩ => Fin.ext he ▸ h, fun h => ⟨u, h, rfl⟩⟩

@[simp] lemma length_vertices (S : Finset (Fin n)) : (vertices S).length = S.card := by
  have he : (vertices S).toFinset = S.image Fin.val := by
    ext i; simp only [List.mem_toFinset, mem_vertices_iff, Finset.mem_image]
  rw [← List.toFinset_card_of_nodup (nodup_vertices S), he,
    Finset.card_image_of_injective _ Fin.val_injective]

lemma vertices_injective : Function.Injective (vertices (n := n)) := by
  intro S T h
  ext u
  rw [← mem_vertices, h, mem_vertices]

@[simp] lemma vertices_singleton (v : Fin n) : vertices {v} = [v.val] := by
  have h : (vertices {v}).length = 1 := by simp
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp h
  have hv : v.val ∈ vertices {v} := by simp
  rw [hi, List.mem_singleton] at hv
  rw [hi, hv]

lemma vertices_ext {S : Finset (Fin n)} {f : ℕ → Bool}
    (h : ∀ u : Fin n, f u.val = true ↔ u ∈ S) :
    (List.range n).filter f = vertices S := by
  apply List.filter_congr
  intro i hi
  let u : Fin n := ⟨i, List.mem_range.mp hi⟩
  apply Bool.eq_iff_iff.mpr
  rw [h u, decide_eq_true_eq, Finset.mem_image, ← mem_vertices, mem_vertices_iff]

lemma vertices_insert (S : Finset (Fin n)) (v : Fin n) :
    gInsert n v.val (vertices S) = vertices (insert v S) := by
  apply vertices_ext
  intro u
  simp [Fin.ext_iff]

private def vertexIndex (T : Finset (Fin n)) (v : T) : Fin (vertices T).length :=
  ⟨(vertices T).idxOf v.val.val, List.idxOf_lt_length_iff.mpr (mem_vertices.mpr v.property)⟩

private noncomputable def indexEquiv (T : Finset (Fin n)) : T ≃ Fin (vertices T).length :=
  Equiv.ofBijective (vertexIndex T) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro u v h
    exact Subtype.ext (Fin.ext ((List.idxOf_inj (mem_vertices.mpr u.property)).mp
      (congrArg Fin.val h))))

private noncomputable def colorings (T : Finset (Fin n)) (q : ℕ) :
    Fin (q ^ (vertices T).length) ≃ (T → Fin q) :=
  finFunctionFinEquiv.symm.trans ((indexEquiv T).symm.arrowCongr (Equiv.refl _))

private lemma colorings_apply {T : Finset (Fin n)} {q : ℕ} (c : Fin (q ^ (vertices T).length))
    (u : T) : (colorings T q c u).val = digit q ((vertices T).idxOf u.val.val) c.val := rfl

private def mask (T : Finset (Fin n)) (c : ℕ) : Finset (Fin n) :=
  T.filter fun u => digit 2 ((vertices T).idxOf u.val) c = 1

private lemma gSub_vertices (T : Finset (Fin n)) (c : ℕ) :
    gSub (vertices T) c = vertices (mask T c) := by
  unfold gSub
  conv_lhs => arg 2; rw [vertices]
  rw [List.filter_filter]
  apply vertices_ext
  intro u
  have he : u.val ∈ T.image Fin.val ↔ u ∈ T := by
    rw [Finset.mem_image, ← mem_vertices, mem_vertices_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, he, beq_iff_eq, mask, Finset.mem_filter]
  exact and_comm

private noncomputable def subsetEquiv (T : Finset (Fin n)) :
    Fin (2 ^ (vertices T).length) ≃ ↥T.powerset :=
  Equiv.ofBijective (fun c => ⟨mask T c.val,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powerset, length_vertices]⟩
    intro a b h
    have he : mask T a.val = mask T b.val := congrArg Subtype.val h
    apply (colorings T 2).injective
    funext u
    have hiff := Finset.ext_iff.mp he u.val
    simp only [mask, Finset.mem_filter, u.property, true_and] at hiff
    have hzero : (colorings T 2 a u).val = 1 ↔ (colorings T 2 b u).val = 1 := hiff
    apply Fin.ext
    omega)

lemma sum_range_list {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

lemma sum_one_to {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    ((List.range k).map fun j => f (j + 1)).sum = ∑ j ∈ Finset.Icc 1 k, f j := by
  rw [sum_range_list, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]

lemma sum_subsets {R : Type*} [AddCommMonoid R] (T : Finset (Fin n)) {K : ℕ}
    (hK : 2 ^ T.card ≤ K) (f : List ℕ → R) :
    ((List.range (min K (2 ^ (vertices T).length))).map fun i => f (gSub (vertices T) i)).sum =
      ∑ U ∈ T.powerset, f (vertices U) := by
  rw [min_eq_right (by simpa using hK), sum_range_list, Finset.sum_range,
    ← Finset.sum_attach T.powerset]
  exact Fintype.sum_equiv (subsetEquiv T) _ _ fun c => congrArg f (gSub_vertices T c.val)

lemma get_range_map {R : Type*} (f : ℕ → R) (d : R) {m j : ℕ} (hj : j ≤ m) :
    ((List.range (m + 1)).map f).getD j d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hj)]
  rfl

private lemma gPairs_eq (T : List ℕ) : gPairs T = T ×ˢ T := rfl

private lemma gIndependent_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) :
    gIndependent (matrixBits G) (vertices T) = true ↔ ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v := by
  rw [gIndependent, gPairs_eq, List.all_eq_true]
  constructor
  · intro h u hu v hv
    have := h (u.val, v.val) (List.mem_product.mpr ⟨mem_vertices.mpr hu, mem_vertices.mpr hv⟩)
    intro ha
    rw [(matrixBits_adj G u v).mpr ha] at this
    contradiction
  · rintro h ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := List.mem_product.mp hij
    obtain ⟨u, hu, rfl⟩ := mem_vertices_iff.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_vertices_iff.mp hj
    have ht : ¬gAdj (matrixBits G) u.val v.val = true := mt (matrixBits_adj G u v).mp (h u hu v hv)
    rw [Bool.eq_false_iff.mpr ht]; rfl

private lemma countP_sum {α : Type} (p : α → Bool) (L : List α) :
    L.countP p = (L.map fun x => if p x then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x l ih => simp [List.countP_cons, ih, Nat.add_comm]

lemma hcList_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) {K m j : ℕ} (hK : 2 ^ T.card ≤ K) (hj : j ≤ m) :
    ((hcList (matrixBits G) (vertices T) m K).getD j 0 : ℚ) = hcSubCoeffs G T j := by
  rw [hcList, get_range_map _ _ hj, Int.cast_natCast, countP_sum, hcSubCoeffs]
  have he := sum_subsets T hK (fun L =>
    if gIndependent (matrixBits G) L && L.length == j then 1 else (0 : ℕ))
  rw [he]
  simp only [Bool.and_eq_true, gIndependent_iff, beq_iff_eq, length_vertices, Finset.sum_boole]
  simp

private lemma monoCount_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) {q : ℕ} (c : Fin (q ^ (vertices T).length)) :
    gMono (matrixBits G) (vertices T) q c.val =
      (G.edgeFinset.filter fun e =>
        (∀ u ∈ e, u ∈ T) ∧ edgeMonoOnSub (colorings T q c) e = true).card := by
  classical
  let check := fun e : ℕ × ℕ =>
    decide (e.1 < e.2) && gAdj (matrixBits G) e.1 e.2 &&
      digit q ((vertices T).idxOf e.1) c.val == digit q ((vertices T).idxOf e.2) c.val
  let F := ((vertices T ×ˢ vertices T).filter check).toFinset
  let E := G.edgeFinset.filter fun e =>
    (∀ u ∈ e, u ∈ T) ∧ edgeMonoOnSub (colorings T q c) e = true
  have he : ∀ (u v : Fin n), s(u, v) ∈ E ↔ G.Adj u v ∧ u ∈ T ∧ v ∈ T ∧
      digit q ((vertices T).idxOf u.val) c.val = digit q ((vertices T).idxOf v.val) c.val := by
    intro u v
    simp only [E, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨ha, h, hm⟩
      have hu := h u (Sym2.mem_mk_left _ _)
      have hv := h v (Sym2.mem_mk_right _ _)
      exact ⟨ha, hu, hv, congrArg Fin.val ((edgeMonoOnSub_mk _ hu hv).mp hm)⟩
    · rintro ⟨ha, hu, hv, hm⟩
      exact ⟨ha, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption,
        (edgeMonoOnSub_mk _ hu hv).mpr (Fin.ext hm)⟩
  have hf : ∀ p, p ∈ F ↔ ∃ u v : Fin n, p = (u.val, v.val) ∧ u < v ∧ s(u, v) ∈ E := by
    rintro ⟨i, j⟩
    simp only [F, List.mem_toFinset, List.mem_filter, List.mem_product, check, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨hi, hj⟩, ⟨hlt, ha⟩, hcol⟩
      obtain ⟨u, hu, rfl⟩ := mem_vertices_iff.mp hi
      obtain ⟨v, hv, rfl⟩ := mem_vertices_iff.mp hj
      exact ⟨u, v, rfl, hlt, (he u v).mpr ⟨(matrixBits_adj G u v).mp ha, hu, hv, hcol⟩⟩
    · rintro ⟨u, v, hp, hlt, h⟩
      cases hp
      obtain ⟨ha, hu, hv, hc⟩ := (he u v).mp h
      exact ⟨⟨mem_vertices.mpr hu, mem_vertices.mpr hv⟩, ⟨hlt, (matrixBits_adj G u v).mpr ha⟩, hc⟩
  have hchoice : ∀ p : ℕ × ℕ, p ∈ F →
      ∃ u v : Fin n, p = (u.val, v.val) ∧ u < v ∧ s(u, v) ∈ E := fun p => (hf p).mp
  choose u v huv using hchoice
  rw [gMono, gPairs_eq, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (((nodup_vertices T).product (nodup_vertices T)).filter _)]
  change F.card = E.card
  refine Finset.card_bij (fun p hp => s(u p hp, v p hp)) (fun p hp => (huv p hp).2.2) ?_ ?_
  · intro a ha b hb hab
    obtain ⟨ea, la, _⟩ := huv a ha
    obtain ⟨eb, lb, _⟩ := huv b hb
    rcases Sym2.eq_iff.mp hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ea.trans ((congrArg₂ Prod.mk (congrArg Fin.val h₁) (congrArg Fin.val h₂)).trans eb.symm)
    · rw [h₁, h₂] at la
      exact (lt_asymm la lb).elim
  · have ordered : ∀ x y : Fin n, x < y → s(x, y) ∈ E →
        ∃ p, ∃ hp : p ∈ F, s(u p hp, v p hp) = s(x, y) := by
      intro x y hlt h
      have hp := (hf (x.val, y.val)).mpr ⟨x, y, rfl, hlt, h⟩
      refine ⟨_, hp, ?_⟩
      have hh := (huv _ hp).1.symm
      exact congrArg₂ (fun i j => s(i, j)) (Fin.ext (congrArg Prod.fst hh))
        (Fin.ext (congrArg Prod.snd hh))
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      rcases lt_or_gt_of_ne ((he x y).mp h).1.ne with hxy | hyx
      · exact ordered x y hxy h
      · rw [Sym2.eq_swap] at h ⊢
        exact ordered y x hyx h

lemma pottsList_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) {K m j q : ℕ} (hK : q ^ T.card ≤ K) (hj : j ≤ m) :
    ((q ^ (vertices T).length : ℕ) : ℚ)⁻¹ *
        ((pottsList q (matrixBits G) (vertices T) m K).getD j 0 : ℚ) =
      pottsSubCoeffs G q T j := by
  rw [pottsList, get_range_map _ _ hj, min_eq_right (by simpa using hK), sum_range_list,
    Finset.sum_range, Int.cast_sum, pottsSubCoeffs, Nat.cast_pow]
  congr 1
  · rw [length_vertices]
  · refine Fintype.sum_equiv (colorings T q) _ _ fun c => ?_
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      monoCount_spec G T c]

/-! ### Exact evaluation when enumeration fits the Taylor budget -/

/-- Sum over the first `K` masks, with a weight only for independent sets. -/
@[expose] def hcDirect (A : List Bool) (t : ℚ) (K : ℕ) : ℚ :=
  ((List.range K).map fun c =>
    let I := gSub (List.range (gOrder A)) c
    if gIndependent A I then t ^ I.length else 0).sum

/-- Sum over the first `K` base-`q` colorings. -/
@[expose] def pottsDirect (q : ℕ) (A : List Bool) (β : ℚ) (K : ℕ) : ℚ :=
  ((List.range K).map fun c => β ^ gMono A (List.range (gOrder A)) q c).sum

private lemma vertices_univ : vertices (Finset.univ : Finset (Fin n)) = List.range n := by
  rw [vertices, List.filter_eq_self]
  intro i hi
  exact decide_eq_true <| Finset.mem_image.mpr
    ⟨⟨i, List.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩

theorem hcDirect_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℚ) :
    hcDirect (matrixBits G) t (2 ^ n) = hardcoreFugacityZ G t := by
  classical
  have h := sum_subsets (Finset.univ : Finset (Fin n)) (K := 2 ^ n) (by simp)
    (fun I => if gIndependent (matrixBits G) I then t ^ I.length else 0)
  have hind (I : Finset (Fin n)) :
      gIndependent (matrixBits G) (vertices I) = true ↔ I ∈ G.indepFinsets := by
    rw [gIndependent_iff, SimpleGraph.mem_indepFinsets]
    constructor
    · exact fun h _ hu _ hv _ => h _ hu _ hv
    · exact fun h u hu v hv hadj => h hu hv hadj.ne hadj
  rw [vertices_univ, List.length_range, min_self] at h
  rw [hcDirect, matrixBits_order, h, hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def]
  simp only [hind, length_vertices, Finset.powerset_univ, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.prod_const]

theorem pottsDirect_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ) (β : ℚ) :
    pottsDirect q (matrixBits G) β (q ^ n) = pottsZ G q β := by
  classical
  let T : Finset (Fin n) := Finset.univ
  let e : (T → Fin q) ≃ (Fin n → Fin q) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl _)
  have hn : n = (vertices T).length := by simp [T]
  rw [pottsDirect, matrixBits_order, ← vertices_univ, sum_range_list]
  conv_lhs => arg 1; rw [hn]
  rw [Finset.sum_range, pottsZ]
  convert Fintype.sum_equiv ((colorings T q).trans e)
    (fun c => β ^ gMono (matrixBits G) (vertices T) q c.val)
    (fun σ => β ^ monoEdgeCountOn G Finset.univ σ) fun c => ?_
  rw [monoCount_spec G T c]
  congr 1
  unfold monoEdgeCountOn
  congr 1
  ext a
  induction a using Sym2.ind with
  | _ u v => simp [edgeMonoOnSub, isMonoEdge, T, e]

end Papers.arxiv_2610_40510.BitCounting
