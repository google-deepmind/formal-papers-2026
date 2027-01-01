module

/-
Formalization of Appendix A.3 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsEdgeResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Convergence of individual edge marginals

Color symmetry makes every diagonal entry of a two-point law equal, and every
off-diagonal entry in a given row equal. With uniform row sums, this equates
total variation from the uniform Bethe kernel to the error in the probability
of agreement. The preceding switch estimate controls exactly this statistic.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Filter Topology MeasureTheory
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {g : RegPairing d n}

/-- Uniform cavity message. -/
@[expose] noncomputable def uniform (hq : 2 ≤ q) : Simplex (Fin q) :=
  ⟨fun _ => 1 / q, fun _ => by positivity, by
    have hq0 : (0 : ℝ) < q := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hq0.ne']⟩

lemma kernel_uniform (hq : 2 ≤ q) (hb : 0 < β) (x : Fin q × Fin q) :
    pottsEdgeKernelPair β (uniform hq) (uniform hq) x =
      K β x.1 x.2 / ((q : ℝ) * ((q : ℝ) - 1 + β)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hc : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  change K β x.1 x.2 * (1 / (q : ℝ)) * (1 / (q : ℝ)) /
    (∑ a : Fin q, ∑ b, K β a b * (1 / (q : ℝ)) * (1 / (q : ℝ))) = _
  simp only [← sum_mul, sum_K, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma two_perm (d : ℕ) (G : SimpleGraph (Fin n)) (β : ℝ) (u v : Fin n)
    (π : Equiv.Perm (Fin q)) (a b : Fin q) :
    marginal2 (gibbsProb (pottsKernel d q) G β) u v a b =
      marginal2 (gibbsProb (pottsKernel d q) G β) u v (π a) (π b) := by
  refine sum_nbij (fun σ : Fin n → Fin q => π ∘ σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ.1, hσ.2]
  · intro σ _ τ _ h
    exact funext fun x => π.injective (congrFun h x)
  · intro τ hτ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hτ
    refine ⟨π.symm ∘ τ, ?_, funext fun x => π.apply_symm_apply (τ x)⟩
    simp [hτ.1, hτ.2]
  · intro σ _
    exact (gibbsProb_potts_comp_perm d q G β π σ).symm

private lemma two_row (ν : (Fin n → Fin q) → ℝ) (u v : Fin n) (a : Fin q) :
    ∑ b, marginal2 ν u v a b = marginal1 ν u a := by
  unfold marginal1
  rw [← sum_fiberwise_of_maps_to (g := fun σ : Fin n → Fin q => σ v) (t := univ)
    (fun _ _ => mem_univ _)]
  exact sum_congr rfl fun _ _ => sum_congr (by ext σ; simp) fun _ _ => rfl

private lemma abs_sum_eq {α : Type} (S : Finset α) (f : α → ℝ)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b) : ∑ a ∈ S, |f a| = |∑ a ∈ S, f a| := by
  rcases S.eq_empty_or_nonempty with hs | ⟨a, ha⟩
  · simp [hs]
  rw [sum_congr rfl (g := fun _ => |f a|) (fun b hb => congrArg abs (h b hb a ha)),
    sum_congr rfl (g := fun _ => f a) (fun b hb => h b hb a ha), sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (#S) : (0 : ℝ) ≤ #S)]

private lemma tv_diag (Δ : Fin q → Fin q → ℝ) (hrow : ∀ a, ∑ b, Δ a b = 0)
    (hperm : ∀ (π : Equiv.Perm (Fin q)) a b, Δ a b = Δ (π a) (π b)) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, |Δ a b| = |∑ a, Δ a a| := by
  have h (a) : ∑ b, |Δ a b| = 2 * |Δ a a| := by
    have hz := hrow a
    rw [← add_sum_erase _ _ (mem_univ a)] at hz ⊢
    rw [abs_sum_eq _ (Δ a), eq_neg_of_add_eq_zero_right hz, abs_neg, two_mul]
    intro b hb c hc
    have ha := (mem_erase.mp hb).1.symm
    have hc' := (mem_erase.mp hc).1.symm
    simpa only [Equiv.swap_apply_of_ne_of_ne ha hc', Equiv.swap_apply_left]
      using hperm (Equiv.swap b c) a b
  simp only [h, ← mul_sum, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_mul]
  exact abs_sum_eq univ (fun a => Δ a a) fun a _ b _ => by
    simpa using hperm (Equiv.swap a b) a a

private lemma tv_agreement (d : ℕ) (hq : 2 ≤ q) (hb : 0 < β)
    (G : SimpleGraph (Fin n)) (u v : Fin n) :
    tvDist (fun x => marginal2 (gibbsProb (pottsKernel d q) G β) u v x.1 x.2)
      (pottsEdgeKernelPair β (uniform hq) (uniform hq)) =
      |(∑ a, marginal2 (gibbsProb (pottsKernel d q) G β) u v a a) -
        β / ((q : ℝ) - 1 + β)| := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hc : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  let μ := gibbsProb (pottsKernel d q) G β
  let Δ (a b : Fin q) := marginal2 μ u v a b - K β a b / ((q : ℝ) * ((q : ℝ) - 1 + β))
  have hr (a) : ∑ b, Δ a b = 0 := by
    unfold Δ μ
    rw [sum_sub_distrib, two_row, marginal1_gibbsProb_potts _ (by omega), ← sum_div, sum_K]
    field_simp
    ring
  have hp (π : Equiv.Perm (Fin q)) (a b) : Δ a b = Δ (π a) (π b) := by
    unfold Δ μ
    rw [two_perm d G β u v π a b]
    simp only [K, EmbeddingLike.apply_eq_iff_eq]
  simp only [tvDist, kernel_uniform hq hb, Fintype.sum_prod_type]
  refine (tv_diag Δ hr hp).trans ?_
  unfold Δ μ
  rw [sum_sub_distrib]
  simp only [K, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 2
  field_simp

private noncomputable def slope (q : ℕ) (β : ℝ) : ℝ :=
  ((q : ℝ) - 1 + β) * (1 - β) / ((q : ℝ) * β)

private lemma slope_pos (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1) : 0 < slope q β := by
  have hc : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  exact div_pos (mul_pos hc (sub_pos.mpr hb1)) (by positivity)

private lemma reciprocal_eq (hq : 2 ≤ q) (hb : 0 < β) (x : Fin q × Fin q) :
    reciprocal β x - 1 = slope q β * ((if x.1 = x.2 then 1 else 0) - β / ((q : ℝ) - 1 + β)) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hc : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  unfold reciprocal K slope
  split <;> field_simp <;> ring

private lemma response_diag (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (g : RegPairing d n) (i : RegHalfEdge d n) :
    responseError q β g i = slope q β *
      |(∑ a, marginal2 (prob q β g) i.1 (g i).1 a a) - β / ((q : ℝ) - 1 + β)| := by
  let μ := prob q β g
  let f (σ : Fin n → Fin q) : ℝ := if σ i.1 = σ (g i).1 then 1 else 0
  have he : ∑ σ, μ σ * f σ = ∑ a, marginal2 μ i.1 (g i).1 a a := by
    simp only [f, mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [← sum_fiberwise_of_maps_to (g := fun σ : Fin n → Fin q => σ i.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun a _ => sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩
  have hs : ∑ σ, μ σ = 1 := prob_sum hq hb g
  have h : (∑ σ, μ σ * reciprocal β (edgeColors g σ i)) - 1 =
      slope q β * ((∑ a, marginal2 μ i.1 (g i).1 a a) - β / ((q : ℝ) - 1 + β)) := by
    calc
      _ = ∑ σ, μ σ * (reciprocal β (edgeColors g σ i) - 1) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hs]
      _ = slope q β * ∑ σ, μ σ * (f σ - β / ((q : ℝ) - 1 + β)) := by
        rw [mul_sum]
        exact sum_congr rfl fun σ _ => by rw [reciprocal_eq hq hb, mul_left_comm]; rfl
      _ = _ := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, he]
  rw [responseError, h, abs_mul, abs_of_pos (slope_pos hq hb hb1)]

/-- Mean total variation of directed edge marginals from the Bethe prediction
with two uniform messages. -/
@[expose] noncomputable def edgeTV (d : ℕ) (hq : 2 ≤ q) (β : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  (1 / (#(dirEdgeFinset G) : ℝ)) * ∑ p ∈ dirEdgeFinset G,
    tvDist (fun x => marginal2 (gibbsProb (pottsKernel d q) G β) p.1 p.2 x.1 x.2)
      (pottsEdgeKernelPair β (uniform hq) (uniform hq))

private lemma mem_edge {G : SimpleGraph (Fin n)} {p : Fin n × Fin n} :
    p ∈ dirEdgeFinset G ↔ G.Adj p.1 p.2 := by simp [dirEdgeFinset]

private lemma stubs_sum (hg : SimpleGraph.IsSimplePairing g) (f : Fin n × Fin n → ℝ) :
    (∑ p ∈ dirEdgeFinset (SimpleGraph.pairingToSimpleGraph g), f p) =
      ∑ i, f (i.1, (g i).1) := by
  symm
  refine sum_nbij (fun i : RegHalfEdge d n => (i.1, (g i).1)) ?_ ?_ ?_ fun _ _ => rfl
  · intro i _
    exact mem_edge.mpr (hg.pairingToSimpleGraph_adj.mpr ⟨i.2, rfl⟩)
  · intro i _ j _ h
    exact hg.eq_of_fst_eq (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨u, v⟩ huv
    obtain ⟨h, hh⟩ := hg.pairingToSimpleGraph_adj.mp (mem_edge.mp huv)
    exact ⟨⟨u, h⟩, mem_univ _, Prod.ext rfl hh⟩

private lemma edgeTV_eq (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (hg : SimpleGraph.IsSimplePairing g) :
    edgeTV d hq β (SimpleGraph.pairingToSimpleGraph g) =
      (slope q β)⁻¹ * ((∑ i, responseError q β g i) / ((d * n : ℕ) : ℝ)) := by
  rw [edgeTV, card_dirEdgeFinset_of_mem_prescribedDegreeSet
    hg.pairingToSimpleGraph_mem_prescribedDegreeSet, stubs_sum hg]
  simp only [tv_agreement d hq hb]
  simp only [← prob_eq_gibbs hq hb hg, response_diag hq hb hb1,
    ← mul_sum]
  rw [← mul_div_assoc, inv_mul_cancel_left₀ (slope_pos hq hb hb1).ne', one_div, ← div_eq_inv_mul]

/-- Geometric replica symmetry implies the edge approximation of Appendix A.3
for a single state with uniform cavity messages. -/
theorem edgeTV_limit (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => ∫ G, edgeTV d hq β G ∂rrgMeasure d n) (admissibleFilter d) (𝓝 0) := by
  have ht := (response_limit hd hq hb hb1.le hrs).const_mul (slope q β)⁻¹
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [integral_rrgMeasure_eq_avg_simplePairings, ← mean_scale, mean]
  exact congrArg (_ * ·) (sum_congr rfl fun g hg => (edgeTV_eq hq hb hb1 (mem_simple.mp hg)).symm)

end Papers.arxiv_2610_40510.PottsEntropy
