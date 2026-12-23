module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsProfileEntropy
public import Papers.arxiv_2610_40510.ProfileMoments
public import Papers.arxiv_2610_40510.PottsCavityCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive Potts weights and switches

Use the oriented edge counts to represent physical weights on pairings. The Gibbs law
on simple pairings is the canonical law of the paper, since the deterministic normalization
cancels. Switching preserves the weight whenever the two tail colors agree.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {g : RegPairing d n}

/-- Boltzmann weight of a single edge. -/
@[expose] noncomputable def K (β : ℝ) (a b : Fin q) : ℝ := if a = b then β else 1

lemma K_bounds (hb : 0 < β) (hb1 : β ≤ 1) (a b : Fin q) :
    β ≤ K β a b ∧ K β a b ≤ 1 ∧ 0 < K β a b := by
  unfold K
  split <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Weight of a spin assignment with specified oriented edge counts. -/
@[expose] noncomputable def profileWeight (β : ℝ) (E : Fin q → Fin q → ℕ) : ℝ :=
  β ^ ((∑ a, E a a) / 2)

/-- Physical weight on a configuration-model pairing. -/
@[expose] noncomputable def weight (β : ℝ) (g : RegPairing d n) (σ : Fin n → Fin q) : ℝ :=
  profileWeight β (spinProfile σ g).2

/-- Partition function at positive temperature in real arithmetic. -/
@[expose] noncomputable def Z (q : ℕ) (β : ℝ) (g : RegPairing d n) : ℝ :=
  ∑ σ : Fin n → Fin q, weight β g σ

/-- Distribution on spins given a pairing. -/
@[expose] noncomputable def prob (q : ℕ) (β : ℝ) (g : RegPairing d n) (σ : Fin n → Fin q) : ℝ :=
  weight β g σ / Z q β g

lemma weight_pos (hb : 0 < β) (g : RegPairing d n) (σ : Fin n → Fin q) : 0 < weight β g σ :=
  pow_pos hb _

lemma Z_pos (hq : 2 ≤ q) (hb : 0 < β) (g : RegPairing d n) : 0 < Z q β g := by
  have : NeZero q := ⟨by omega⟩
  exact sum_pos (fun _ _ => weight_pos hb _ _) univ_nonempty

lemma prob_pos (hq : 2 ≤ q) (hb : 0 < β) (g : RegPairing d n) (σ : Fin n → Fin q) :
    0 < prob q β g σ := div_pos (weight_pos hb _ _) (Z_pos hq hb g)

lemma prob_sum (hq : 2 ≤ q) (hb : 0 < β) (g : RegPairing d n) :
    ∑ σ, prob q β g σ = 1 := by
  simp only [prob, ← sum_div]
  exact div_self (Z_pos hq hb g).ne'

lemma sum_diag (hg : SimpleGraph.IsPairing g) (σ : Fin n → Fin q) :
    ∑ a, (spinProfile σ g).2 a a = 2 * pottsMonoCountPairing g σ := by
  simp only [spinProfile, halfEdgeEdgeCount, card_filter]
  rw [sum_comm, two_mul_pottsMonoCountPairing hg]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_and, eq_comm]

lemma weight_eq (hg : SimpleGraph.IsPairing g) (σ : Fin n → Fin q) :
    weight β g σ = β ^ pottsMonoCountPairing g σ := by
  simp [weight, profileWeight, sum_diag hg]

lemma Z_eq (hg : SimpleGraph.IsPairing g) (q : ℕ) (β : ℝ) :
    Z q β g = (pottsPartitionFnPairing g q (β : ℂ)).re := by
  simp [Z, pottsPartitionFnPairing, Complex.re_sum, ← Complex.ofReal_pow, weight_eq hg]

lemma Z_relabel (q : ℕ) (β : ℝ) (π : Equiv.Perm (Fin n)) (g : RegPairing d n) :
    Z q β (actPairing π g) = Z q β g := by
  symm
  let e : Equiv.Perm (Fin n → Fin q) :=
    ⟨actColoring π, actColoring π.symm, fun _ => by ext; simp [actColoring],
      fun _ => by ext; simp [actColoring]⟩
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  change weight β g σ = weight β (actPairing π g) (actColoring π σ)
  rw [weight, weight, actPairing_spinProfile]

lemma prob_eq_gibbs (hq : 2 ≤ q) (hb : 0 < β) (hg : SimpleGraph.IsSimplePairing g) :
    prob q β g = gibbsProb (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph g) β := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hu : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have huC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  let c := (1 / (q : ℝ)) ^ n * ((q : ℝ) / ((q : ℝ) - 1 + β)) ^ #(pairingEdges g)
  have hc : 0 < c := by unfold c; positivity
  have hw (σ : Fin n → Fin q) : (normConfigWeight (pottsKernel d q)
      (SimpleGraph.pairingToSimpleGraph g) (β : ℂ) σ).re = c * weight β g σ := by
    have he : normConfigWeight (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph g)
        (β : ℂ) σ = ((c * weight β g σ : ℝ) : ℂ) := by
      rw [← normConfigWeightPairing_eq_of_isSimplePairing _ hg,
        normConfigWeightPairing_potts d (by omega) g huC, weight_eq hg.1]
      simp [c]
    rw [he, Complex.ofReal_re]
  have hz : (normPartitionFn (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph g)
      (β : ℂ)).re = c * Z q β g := by
    simp only [normPartitionFn, Complex.re_sum, hw, Z, mul_sum]
  funext σ
  rw [gibbsProb, hw, hz, ite_eq_right (mul_pos hc (Z_pos hq hb g)).ne', mul_div_mul_left _ _ hc.ne']
  rfl

variable {i j : RegHalfEdge d n}

private lemma switch_counts (hg : SimpleGraph.IsPairing g) (hij : i ≠ j) (hi : g i ≠ j)
    (f : RegHalfEdge d n → RegHalfEdge d n → ℕ) :
    (∑ x, f x (switchPairing g i j x)) +
        (f i (g i) + f j (g j) + f (g i) i + f (g j) j) =
      (∑ x, f x (g x)) + (f i (g j) + f j (g i) + f (g i) j + f (g j) i) := by
  let S := ({i, j, g i, g j} : Finset (RegHalfEdge d n))
  have hj : i ≠ g j := fun h => hi (by rw [h, hg.apply_apply])
  have h1 : i ∉ ({j, g i, g j} : Finset (RegHalfEdge d n)) :=
    by simp [hij, (hg.apply_ne i).symm, hj]
  have h2 : j ∉ ({g i, g j} : Finset (RegHalfEdge d n)) :=
    by simp [hi.symm, (hg.apply_ne j).symm]
  obtain ⟨ha, hb, hc, hd, he⟩ := switchPairing_apply hg hi
  have hrest : ∑ x ∈ univ \ S, f x (switchPairing g i j x) = ∑ x ∈ univ \ S, f x (g x) := by
    refine sum_congr rfl fun x hx => ?_
    simp only [S, mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hx
    rw [he x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
  rw [← sum_sdiff (subset_univ S) (f := fun x => f x (switchPairing g i j x)),
    ← sum_sdiff (subset_univ S) (f := fun x => f x (g x)), hrest]
  simp only [S, sum_insert h1, sum_insert h2, sum_pair (g.injective.ne hij),
    hg.apply_apply, ha, hb, hc, hd]
  omega

lemma switch_weight (hg : SimpleGraph.IsPairing g) (hi : g i ≠ j)
    (σ : Fin n → Fin q) (β : ℝ) :
    weight β (switchPairing g i j) σ * (K β (σ i.1) (σ (g i).1) * K β (σ j.1) (σ (g j).1)) =
      weight β g σ * (K β (σ i.1) (σ (g j).1) * K β (σ j.1) (σ (g i).1)) := by
  by_cases hij : i = j
  · subst j; rw [show switchPairing g i i = g from Equiv.ext fun x => by simp [switchPairing]]
  have hg' := (isPairing_switchPairing_iff g i j).mpr hg
  let f := fun x y : RegHalfEdge d n => if σ x.1 = σ y.1 then (1 : ℕ) else 0
  have h := switch_counts hg hij hi f
  have hs (x y) : f x y = f y x := by simp [f, eq_comm]
  rw [← show 2 * pottsMonoCountPairing (switchPairing g i j) σ =
        ∑ x, f x (switchPairing g i j x) from two_mul_pottsMonoCountPairing hg' σ,
    ← show 2 * pottsMonoCountPairing g σ = ∑ x, f x (g x) from two_mul_pottsMonoCountPairing hg σ,
    hs (g i) i, hs (g j) j, hs (g i) j, hs (g j) i] at h
  have hk (x y : RegHalfEdge d n) : K β (σ x.1) (σ y.1) = β ^ f x y := by
    simp only [K, f]; split <;> simp
  simp only [weight_eq hg', weight_eq hg, hk, ← pow_add]
  exact congrArg (β ^ ·) (by omega : pottsMonoCountPairing (switchPairing g i j) σ +
    (f i (g i) + f j (g j)) = pottsMonoCountPairing g σ + (f i (g j) + f j (g i)))

lemma switch_freq (hg : SimpleGraph.IsPairing g) (hi : g i ≠ j)
    (σ : Fin n → Fin q) (a b : Fin q) :
    |edgeColorFreq (switchPairing g i j) σ a b - edgeColorFreq g σ a b| ≤
      4 / ((d * n : ℕ) : ℝ) := by
  by_cases hij : i = j
  · subst j
    rw [show switchPairing g i i = g from Equiv.ext fun x => by simp [switchPairing],
      sub_self, abs_zero]
    positivity
  let f := fun x y : RegHalfEdge d n => if σ x.1 = a ∧ σ y.1 = b then (1 : ℕ) else 0
  have h := switch_counts hg hij hi f
  have h1 (x y) : f x y ≤ 1 := by unfold f; split <;> simp
  have h2 : (∑ x, f x (switchPairing g i j x)) ≤ (∑ x, f x (g x)) + 4 := by
    have := h1 i (g j); have := h1 j (g i); have := h1 (g i) j; have := h1 (g j) i
    omega
  have h3 : (∑ x, f x (g x)) ≤ (∑ x, f x (switchPairing g i j x)) + 4 := by
    have := h1 i (g i); have := h1 j (g j); have := h1 (g i) i; have := h1 (g j) j
    omega
  unfold edgeColorFreq halfEdgeEdgeCount
  have he : |((d * n : ℕ) : ℝ)| = ((d * n : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [← sub_div, abs_div, he]
  refine div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (by positivity)
  · rw [sub_le_iff_le_add', card_filter, card_filter]
    exact_mod_cast h2
  · rw [sub_le_iff_le_add', card_filter, card_filter]
    exact_mod_cast h3

lemma switch_weight_same (hb : 0 < β) (hb1 : β ≤ 1)
    (hg : SimpleGraph.IsPairing g) {σ : Fin n → Fin q} (he : σ i.1 = σ j.1) :
    weight β (switchPairing g i j) σ = weight β g σ := by
  by_cases hi : g i = j
  · rw [switchPairing_eq_self_of_apply hg hi]
  have h := switch_weight hg hi σ β
  rw [he, mul_comm (K β (σ j.1) (σ (g j).1))] at h
  exact mul_right_cancel₀
    (mul_pos (K_bounds hb hb1 _ _).2.2 (K_bounds hb hb1 _ _).2.2).ne' h

lemma switch_Z_lower (q : ℕ) (hb : 0 < β) (hb1 : β ≤ 1)
    (hg : SimpleGraph.IsPairing g) (i j : RegHalfEdge d n) :
    Z q β (switchPairing g i j) * (β * β) ≤ Z q β g := by
  rw [Z, Z, sum_mul]
  refine sum_le_sum fun σ _ => ?_
  have hm (x y : Fin q) (z w : Fin q) :
      β * β ≤ K β x y * K β z w ∧ K β x y * K β z w ≤ 1 :=
    ⟨mul_le_mul (K_bounds hb hb1 _ _).1 (K_bounds hb hb1 _ _).1 hb.le
      (K_bounds hb hb1 _ _).2.2.le, (mul_le_of_le_one_right (K_bounds hb hb1 x y).2.2.le
      (K_bounds hb hb1 z w).2.1).trans (K_bounds hb hb1 x y).2.1⟩
  by_cases hi : g i = j
  · rw [switchPairing_eq_self_of_apply hg hi]
    exact mul_le_of_le_one_right (weight_pos hb _ _).le
      ((mul_le_of_le_one_right hb.le hb1).trans hb1)
  refine (mul_le_mul_of_nonneg_left
    (hm (σ i.1) (σ (g i).1) (σ j.1) (σ (g j).1)).1 (weight_pos hb _ _).le).trans ?_
  rw [switch_weight hg hi]
  exact mul_le_of_le_one_right (weight_pos hb _ _).le (hm _ _ _ _).2

lemma logZ_switch (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hg : SimpleGraph.IsPairing g) (i j : RegHalfEdge d n) :
    |Real.log (Z q β g) - Real.log (Z q β (switchPairing g i j))| ≤ -2 * Real.log β := by
  have h {m : RegPairing d n} (hm : SimpleGraph.IsPairing m) :
      Real.log (Z q β (switchPairing m i j)) - Real.log (Z q β m) ≤ -2 * Real.log β := by
    have hle := Real.log_le_log (mul_pos (Z_pos hq hb _) (mul_pos hb hb))
      (switch_Z_lower q hb hb1 hm i j)
    rw [Real.log_mul (Z_pos hq hb _).ne' (mul_pos hb hb).ne', Real.log_mul hb.ne' hb.ne'] at hle
    linarith
  exact abs_sub_le_iff.mpr ⟨by
    simpa only [switchPairing_involutive] using h ((isPairing_switchPairing_iff g i j).mpr hg),
    h hg⟩

end Papers.arxiv_2610_40510.PottsEntropy
