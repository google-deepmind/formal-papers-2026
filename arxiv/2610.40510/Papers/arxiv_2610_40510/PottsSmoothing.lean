module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsEntropyBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strictly positive approximation to conditioning on simplicity

Use the reciprocal partition function as the density on simple pairings and
multiply it by `t²` elsewhere. For a simple pairing only a bounded number of switches
per stub can see the penalty, whereas the full switch cost on nonsimple pairings
is paid with the factor `t²`.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β t : ℝ} {g : RegPairing d n}

/-- Full weight on simple pairings, small positive weight elsewhere. -/
@[expose] noncomputable def penalty (t : ℝ) (g : RegPairing d n) : ℝ :=
  if SimpleGraph.IsSimplePairing g then 1 else t ^ 2

/-- Density with respect to unnormalized physical weights. -/
@[expose] noncomputable def density (q : ℕ) (β t : ℝ) (g : RegPairing d n) : ℝ :=
  penalty t g / Z q β g

/-- Uniform bound on one increment of the log density. -/
@[expose] noncomputable def logBound (β t : ℝ) : ℝ := -2 * Real.log β - 2 * Real.log t

lemma logBound_nonneg (hb : 0 < β) (hb1 : β ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ logBound β t := by
  unfold logBound; linarith [Real.log_nonpos hb.le hb1, Real.log_nonpos ht.le ht1]

lemma penalty_pos (ht : 0 < t) (g : RegPairing d n) : 0 < penalty t g := by
  unfold penalty; split <;> positivity

lemma density_pos (hq : 2 ≤ q) (hb : 0 < β) (ht : 0 < t) (g : RegPairing d n) :
    0 < density q β t g := div_pos (penalty_pos ht g) (Z_pos hq hb g)

lemma density_mul (hq : 2 ≤ q) (hb : 0 < β) (t : ℝ) (g : RegPairing d n) :
    density q β t g * Z q β g = penalty t g := div_mul_cancel₀ _ (Z_pos hq hb g).ne'

lemma density_relabel (q : ℕ) (β t : ℝ) (π : Equiv.Perm (Fin n)) (g : RegPairing d n) :
    density q β t (actPairing π g) = density q β t g := by
  simp only [density, penalty, actPairing_isSimple, Z_relabel]

lemma log_density (hq : 2 ≤ q) (hb : 0 < β) (ht : 0 < t) (g : RegPairing d n) :
    Real.log (density q β t g) = Real.log (penalty t g) - Real.log (Z q β g) :=
  Real.log_div (penalty_pos ht g).ne' (Z_pos hq hb g).ne'

private lemma penalty_diff (ht : 0 < t) (ht1 : t ≤ 1) (g m : RegPairing d n) :
    |Real.log (penalty t g) - Real.log (penalty t m)| ≤ -2 * Real.log t := by
  have h (x : RegPairing d n) :
      2 * Real.log t ≤ Real.log (penalty t x) ∧ Real.log (penalty t x) ≤ 0 := by
    have hl := Real.log_nonpos ht.le ht1
    unfold penalty; split <;> simp only [Real.log_one, Real.log_pow, Nat.cast_ofNat] <;>
      constructor <;> linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [h g, h m], by linarith [h g, h m]⟩

private lemma density_diff (hq : 2 ≤ q) (hb : 0 < β) (ht : 0 < t) (g m : RegPairing d n) :
    |Real.log (density q β t g) - Real.log (density q β t m)| ≤
      |Real.log (penalty t g) - Real.log (penalty t m)| +
        |Real.log (Z q β g) - Real.log (Z q β m)| :=
  by rw [log_density hq hb ht, log_density hq hb ht, sub_sub_sub_comm]; exact abs_sub _ _

lemma density_switch (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hg : SimpleGraph.IsPairing g) (i j : RegHalfEdge d n) :
    |Real.log (density q β t g) - Real.log (density q β t (switchPairing g i j))| ≤
      logBound β t := by
  refine (density_diff hq hb ht _ _).trans ((add_le_add (penalty_diff ht ht1 _ _)
    (logZ_switch hq hb hb1 hg i j)).trans_eq ?_)
  unfold logBound; ring

lemma variation_global (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hg : SimpleGraph.IsPairing g) :
    switchVariation (density q β t) g ≤ (((d * n : ℕ) : ℝ) ^ 2) * logBound β t := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    density_switch hq hb hb1 ht ht1 hg i j).trans_eq ?_
  simp only [sum_const, card_univ, card_stubs, nsmul_eq_mul, sq, mul_assoc]

lemma variation_simple (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hg : SimpleGraph.IsSimplePairing g) :
    switchVariation (density q β t) g ≤
      ((d * n : ℕ) : ℝ) * (badCount d * logBound β t) + switchVariation (Z q β) g := by
  let W (i j) := |Real.log (penalty t g) - Real.log (penalty t (switchPairing g i j))|
  have hw (i) : ∑ j, W i j ≤ (badCount d : ℝ) * logBound β t := by
    refine bad_sum_le hg i (logBound_nonneg hb hb1 ht ht1) _ (fun j =>
      (penalty_diff ht ht1 _ _).trans ?_) ?_
    · unfold logBound; linarith [Real.log_nonpos hb.le hb1]
    · intro j hs _
      simp only [W, penalty, hg, hs, ↓reduceIte, sub_self, abs_zero, le_refl]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    density_diff hq hb ht g (switchPairing g i j)).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add ((sum_le_sum fun i _ => hw i).trans_eq ?_) le_rfl
  rw [sum_const, nsmul_eq_mul, card_univ, card_stubs]

lemma logZ_upper (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1) (g : RegPairing d n) :
    Real.log (Z q β g) ≤ n * Real.log (q : ℝ) := by
  have h : Z q β g ≤ (q : ℝ) ^ n := by
    have h1 (σ : Fin n → Fin q) : weight β g σ ≤ 1 := pow_le_one₀ hb.le hb1
    exact (sum_le_sum fun σ _ => h1 σ).trans_eq (by simp)
  exact (Real.log_le_log (Z_pos hq hb g) h).trans_eq (Real.log_pow _ _)

/-- Normalized contribution to the global entropy bound, with cutoff `t n`. -/
@[expose] noncomputable def defect (q : ℕ) (β t : ℝ) (g : RegPairing d n) : ℝ :=
  penalty t g * (offset q β (t * n) (logBound β t) (density q β t) g -
    (n : ℝ) * avgError q β g) / (n : ℝ)

lemma sum_defect (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hS : Even (d * n))
    (hb : 0 < β) (hb1 : β ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑ g ∈ SimpleGraph.pairingFinset (RegHalfEdge d n), defect q β t g ≤ 0 := by
  have hmax (g : RegPairing d n) (_ : SimpleGraph.IsPairing g) :
      density q β t g * Z q β g ≤ 1 := by
    rw [density_mul hq hb]; unfold penalty
    split
    · exact le_rfl
    exact pow_le_one₀ ht.le ht1
  have h := entropy_bound hd hn hq hS hb (fun g _ => density_pos hq hb ht g)
    (density_relabel q β t) hmax (logBound_nonneg hb hb1 ht ht1)
    (by positivity : 0 < t * (n : ℝ)) (fun _ hg => density_switch hq hb hb1 ht ht1 hg)
  simp only [density_mul hq hb] at h
  simp only [defect, ← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)

end Papers.arxiv_2610_40510.PottsEntropy
