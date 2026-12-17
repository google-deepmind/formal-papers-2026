module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepDivergence
public import Papers.arxiv_2610_40510.ProfileMomentsCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An edge entropy estimate by a change of weights

A pair of independent sets has four vertex types. Types 1 and 2 indicate
membership in just one set and type 3 indicates membership in both. We
compare an edge marginal to product weights restricted to the allowed types.
The comparison remains valid when some vertex probabilities vanish.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Real Finset ColorEntropy

/-- Permitted pairs of endpoint types for a pair of independent sets. -/
abbrev allowed (i j : Fin 4) : Prop :=
  i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

/-- Total product weight of allowed endpoint types. -/
@[expose] noncomputable def tiltMass (w : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, if allowed i j then w i * w j else 0

variable {χ : Fin 4 → ℝ} {Q : Fin 4 → Fin 4 → ℝ} {w : Fin 4 → ℝ}

private lemma cell_estimate (h : IsEdgeMarginal χ Q)
    (hs : ∀ i j, 0 < Q i j → allowed i j)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < χ i → 0 < w i) (i j : Fin 4) :
    Q i j * log (w i) + Q i j * log (w j) + Q i j -
      (if allowed i j then w i * w j else 0) ≤ ent (Q i j) := by
  obtain ⟨_, _, hn, he, hr⟩ := h
  rcases (hn i j).eq_or_lt with hz | hz
  · rw [← hz, ent_zero, zero_mul, zero_mul, add_zero, add_zero, zero_sub, neg_nonpos]
    split
    · exact mul_nonneg (hw i) (hw j)
    exact le_rfl
  have h1 : 0 < w i := hp i (hz.trans_le
    ((single_le_sum (fun k _ => hn i k) (mem_univ j)).trans_eq (hr i)))
  have h2 : 0 < w j := hp j ((hz.trans_eq (he i j)).trans_le
    ((single_le_sum (fun k _ => hn j k) (mem_univ i)).trans_eq (hr j)))
  have h3 := loss_nonneg hz.le (mul_pos h1 h2)
  rw [loss, log_mul h1.ne' h2.ne'] at h3
  rw [ite_eq_left (hs i j hz)]
  linarith

lemma tilt_bound (h : IsEdgeMarginal χ Q) (hs : ∀ i j, 0 < Q i j → allowed i j)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < χ i → 0 < w i) :
    2 * (∑ i, χ i * log (w i)) + 1 - tiltMass w ≤ ∑ i, ∑ j, ent (Q i j) := by
  have hn := h.2.1
  have he := h.2.2.2.1
  have hr := h.2.2.2.2
  have h1 : ∑ i, ∑ j, Q i j * log (w i) = ∑ i, χ i * log (w i) := by
    simp only [← sum_mul, hr]
  have h2 : ∑ i, ∑ j, Q i j * log (w j) = ∑ i, χ i * log (w i) := by
    rw [sum_comm]
    exact (sum_congr rfl fun j _ => sum_congr rfl fun i _ => congrArg (· * log (w j))
      (he i j)).trans h1
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    cell_estimate h hs hw hp i j)
  simp only [sum_sub_distrib, sum_add_distrib, h1, h2, hr, hn, tiltMass]
  linarith

lemma tilt_mass_eq (w : Fin 4 → ℝ) :
    tiltMass w = w 0 ^ 2 + 2 * w 0 * (w 1 + w 2 + w 3) + 2 * w 1 * w 2 := by
  norm_num [tiltMass, Fin.sum_univ_succ, allowed]
  ring

end Papers.arxiv_2610_40510.IndepMoment
