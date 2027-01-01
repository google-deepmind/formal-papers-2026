module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsProfileMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From conditional entropy to the free energy

Sum the conditional entropy estimate over edge profiles, then over spin assignments.
In this order each profile uses its own mean density, while in the opposite order
the sum over assignments is simply the partition function times a Gibbs average.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β B L : ℝ} {f : RegPairing d n → ℝ}
  {σ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}

/-- Part of the log-density estimate independent of the spin assignment. -/
@[expose] noncomputable def offset (q : ℕ) (β B L : ℝ) (f : RegPairing d n → ℝ)
    (g : RegPairing d n) : ℝ :=
  Real.log (f g) + n * (pottsPhi d q (β : ℂ)).re - stirlingError d n q -
    q * (B * L + B⁻¹ * switchVariation f g)

private lemma fiber_bound (hd : 1 ≤ d) (hn : 1 ≤ n) (hS : Even (d * n)) (hb : 0 < β)
    (hf : ∀ g, SimpleGraph.IsPairing g → 0 < f g)
    (hinv : ∀ π g, f (actPairing π g) = f g)
    (hbound : ∀ g, SimpleGraph.IsPairing g → f g * Z q β g ≤ 1)
    (hL : 0 ≤ L) (hB : 0 < B) (hs : ∀ g, SimpleGraph.IsPairing g → ∀ i j,
      |Real.log (f g) - Real.log (f (switchPairing g i j))| ≤ L)
    (hne : (compatiblePairings d σ E).Nonempty) :
    ∑ g ∈ compatiblePairings d σ E, f g * weight β g σ *
      (offset q β B L f g - (n : ℝ) * profileError β g σ) ≤ 0 := by
  have hE : IsFeasibleProfile n d q (vertexSpinCount σ) E := by
    obtain ⟨g, hg⟩ := hne
    have hp := SimpleGraph.mem_pairingFinset.mp (mem_filter.mp hg).1
    have h := mem_feasibleProfilesFinset.mp (spinProfile_mem_feasibleProfilesFinset σ hp)
    rw [← (mem_filter.mp hg).2]
    exact h
  have hμ := log_conditionalMean_le hd hn hS hb hf hinv hbound hE hne
  have hcond := conditional_switch_entropy hE hf hL hB hs
  let μ := conditionalMean f σ E
  have htotal :
      (∑ g ∈ compatiblePairings d σ E, f g *
        (Real.log (f g) - Real.log μ - q * (B * L + B⁻¹ * switchVariation f g))) *
          profileWeight β E ≤ 0 := by
    simp only [mul_sub (f _), sum_sub_distrib]
    exact mul_nonpos_of_nonpos_of_nonneg (by
      simp only [mul_sub, sum_sub_distrib] at hcond
      exact sub_nonpos.mpr hcond) (pow_pos hb _).le
  rw [sum_mul] at htotal
  refine le_trans (sum_le_sum fun g hg => ?_) htotal
  have hprof : (spinProfile σ g).2 = E := (mem_filter.mp hg).2
  have hp := SimpleGraph.mem_pairingFinset.mp (mem_filter.mp hg).1
  rw [weight, profileError, edge_freq_profile, hprof, mul_right_comm (f g) _ (profileWeight β E)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (hf g hp) (pow_pos hb _)).le
  unfold offset μ
  linarith only [hμ]

private lemma sum_assignments (hq : 2 ≤ q) (hb : 0 < β)
    (B L : ℝ) (f : RegPairing d n → ℝ) (g : RegPairing d n) :
    ∑ σ : Fin n → Fin q, f g * weight β g σ *
      (offset q β B L f g - (n : ℝ) * profileError β g σ) =
    f g * Z q β g * (offset q β B L f g - (n : ℝ) * avgError q β g) := by
  have hid (σ : Fin n → Fin q) : f g * weight β g σ =
      f g * Z q β g * prob q β g σ := by
    rw [mul_assoc, prob, mul_div_cancel₀ _ (Z_pos hq hb g).ne']
  simp_rw [hid, mul_assoc (f g * Z q β g), ← mul_sum]
  congr 1
  rw [avgError]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, prob_sum hq hb, one_mul, mul_sum,
    mul_left_comm (n : ℝ)]

/-- The weighted defect is nonpositive for every invariant positive density dominated
by the reciprocal partition function, with a uniform log-increment bound. -/
theorem entropy_bound (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hS : Even (d * n)) (hb : 0 < β)
    (hf : ∀ g, SimpleGraph.IsPairing g → 0 < f g)
    (hinv : ∀ π g, f (actPairing π g) = f g)
    (hbound : ∀ g, SimpleGraph.IsPairing g → f g * Z q β g ≤ 1)
    (hL : 0 ≤ L) (hB : 0 < B) (hs : ∀ g, SimpleGraph.IsPairing g → ∀ i j,
      |Real.log (f g) - Real.log (f (switchPairing g i j))| ≤ L) :
    ∑ g ∈ SimpleGraph.pairingFinset (RegHalfEdge d n),
      f g * Z q β g * (offset q β B L f g - (n : ℝ) * avgError q β g) ≤ 0 := by
  simp_rw [← sum_assignments hq hb]
  rw [sum_comm]
  refine sum_nonpos fun τ _ => ?_
  let M := SimpleGraph.pairingFinset (RegHalfEdge d n)
  let W (g : RegPairing d n) := (spinProfile τ g).2
  rw [← sum_fiberwise_of_maps_to (g := W) (t := M.image W) (fun _ h => mem_image_of_mem W h)]
  refine sum_nonpos fun E hE => ?_
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hE
  exact fiber_bound hd hn hS hb hf hinv hbound hL hB hs (σ := τ) (E := W g)
    ⟨g, mem_filter.mpr ⟨hg, rfl⟩⟩

end Papers.arxiv_2610_40510.PottsEntropy
