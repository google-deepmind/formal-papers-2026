module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsProfileLimit
public import Papers.arxiv_2610_40510.HardColoringCoercivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Normalization on each profile

If a vertex-invariant density times the partition function is at most one, then
the mass assigned to any profile is at most one. The lower Stirling estimate for
the profile count converts this fact to an upper bound on the logarithm of the
mean density along a profile.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset MeasureTheory
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {f : RegPairing d n → ℝ}
  {σ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}

/-- Mean over pairings with edge counts `E` for a fixed assignment. -/
@[expose] noncomputable def conditionalMean (f : RegPairing d n → ℝ) (σ : Fin n → Fin q)
    (E : Fin q → Fin q → ℕ) : ℝ :=
  (#(compatiblePairings d σ E) : ℝ)⁻¹ * ∑ g ∈ compatiblePairings d σ E, f g

private lemma sum_profile (hinv : ∀ π g, f (actPairing π g) = f g)
    (σ : Fin n → Fin q) (E : Fin q → Fin q → ℕ) :
    ∑ g ∈ SimpleGraph.pairingFinset (RegHalfEdge d n),
      ∑ _τ ∈ univ.filter (fun τ => spinProfile τ g = (vertexSpinCount σ, E)), f g =
    (#(univ.filter fun τ : Fin n → Fin q => vertexSpinCount τ = vertexSpinCount σ) : ℝ) *
      ∑ g ∈ compatiblePairings d σ E, f g := by
  simp only [sum_filter, spinProfile, Prod.mk.injEq]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  rw [sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  by_cases ht : vertexSpinCount τ = vertexSpinCount σ
  · simp only [ht, true_and, ↓reduceIte]
    rw [← sum_filter]
    exact sum_compatiblePairings_congr (E := E) ht (fun m _ => f m) (fun π m _ => hinv π m)
  simp [ht]

private lemma profile_mass (hb : 0 < β) (hf : ∀ g, SimpleGraph.IsPairing g → 0 < f g)
    (hinv : ∀ π g, f (actPairing π g) = f g)
    (hbound : ∀ g, SimpleGraph.IsPairing g → f g * Z q β g ≤ 1)
    (hne : (compatiblePairings d σ E).Nonempty) :
    let X := ∫ g, (#(univ.filter fun τ => spinProfile τ g = (vertexSpinCount σ, E)) : ℝ)
      ∂cmMeasure d n
    0 < X ∧ conditionalMean f σ E * profileWeight β E * X ≤ 1 := by
  let M := SimpleGraph.pairingFinset (RegHalfEdge d n)
  let C := compatiblePairings d σ E
  let A := univ.filter fun τ : Fin n → Fin q => vertexSpinCount τ = vertexSpinCount σ
  have hM : 0 < (#M : ℝ) := by
    obtain ⟨g, hg⟩ := hne
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨g, (mem_filter.mp hg).1⟩)
  have hC : 0 < (#C : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hA : 0 < (#A : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
  have hcount : ∑ g ∈ M, (#(univ.filter fun τ =>
      spinProfile τ g = (vertexSpinCount σ, E)) : ℝ) = (#A : ℝ) * (#C : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_profile (d := d) (f := fun _ => 1) (fun _ _ => rfl) σ E
  have hsum : (#A : ℝ) * (∑ g ∈ C, f g) * profileWeight β E ≤ (#M : ℝ) := by
    rw [← sum_profile hinv σ E, sum_mul]
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun g hg => ?_).trans_eq (by simp [M])
    have hp := SimpleGraph.mem_pairingFinset.mp hg
    refine le_trans ?_ (hbound g hp)
    rw [sum_mul, Z, mul_sum]
    refine (sum_congr rfl (g := fun τ => f g * weight β g τ) ?_).le.trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun τ _ _ => mul_nonneg (hf g hp).le (weight_pos hb g τ).le)
    intro τ hτ
    rw [weight, (mem_filter.mp hτ).2]
  dsimp only
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul, hcount]
  refine ⟨by positivity, ?_⟩
  change (#C : ℝ)⁻¹ * (∑ g ∈ C, f g) * profileWeight β E *
    ((#M : ℝ)⁻¹ * ((#A : ℝ) * (#C : ℝ))) ≤ 1
  field_simp
  linarith only [hsum]

/-- Remainder in the lower Stirling estimate for the profile multiplicity. -/
@[expose] noncomputable def stirlingError (d n q : ℕ) : ℝ :=
  (1 + 2 * q + ((q : ℝ) ^ 2)) * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2)

lemma log_profile_weight (hd : 1 ≤ d) (hn : 1 ≤ n) (β : ℝ)
    (hE : IsFeasibleProfile n d q (vertexSpinCount σ) E) :
    Real.log (profileWeight β E) = (n : ℝ) *
      ((d : ℝ) / 2 * (∑ a, profileEdgeDensity n d q E a a) * Real.log β) := by
  have he : Even (∑ a, E a a) :=
    even_iff_two_dvd.mpr (dvd_sum fun a _ => (hE.2.2.2 a).two_dvd)
  have hn0 : (0 : ℝ) < n := by positivity
  have hd0 : (0 : ℝ) < d := by positivity
  have hh : ((∑ a, E a a) : ℝ) = 2 * (((∑ a, E a a) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' he.two_dvd).symm
  rw [profileWeight, Real.log_pow]
  simp only [profileEdgeDensity, ← sum_div, hh]
  field_simp

lemma log_conditionalMean_le (hd : 1 ≤ d) (hn : 1 ≤ n) (hS : Even (d * n)) (hb : 0 < β)
    (hf : ∀ g, SimpleGraph.IsPairing g → 0 < f g)
    (hinv : ∀ π g, f (actPairing π g) = f g)
    (hbound : ∀ g, SimpleGraph.IsPairing g → f g * Z q β g ≤ 1)
    (hE : IsFeasibleProfile n d q (vertexSpinCount σ) E)
    (hne : (compatiblePairings d σ E).Nonempty) :
    Real.log (conditionalMean f σ E) + n * (pottsPhi d q (β : ℂ)).re ≤
      stirlingError d n q + n * |loss d β (profileVertexDensity n q (vertexSpinCount σ))
        (profileEdgeDensity n d q E)| := by
  obtain ⟨hX, hle⟩ := profile_mass hb hf hinv hbound hne
  have hμ : 0 < conditionalMean f σ E := mul_pos
    (inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hne)))
    (sum_pos (fun m hm => hf m (SimpleGraph.mem_pairingFinset.mp (mem_filter.mp hm).1)) hne)
  have hw : 0 < profileWeight β E := pow_pos hb _
  have h := Real.log_nonpos (mul_pos (mul_pos hμ hw) hX).le hle
  rw [Real.log_mul (mul_pos hμ hw).ne' hX.ne', Real.log_mul hμ.ne' hw.ne',
    log_profile_weight hd hn β hE] at h
  have hst := stirling_expected_profile_assignments_ge hd hn hS hE
  dsimp only at hst
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n)))
  unfold loss stirlingError
  linarith only [h, hst]

end Papers.arxiv_2610_40510.PottsEntropy
