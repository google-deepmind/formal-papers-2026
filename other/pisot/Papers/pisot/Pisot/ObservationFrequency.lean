/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationRotation
public import Papers.pisot.Pisot.NativePerron
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp

public section

/-! # Independent observed tile densities force distinct same-phase observations

The mark attached to an endpoint determines an entire vector of native
label multiplicities. The conclusion distinguishes the actual marked
endpoint probes. The only orbit-level inputs are their realization and
the frequency limit for the original multiset of labels.
-/

noncomputable section
namespace Papers.pisot.Pisot.Observation

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

open Filter Set Function
open scoped Topology BigOperators
open Papers.pisot.Pisot.Native

/-- Total count for label `i` in the first `n` marked positions. -/
@[expose] def prefixMarkCount {A : Type*} (mark : ℤ → A) (counts : A → Letter → ℕ)
    (n : ℕ) (i : Letter) : ℕ :=
  ∑ j ∈ Finset.range n, counts (mark (j : ℤ)) i

/-- The marked counts divided by physical displacement converge to density `v` for every label.
-/
@[expose] def HasMarkedDensities {A : Type*} (x : ℤ → ℝ) (mark : ℤ → A)
    (counts : A → Letter → ℕ) (v : Letter → ℝ) : Prop :=
  ∀ i, Tendsto (fun n : ℕ => (prefixMarkCount mark counts n i : ℝ) / (x (n : ℤ) - x 0))
    atTop (𝓝 (v i))

/-- A marked geometric period gives a common period length and an integral
label count in that period. These determine all the label densities. -/
theorem period_density_formula {A : Type*} (x : ℤ → ℝ) (mark : ℤ → A)
    (counts : A → Letter → ℕ) (v : Letter → ℝ) (hf : HasMarkedDensities x mark counts v)
    (hx : StrictMono x) (k : ℕ) (hk : 0 < k)
    (hp : ∀ n : ℤ, x (n + k) = x n + (x k - x 0) ∧ mark (n + k) = mark n) :
    ∃ d > 0, ∃ b : Letter → ℕ, ∀ i, v i = (b i : ℝ) / d := by
  let d := x k - x 0
  have hd : 0 < d := sub_pos.mpr (hx (by exact_mod_cast hk))
  have hm (m n : ℕ) : mark ((k * m + n : ℕ) : ℤ) = mark (n : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hindex : ((k * (m + 1) + n : ℕ) : ℤ) = ((k * m + n : ℕ) : ℤ) + k := by
        push_cast
        ring
      rw [hindex, (hp _).2, ih]
  have count_eq (m : ℕ) (i : Letter) :
      prefixMarkCount mark counts (k * m) i = m * prefixMarkCount mark counts k i := by
    induction m with
    | zero => simp [prefixMarkCount]
    | succ m ih =>
      simp only [prefixMarkCount, Nat.mul_succ, Finset.sum_range_add, hm, Nat.succ_mul]
      exact congrArg (· + prefixMarkCount mark counts k i) ih
  have x_eq (m : ℕ) : x ((k * m : ℕ) : ℤ) - x 0 = m * d := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Nat.cast_add, (hp _).1, Nat.cast_succ]
      change x (↑(k * m)) + d - x 0 = ((m : ℝ) + 1) * d
      linarith
  have hcofinal : Tendsto (fun m : ℕ => k * m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    refine eventually_atTop.2 ⟨N, fun m h => h.trans ?_⟩
    exact Nat.le_mul_of_pos_left m hk
  refine ⟨d, hd, prefixMarkCount mark counts k, ?_⟩
  intro i
  have hlim := (hf i).comp hcofinal
  apply tendsto_nhds_unique hlim
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hmpos
  change (prefixMarkCount mark counts k i : ℝ) / d =
    (prefixMarkCount mark counts (k * m) i : ℝ) / (x ((k * m : ℕ) : ℤ) - x 0)
  rw [count_eq, x_eq, Nat.cast_mul]
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
  field_simp

theorem independent_densities_exclude_period [Nat.AtLeastTwo AlphabetSize.card] {A : Type*}
    (x : ℤ → ℝ) (mark : ℤ → A)
    (counts : A → Letter → ℕ) (v : Letter → ℝ) (hf : HasMarkedDensities x mark counts v)
    (hx : StrictMono x) (hli : LinearIndependent ℚ v) :
    ¬ ∃ k : ℤ, 0 < k ∧ ∀ n, x (n + k) = x n + (x k - x 0) ∧ mark (n + k) = mark n := by
  rintro ⟨k, hk, hp⟩
  have hnk : 0 < k.toNat := by omega
  have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
  obtain ⟨d, hd, b, hb⟩ := period_density_formula x mark counts v hf hx k.toNat hnk
    (by simpa only [hkcast] using hp)
  have hb₀ : b 0 ≠ 0 := by
    intro hzero
    exact hli.ne_zero 0 (by simp [hb, hzero])
  let q : Letter → ℚ := Pi.single 0 (b 1 : ℚ) - Pi.single 1 (b 0 : ℚ)
  have hsingle (a : Letter) (r : ℚ) :
      (∑ i : Letter, Pi.single (M := fun _ : Letter => ℚ) a r i • v i) = r • v a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have hrel : ∑ i, q i • v i = 0 := by
    simp only [q, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsingle]
    simp [hb, Algebra.smul_def]
    ring
  have hz := (Fintype.linearIndependent_iff.mp hli) q hrel (1 : Letter)
  have hz' : (b 0 : ℚ) = 0 := by simpa [q, Pi.single_eq_of_ne letter_zero_ne_one.symm] using hz
  exact hb₀ (by exact_mod_cast hz')

/-- A nonzero right Perron vector of the actual substitution matrix has
rationally independent coordinates. This also applies to a nonzero common
multiple of the per-row density vector. -/
theorem native_right_perron_independent (σ : Substitution) (β : ℝ) (v : Letter → ℝ)
    (hPisot : IsIrreduciblePisot σ β) (hv : v ≠ 0)
    (heigen : ∀ i, (∑ j, (incidence σ i j : ℝ) * v j) = β * v i) :
    LinearIndependent ℚ v := by
  apply Papers.pisot.Pisot.Perron.independent_of_irreducible_charpoly β v
    (((incidence σ).map (Int.castRingHom ℚ)).transpose)
  · rw [Matrix.charpoly_transpose]
    exact hPisot.1
  · rw [Matrix.charpoly_transpose]
    exact real_root_of_isIrreduciblePisot σ β hPisot
  · exact hv
  · intro j
    simpa [Matrix.transpose_apply, Matrix.map_apply, Algebra.smul_def] using (heigen j).symm

/-- If every continuous marked probe descended to the compact rotation,
one uniform phase return would force a true marked period. The measured
label densities rule that period out. Consequently two packets over
the same phase give distinct probe values. -/
theorem exists_same_phase_distinct_marked_observations [Nat.AtLeastTwo AlphabetSize.card]
    {K G A : Type*} [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [CompactSpace G] [FirstCountableTopology G] [Finite A]
    (p : C(K, G)) (hp : Surjective p) (ρ : ℝ →+ G) (g₀ : G)
    (orbit : ℝ → K) (hphase : ∀ t, p (orbit t) = ρ t + g₀)
    (x : ℤ → ℝ) (mark : ℤ → A) (hx : StrictMono x) {w : ℝ} (hw : 0 < w)
    (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m))
    (hg : (Set.range (fun n : ℤ => x (n + 1) - x n)).Finite)
    (counts : A → Letter → ℕ) (v : Letter → ℝ) (hf : HasMarkedDensities x mark counts v)
    (hli : LinearIndependent ℚ v)
    (probes : ℝ → C(K, A → ℝ))
    (hprobe : ∀ r > 0, ∀ t a, probes r (orbit t) a = markedPulse x mark r t a) :
    ∃ r > 0, ∃ P Q : K, p P = p Q ∧ ∃ a : A, probes r P a ≠ probes r Q a := by
  classical
  obtain ⟨r, hr, hrigid⟩ := finite_gap_marked_rigidity x mark hx hw hsep hg
  refine ⟨r, hr, ?_⟩
  by_contra! h
  have hconst (P Q : K) (hPQ : p P = p Q) : probes r P = probes r Q := by
    funext a
    exact h P Q hPQ a
  obtain ⟨F, hF⟩ := descend_continuous_observation p hp (probes r) hconst
  have horbit (t : ℝ) (a : A) : F (ρ t + g₀) a = markedPulse x mark r t a := by
    rw [← hphase t, hF, hprobe r hr]
  obtain ⟨t, ht, hnear⟩ := approximate_period_of_phase_probes ρ g₀ x mark r r hr F horbit
  exact independent_densities_exclude_period x mark counts v hf hx hli (hrigid t ht hnear)

end Papers.pisot.Pisot.Observation
