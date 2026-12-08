/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationLinearProbes

public section

/-! # Detecting a literal unequal native tile multiplicity over one phase

Only atoms in a bounded window are stored. At physical time t their
relative starts u correspond to the absolute endpoint u+t of the
observed line. The conclusion names the integer coefficient that differs.
-/

noncomputable section
namespace Papers.pisot.Pisot.Observation

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

open Set Function
open scoped Topology BigOperators
open Papers.pisot.Pisot.Native Papers.pisot.Pisot.Geometry

omit [AlphabetSize alphabetCard] in
theorem unique_near_index (x : ℤ → ℝ) {w r s : ℝ}
    (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m)) (hrw : 2 * r ≤ w)
    {n m : ℤ} (hn : dist (x n) s < r) (hm : dist (x m) s < r) : n = m := by
  by_contra h
  have htri := dist_triangle (x n) s (x m)
  rw [dist_comm s (x m)] at htri
  linarith [hsep _ _ h]

/-- Literal support and atom values in an enlarged window identify the
ordinary finite-sum start probe with the isolated endpoint response. -/
theorem startProbe_eq_siteProbe (x : ℤ → ℝ) (profile : ℤ → Letter → ℕ)
    (d : ℝ →₀ ℤ) (i : Letter) (s : ℝ) {w r : ℝ}
    (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m)) (hrw : 2 * r ≤ w)
    (hsupport : ∀ u, dist u 0 < r → d u ≠ 0 → ∃ n, x n = u + s)
    (hcounts : ∀ n, dist (x n) s < r → d (x n - s) = (profile n i : ℤ)) :
    startProbe r 0 d = siteProbe x profile r s i := by
  classical
  by_cases hex : ∃ n, dist (x n) s < r
  · obtain ⟨n, hn⟩ := hex
    rw [siteProbe_eq_of_near x profile hsep hrw hn]
    change (∑ u ∈ d.support, (d u : ℝ) * max 0 (r - dist u 0)) = _
    rw [Finset.sum_eq_single (x n - s)]
    · have hd : dist (x n - s) 0 = dist (x n) s := by simp [Real.dist_eq]
      rw [hcounts n hn, hd, max_eq_right (sub_nonneg.mpr hn.le)]
      simp
    · intro u hu hne
      have hfar : r ≤ dist u 0 := by
        by_contra! hnear
        obtain ⟨m, hxm⟩ := hsupport u hnear (Finsupp.mem_support_iff.mp hu)
        have hm : dist (x m) s < r := by simpa [hxm, Real.dist_eq] using hnear
        have he := unique_near_index x hsep hrw hm hn
        exact hne (by rw [← he, hxm]; abel)
      rw [max_eq_left (sub_nonpos.mpr hfar), mul_zero]
    · intro hnot
      simp [Finsupp.notMem_support_iff.mp hnot]
  · rw [show siteProbe x profile r s i = 0 by simp [siteProbe, hex]]
    change (∑ u ∈ d.support, (d u : ℝ) * max 0 (r - dist u 0)) = 0
    apply Finset.sum_eq_zero
    intro u hu
    have hfar : r ≤ dist u 0 := by
      by_contra! hnear
      obtain ⟨n, hxn⟩ := hsupport u hnear (Finsupp.mem_support_iff.mp hu)
      exact hex ⟨n, by simpa [hxn, Real.dist_eq] using hnear⟩
    rw [max_eq_left (sub_nonpos.mpr hfar), mul_zero]

omit [AlphabetSize alphabetCard] in
theorem unequal_probe_has_unequal_atom (r : ℝ) (d e : ℝ →₀ ℤ)
    (h : startProbe r 0 d ≠ startProbe r 0 e) :
    ∃ u, dist u 0 < r ∧ d u ≠ e u := by
  classical
  by_contra! hsame
  apply h
  apply sub_eq_zero.mp
  rw [← map_sub]
  change (∑ u ∈ (d-e).support, ((d-e) u : ℝ) * max 0 (r - dist u 0)) = 0
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : dist u 0 < r
  · simp [hsame u hu]
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hu)), mul_zero]

/-- The compact phase and native orbit window data force an actual
integer coefficient difference among two packets of the same phase. -/
theorem exists_same_phase_unequal_native_atoms [Nat.AtLeastTwo
    Papers.pisot.Pisot.Native.AlphabetSize.card]
    {K G : Type*} [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [CompactSpace G] [FirstCountableTopology G]
    (p : C(K, G)) (hp : Surjective p) (ρ : ℝ →+ G) (g₀ : G)
    (orbit : ℝ → K) (hphase : ∀ t, p (orbit t) = ρ t + g₀)
    (x : ℤ → ℝ) (profile : ℤ → Letter → ℕ) (hx : StrictMono x) {w η : ℝ}
    (hw : 0 < w) (hη : 0 < η) (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m))
    (hg : (Set.range (fun n : ℤ => x (n + 1) - x n)).Finite)
    (hvisible : ∀ n, ∃ i, 0 < profile n i)
    (v : Letter → ℝ) (hf : HasMarkedDensities x profile id v) (hli : LinearIndependent ℚ v)
    (atoms : K → Letter → ℝ →₀ ℤ)
    (hcont : ∀ r, 0 < r → r ≤ η → ∀ i, Continuous (fun P => startProbe r 0 (atoms P i)))
    (hsupport : ∀ t i u, dist u 0 < η → atoms (orbit t) i u ≠ 0 → ∃ n, x n = u+t)
    (hcounts : ∀ t i n, dist (x n) t < η →
      atoms (orbit t) i (x n - t) = (profile n i : ℤ)) :
    ∃ P Q : K, p P = p Q ∧ ∃ i : Letter, ∃ u, dist u 0 < η ∧ atoms P i u ≠ atoms Q i u := by
  classical
  let probes : ℝ → C(K, Letter → ℝ) := fun r =>
    if h : 0 < r ∧ r ≤ η then
      ⟨fun P i => startProbe r 0 (atoms P i), continuous_pi (hcont r h.1 h.2)⟩ else 0
  have hprobe (r : ℝ) (h₀ : 0 < r) (hηr : r ≤ η) (hw' : 2 * r ≤ w) (t : ℝ) (i : Letter) :
      probes r (orbit t) i = siteProbe x profile r t i := by
    have hgood : 0 < r ∧ r ≤ η := ⟨h₀, hηr⟩
    simp only [probes, dite_eq_left hgood, ContinuousMap.coe_mk]
    exact startProbe_eq_siteProbe x profile _ i t hsep hw'
      (fun u hu hd => hsupport t i u (hu.trans_le hηr) hd)
      (fun n hn => hcounts t i n (hn.trans_le hηr))
  obtain ⟨r, h₀, hηr, P, Q, he, i, hneq⟩ :=
    exists_same_phase_distinct_linear_probes p hp ρ g₀ orbit hphase x profile hx hw hη hsep
      hg hvisible v hf hli probes hprobe
  have hval : startProbe r 0 (atoms P i) ≠ startProbe r 0 (atoms Q i) := by
    simpa [probes, h₀, hηr] using hneq
  obtain ⟨u, hu, hd⟩ := unequal_probe_has_unequal_atom r _ _ hval
  exact ⟨P, Q, he, i, u, hu.trans_le hηr, hd⟩

end Papers.pisot.Pisot.Observation
