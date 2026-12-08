/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationFrequency

public section

/-! # Two radii of linear native start probes recover every integer multiplicity

For an isolated nearby site at distance d with multiplicity m, the
responses at radii r and 2r are m(r-d) and m(2r-d). Their difference is
exactly mr. Uniformly close observations at both radii therefore recover
the complete integer-valued profile, without normalizing its total mass.
-/

noncomputable section
namespace Papers.pisot.Pisot.Observation

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

open Set Function
open scoped Topology
open Papers.pisot.Pisot.Native

/-- The profile count of a chosen nearby site weighted by distance from the edge of the probe.
-/
@[expose] def siteProbe (x : ℤ → ℝ) (profile : ℤ → Letter → ℕ) (r s : ℝ) (i : Letter) : ℝ := by
  classical
  exact if h : ∃ n, dist (x n) s < r then
    (profile h.choose i : ℝ) * (r - dist (x h.choose) s) else 0

theorem siteProbe_eq_of_near (x : ℤ → ℝ) (profile : ℤ → Letter → ℕ)
    {w r s : ℝ} (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m))
    (hr : 2 * r ≤ w) {n : ℤ} (hn : dist (x n) s < r) (i : Letter) :
    siteProbe x profile r s i = (profile n i : ℝ) * (r - dist (x n) s) := by
  classical
  have he : ∃ k, dist (x k) s < r := ⟨n, hn⟩
  have hu : he.choose = n := by
    by_contra hne
    have htri := dist_triangle (x he.choose) s (x n)
    rw [dist_comm s (x n)] at htri
    linarith [hsep _ _ hne, he.choose_spec]
  simp [siteProbe, he, hu]

theorem siteProbe_at (x : ℤ → ℝ) (profile : ℤ → Letter → ℕ) {w r : ℝ}
    (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m))
    (hr₀ : 0 < r) (hr : 2 * r ≤ w) (n : ℤ) (i : Letter) :
    siteProbe x profile r (x n) i = (profile n i : ℝ) * r := by
  rw [siteProbe_eq_of_near x profile hsep hr (n := n) (by simpa using hr₀)]
  simp

theorem exists_near_of_siteProbe_pos (x : ℤ → ℝ) (profile : ℤ → Letter → ℕ)
    {r s : ℝ} {i : Letter} (h : 0 < siteProbe x profile r s i) :
    ∃ n, dist (x n) s < r := by
  classical
  by_contra hn
  simp [siteProbe, hn] at h

theorem matching_profile_of_two_probes (x : ℤ → ℝ) (profile : ℤ → Letter → ℕ)
    {w r s : ℝ} (hr : 0 < r) (hsmall : 4 * r ≤ w)
    (hsep : ∀ n m, n ≠ m → w ≤ dist (x n) (x m))
    (hvisible : ∀ n, ∃ i, 0 < profile n i) (n : ℤ)
    (h₁ : ∀ i, dist (siteProbe x profile r s i) (siteProbe x profile r (x n) i) < r / 4)
    (h₂ : ∀ i, dist (siteProbe x profile (2 * r) s i)
        (siteProbe x profile (2 * r) (x n) i) < r / 4) :
    ∃ m, dist (x m) s < r ∧ profile m = profile n := by
  have hs₁ : 2 * r ≤ w := by linarith
  have hs₂ : 2 * (2 * r) ≤ w := by linarith
  obtain ⟨i, hi⟩ := hvisible n
  have hc := h₁ i
  rw [siteProbe_at x profile hsep hr hs₁, Real.dist_eq, abs_lt] at hc
  have hi₁ : (1 : ℝ) ≤ profile n i := by exact_mod_cast hi
  obtain ⟨m, hm⟩ := exists_near_of_siteProbe_pos x profile (i := i) (r := r) (s := s)
    (by nlinarith [hc.1, mul_le_mul_of_nonneg_right hi₁ hr.le])
  refine ⟨m, hm, ?_⟩
  funext k
  have ha := h₁ k
  have hb := h₂ k
  rw [siteProbe_eq_of_near x profile hsep hs₁ hm, siteProbe_at x profile hsep hr hs₁,
    Real.dist_eq, abs_lt] at ha
  rw [siteProbe_eq_of_near x profile hsep hs₂ (lt_trans hm (by linarith : r < 2 * r)),
    siteProbe_at x profile hsep (by positivity) hs₂, Real.dist_eq, abs_lt] at hb
  rcases lt_trichotomy (profile m k) (profile n k) with h | h | h
  · have hh : (profile m k : ℝ) + 1 ≤ profile n k := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hh hr.le, ha.2, hb.1]
  · exact h
  · have hh : (profile n k : ℝ) + 1 ≤ profile m k := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hh hr.le, ha.1, hb.2]

/-- The observed functions are just the three ordinary linear, triangular
start probes. Their equality on each phase fibre would force a marked
geometric period, contradicting the physical densities. -/
theorem exists_same_phase_distinct_linear_probes [Nat.AtLeastTwo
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
    (probes : ℝ → C(K, Letter → ℝ))
    (hprobe : ∀ r, 0 < r → r ≤ η → 2*r ≤ w → ∀ t i,
      probes r (orbit t) i = siteProbe x profile r t i) :
    ∃ r > 0, r ≤ η ∧ ∃ P Q : K, p P = p Q ∧ ∃ i : Letter, probes r P i ≠ probes r Q i := by
  classical
  obtain ⟨ε, hε, hrigid⟩ := finite_gap_marked_rigidity x profile hx hw hsep hg
  let r := min (min ε η) w / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r ≤ ε := by
    dsimp [r]; linarith [min_le_left (min ε η) w, min_le_left ε η]
  have hrη : 2*r ≤ η := by
    dsimp [r]; linarith [min_le_left (min ε η) w, min_le_right ε η]
  have hrw : 4*r ≤ w := by dsimp [r]; linarith [min_le_right (min ε η) w]
  by_contra! h
  let radius : Bool → ℝ := fun b => if b then 2*r else r
  have hrad (b : Bool) : 0 < radius b ∧ radius b ≤ η ∧ 2 * radius b ≤ w := by
    cases b with
    | false => exact ⟨hr, by dsimp [radius]; linarith, by dsimp [radius]; linarith⟩
    | true => exact ⟨by dsimp [radius]; linarith, hrη, by dsimp [radius]; linarith⟩
  let F₀ : C(K, (Bool × Letter) → ℝ) :=
    ⟨fun P bi => probes (radius bi.1) P bi.2, continuous_pi fun bi =>
      (continuous_apply bi.2).comp (probes (radius bi.1)).continuous⟩
  have hconst (P Q : K) (heq : p P = p Q) : F₀ P = F₀ Q := by
    funext bi
    exact h _ (hrad bi.1).1 (hrad bi.1).2.1 P Q heq bi.2
  obtain ⟨F, hF⟩ := descend_continuous_observation p hp F₀ hconst
  have hval (s : ℝ) (b : Bool) (i : Letter) :
      F (ρ s + g₀) (b, i) = siteProbe x profile (radius b) s i := by
    rw [← hphase s, hF]
    exact hprobe _ (hrad b).1 (hrad b).2.1 (hrad b).2.2 s i
  obtain ⟨t, ht, hu⟩ := uniform_rotation_return ρ F ε (r/4) (by positivity)
  have hclose (s : ℝ) (b : Bool) (i : Letter) :
      dist (siteProbe x profile (radius b) (s+t) i) (siteProbe x profile (radius b) s i) < r/4 := by
    rw [← hval, ← hval, map_add ρ s t]
    simpa [add_assoc, add_comm, add_left_comm] using
      (dist_le_pi_dist (F (ρ t + (ρ s + g₀))) (F (ρ s + g₀)) (b, i)).trans_lt (hu _)
  have hnear : ApproxMarkedPeriod x profile ε t := by
    constructor
    · intro n
      obtain ⟨m, hm, htag⟩ := matching_profile_of_two_probes x profile hr hrw hsep hvisible n
        (fun i => hclose (x n) false i) (fun i => hclose (x n) true i)
      exact ⟨m, hm.trans_le hrε, htag⟩
    · intro m
      have hc (b : Bool) (i : Letter) :
          dist (siteProbe x profile (radius b) (x m - t) i)
            (siteProbe x profile (radius b) (x m) i) < r/4 := by
        simpa only [sub_add_cancel, dist_comm] using hclose (x m - t) b i
      obtain ⟨n, hd, _⟩ := matching_profile_of_two_probes x profile hr hrw hsep hvisible m
        (fun i => hc false i) (fun i => hc true i)
      refine ⟨n, ?_⟩
      rw [Real.dist_eq, abs_lt] at hd ⊢
      constructor <;> linarith [hd.1, hd.2]
  exact independent_densities_exclude_period x profile id v hf hx hli (hrigid t ht hnear)

end Papers.pisot.Pisot.Observation
