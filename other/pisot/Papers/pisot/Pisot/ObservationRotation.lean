/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationRigidity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences

public section

/-! # Compact phase factors and marked endpoint observations -/

noncomputable section
namespace Papers.pisot.Pisot.Observation

open Filter Set Function
open scoped Topology

theorem descend_continuous_observation {K G E : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace G] [T2Space G] [TopologicalSpace E] (p : C(K, G)) (hp : Surjective p)
    (F : C(K, E)) (hfib : ∀ x y, p x = p y → F x = F y) :
    ∃ H : C(G, E), ∀ x, H (p x) = F x := by
  let H := fun g => F (hp g).choose
  have hc (x : K) : H (p x) = F x := hfib _ _ (hp (p x)).choose_spec
  have hq := Topology.IsQuotientMap.of_surjective_continuous hp p.continuous
  refine ⟨⟨H, hq.continuous_iff.mpr ?_⟩, hc⟩
  exact (show H ∘ p = F from funext hc) ▸ F.continuous

theorem arbitrarily_large_rotation_return {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FirstCountableTopology G]
    (ρ : ℝ →+ G) (L : ℝ) {U : Set G} (hU : U ∈ 𝓝 0) :
    ∃ t : ℝ, L < t ∧ ρ t ∈ U := by
  let d := |L| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hL : L < d := by dsimp [d]; linarith [le_abs_self L]
  obtain ⟨g, φ, hφ, hconv⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => ρ (d * n))
  change Tendsto (fun n => ρ (d * (φ n : ℝ))) atTop (𝓝 g) at hconv
  have hnext : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.2 ⟨b, fun n hn => by omega⟩
  have hs : Tendsto (fun n => ρ (d * (φ (n + 1) : ℝ))) atTop (𝓝 g) := hconv.comp hnext
  have hdif : Tendsto (fun n => ρ (d * (φ (n + 1) : ℝ)) - ρ (d * (φ n : ℝ)))
      atTop (𝓝 0) := by simpa using hs.sub hconv
  obtain ⟨n, hn⟩ := (hdif.eventually hU).exists
  refine ⟨d * (φ (n + 1) : ℝ) - d * (φ n : ℝ), ?_, ?_⟩
  swap
  · rw [map_sub]
    exact hn
  have hstep : (φ n : ℝ) + 1 ≤ (φ (n + 1) : ℝ) := by
    exact_mod_cast hφ (Nat.lt_succ_self n)
  nlinarith [mul_le_mul_of_nonneg_left hstep hd.le]

/-- A common return time controls a continuous observation at *every* phase. -/
theorem uniform_rotation_return {G E : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FirstCountableTopology G]
    [PseudoMetricSpace E] (ρ : ℝ →+ G) (F : C(G, E)) (L ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, L < t ∧ ∀ g, dist (F (ρ t + g)) (F g) < ε := by
  let T : C(G, C(G, E)) := ContinuousMap.curry
    ⟨fun v : G × G => F (v.1 + v.2), F.continuous.comp (continuous_fst.add continuous_snd)⟩
  obtain ⟨t, ht, hdist⟩ := arbitrarily_large_rotation_return ρ L
    (T.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (T 0) hε))
  refine ⟨t, ht, ?_⟩
  intro g
  have hclose : dist (T (ρ t)) (T 0) < ε := hdist
  have h := (ContinuousMap.dist_apply_le_dist (f := T (ρ t)) (g := T 0) g).trans_lt hclose
  simpa [T] using h

/-- A triangular probe centred at a point sees only endpoints of one
given mark. The mark can encode all label multiplicities at that point. -/
def markedPulse {A : Type*} (x : ℤ → ℝ) (mark : ℤ → A) (r s : ℝ) (a : A) : ℝ := by
  classical
  let sites := x '' {n | mark n = a}
  exact if sites.Nonempty then max 0 (r - Metric.infDist s sites) else 0

theorem markedPulse_at {A : Type*} (x : ℤ → ℝ) (mark : ℤ → A) {r : ℝ}
    (hr : 0 < r) (n : ℤ) : markedPulse x mark r (x n) (mark n) = r := by
  classical
  have hm : x n ∈ x '' {m | mark m = mark n} := ⟨n, rfl, rfl⟩
  simp [markedPulse, Set.nonempty_of_mem hm, Metric.infDist_zero_of_mem hm, hr.le]

theorem exists_matching_endpoint {A : Type*} (x : ℤ → ℝ) (mark : ℤ → A) {r s : ℝ}
    {a : A} (h : 0 < markedPulse x mark r s a) : ∃ n, dist (x n) s < r ∧ mark n = a := by
  classical
  let sites := x '' {n | mark n = a}
  by_cases hsite : sites.Nonempty
  · have hlt : Metric.infDist s sites < r := by
      change 0 < (if sites.Nonempty then max 0 (r - Metric.infDist s sites) else 0) at h
      simp [hsite, lt_max_iff] at h
      linarith
    obtain ⟨v, ⟨n, hn, rfl⟩, hd⟩ := (Metric.infDist_lt_iff hsite).mp hlt
    exact ⟨n, by simpa [dist_comm] using hd, hn⟩
  · change 0 < (if sites.Nonempty then max 0 (r - Metric.infDist s sites) else 0) at h
    rw [ite_eq_right hsite] at h
    exact (lt_irrefl _ h).elim

theorem approximate_period_of_phase_probes {G A : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FirstCountableTopology G] [Finite A]
    (ρ : ℝ →+ G) (g₀ : G) (x : ℤ → ℝ) (mark : ℤ → A) (r L : ℝ) (hr : 0 < r)
    (F : C(G, A → ℝ))
    (hF : ∀ s a, F (ρ s + g₀) a = markedPulse x mark r s a) :
    ∃ t : ℝ, L < t ∧ ApproxMarkedPeriod x mark r t := by
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨t, ht, hu⟩ := uniform_rotation_return ρ F L r hr
  have hclose (s : ℝ) (a : A) :
      dist (markedPulse x mark r (s + t) a) (markedPulse x mark r s a) < r := by
    rw [← hF, ← hF, map_add ρ s t]
    simpa [add_comm, add_left_comm, add_assoc] using
      (dist_le_pi_dist (F (ρ t + (ρ s + g₀))) (F (ρ s + g₀)) a).trans_lt (hu _)
  refine ⟨t, ht, ?_, ?_⟩
  · intro n
    have h := hclose (x n) (mark n)
    rw [markedPulse_at x mark hr n, Real.dist_eq, abs_lt] at h
    exact exists_matching_endpoint x mark (by linarith [h.1])
  · intro m
    have h := hclose (x m - t) (mark m)
    rw [sub_add_cancel, markedPulse_at x mark hr m, Real.dist_eq, abs_lt] at h
    obtain ⟨n, hdist, _⟩ := exists_matching_endpoint x mark (by
      linarith [h.2] : 0 < markedPulse x mark r (x m - t) (mark m))
    exact ⟨n, by
      rw [Real.dist_eq, abs_lt] at hdist ⊢
      constructor <;> linarith [hdist.1, hdist.2]⟩

end Papers.pisot.Pisot.Observation
