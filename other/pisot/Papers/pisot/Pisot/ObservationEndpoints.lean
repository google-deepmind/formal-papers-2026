/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ObservationAtomic
public import Papers.pisot.Pisot.AlgebraPacketEnumeration
public import Papers.pisot.Pisot.NativePhaseOffsets

public section

/-! # The ordered endpoints and exact label multiplicities of a native packet -/

noncomputable section
namespace Papers.pisot.Pisot.Observation

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

open Set Function Papers.pisot.Pisot.Native Papers.pisot.Pisot.Geometry
open scoped BigOperators

/-- Sum of the native window atoms of the given label over all rows in a packet. -/
@[expose] def summedWindowAtoms {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ) (R : ℝ)
    (rows : Fin c → Suspension σ ℓ) (i : Letter) : ℝ →₀ ℤ :=
  ∑ j, Papers.pisot.Pisot.Geometry.nativeWindowAtoms σ ℓ R (rows j) i

theorem nativeTileAt_translate_iff (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (t : ℝ) (T : Suspension σ ℓ) (u : ℝ) (i : Letter) :
    nativeTileAt σ ℓ (translate σ ℓ t T) u i ↔ nativeTileAt σ ℓ T (u+t) i := by
  have h (S : Suspension σ ℓ) (a : ℝ) :
      HasNativeTile σ ℓ S i a ↔ nativeTileAt σ ℓ S a i := by
    obtain ⟨v, rfl⟩ := Quot.exists_rep S
    rw [hasNativeTile_mk_iff σ ℓ hℓ, nativeTileAt_iff_integer_return]
    constructor
    · rintro ⟨j, hj, htag⟩
      exact ⟨j, hj, (nativeVertexLabel_eq_symbol σ ℓ v j).trans htag⟩
    · rintro ⟨j, hj, htag⟩
      exact ⟨j, hj, (nativeVertexLabel_eq_symbol σ ℓ v j).symm.trans htag⟩
  rw [← h, ← h, hasNativeTile_translate_iff σ ℓ hℓ]

theorem translated_summedWindowAtoms_eq {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (R : ℝ) (rows : Fin c → Suspension σ ℓ) (t u : ℝ)
    (hu : |u| ≤ R) (i : Letter) :
    summedWindowAtoms σ ℓ R (fun j => translate σ ℓ t (rows j)) i u =
      (packetNativeProfile σ ℓ rows (u+t) i : ℤ) := by
  classical
  simp only [summedWindowAtoms, Finsupp.finsetSum_apply,
    ← nativeWindowAtoms_eq_return_sum σ ℓ hℓ, nativeWindowAtoms_apply, hu, true_and,
    nativeTileAt_translate_iff σ ℓ hℓ, Finset.sum_boole, packetNativeProfile]


theorem profile_pos_iff {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (rows : Fin c → Suspension σ ℓ) (u : ℝ) :
    (∃ i, 0 < packetNativeProfile σ ℓ rows u i) ↔ u ∈ packetNativeSites σ ℓ rows := by
  classical
  simp only [packetNativeProfile, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ,
    true_and, packetNativeSites, Set.mem_ofPred_eq]
  exact exists_comm

/-- One genuine row supplies a start strictly to the right within one
maximum tile length, and a start strictly to the left of every test point. -/
theorem packetSites_cover {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (rows : Fin c → Suspension σ ℓ) (j₀ : Fin c)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) (a : ℝ) :
    (∃ u ∈ packetNativeSites σ ℓ rows, a < u ∧ u ≤ a+H) ∧
      ∃ u ∈ packetNativeSites σ ℓ rows, u < a := by
  obtain ⟨v, hv⟩ := Quot.exists_rep (rows j₀)
  let k := firstNativeStart σ ℓ hℓ v a
  have hk : a ≤ nativeVertex σ ℓ v k := (firstNativeStart_le_iff σ ℓ hℓ v a k).1 le_rfl
  have hprev : nativeVertex σ ℓ v (k-1) < a := by
    rw [← not_le, ← firstNativeStart_le_iff]
    change ¬ k ≤ k-1
    omega
  have mem (n : ℤ) : nativeVertex σ ℓ v n ∈ packetNativeSites σ ℓ rows :=
    ⟨j₀, nativeVertexLabel σ ℓ v n, hv ▸
      ((nativeTileAt_iff_integer_return σ ℓ v _ _).2 ⟨n, rfl, rfl⟩)⟩
  refine ⟨?_, ⟨_, mem _, hprev⟩⟩
  rcases eq_or_lt_of_le hk with he | he
  · refine ⟨_, mem (k+1), ?_, ?_⟩
    · rw [nativeVertex_succ, ← he]
      linarith [hℓ (nativeVertexLabel σ ℓ v k)]
    · rw [nativeVertex_succ, ← he]
      linarith [hH (nativeVertexLabel σ ℓ v k)]
  · refine ⟨_, mem k, he, ?_⟩
    have hor := firstNativeStart_overshoot σ ℓ hℓ v a H hH
    have h := (abs_le.mp hor).2
    dsimp [k]
    linarith

theorem endpoint_gap_upper {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (rows : Fin c → Suspension σ ℓ) (j₀ : Fin c)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) (x : ℤ → ℝ) (hx : StrictMono x)
    (hrange : Set.range x = packetNativeSites σ ℓ rows) (n : ℤ) : x (n+1) - x n ≤ H := by
  obtain ⟨u, hu, hnu, hub⟩ := (packetSites_cover σ ℓ hℓ rows j₀ H hH (x n)).1
  obtain ⟨m, rfl⟩ : u ∈ Set.range x := hrange ▸ hu
  have hnm : n+1 ≤ m := by have h := hx.lt_iff_lt.mp hnu; omega
  linarith [hx.monotone hnm]

/-- Equal actual torus phases constrain the difference of any nearby
endpoints in the packet to a genuine finite set.  The two representatives
in this argument are recentered at the chosen endpoints. -/
theorem native_packet_finite_offsets {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) {c : ℕ} (rows : Fin c → Suspension σ ℓ)
    (hphase : ∀ i j, d.phase (rows i) = d.phase (rows j)) (η : ℝ) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ u ∈ packetNativeSites σ ℓ rows,
      ∀ v ∈ packetNativeSites σ ℓ rows, dist u v ≤ η → u-v ∈ D := by
  obtain ⟨D, hf, hD⟩ := d.exists_finite_near_phase_offsets η
  refine ⟨D, hf, ?_⟩
  rintro u ⟨i, _, ⟨x,s⟩, hxi, hu, _⟩ v ⟨j, _, ⟨y,t⟩, hyj, hv, _⟩ huv
  change -s = u at hu
  change -t = v at hv
  have hph : d.phase (Quot.mk (roofRelation σ ℓ) (y,t)) =
      d.phase (Quot.mk (roofRelation σ ℓ) (x,s)) :=
    (congrArg d.phase hyj).trans ((hphase j i).trans (congrArg d.phase hxi).symm)
  have he : t-s = u-v := by linarith
  rw [← he]
  exact hD y x t s hph (by simpa only [he, Real.dist_eq] using huv)

/-- Construct the complete ordered, separated finite-gap observation of
any nonempty finite packet of genuine native suspension rows of one
coarse torus phase. -/
theorem native_finite_gap_enumeration {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) (hℓ : ∀ i, 0 < ℓ i)
    {c : ℕ} (hc : 0 < c) (rows : Fin c → Suspension σ ℓ)
    (hphase : ∀ i j, d.phase (rows i) = d.phase (rows j)) :
    ∃ x : ℤ → ℝ, StrictMono x ∧ Set.range x = packetNativeSites σ ℓ rows ∧
      (∃ w > 0, ∀ n m, n ≠ m → w ≤ dist (x n) (x m)) ∧
      (Set.range (fun n : ℤ => x (n+1) - x n)).Finite ∧
      ∀ n, ∃ i, 0 < packetNativeProfile σ ℓ rows (x n) i := by
  obtain ⟨x, hx, hfull⟩ := exists_packet_site_enumeration σ ℓ hℓ hc rows
  let H := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hH (i : Letter) : ℓ i ≤ H := Finset.le_sup' _ (Finset.mem_univ i)
  have hpos := (hℓ 0).trans_le (hH 0)
  obtain ⟨D, hD, hlocal⟩ := native_packet_finite_offsets d rows hphase H
  obtain ⟨r, hr, hsep⟩ := exists_spacing_of_finite_offsets hD hpos
  have hmem (n : ℤ) : x n ∈ packetNativeSites σ ℓ rows := hfull ▸ Set.mem_range_self n
  refine ⟨x, hx, hfull, ⟨2*r, by positivity, ?_⟩, ?_, ?_⟩
  · intro n m hne
    exact hsep _ _ (hx.injective.ne hne) (fun hnear => hlocal _ (hmem n) _ (hmem m) hnear.le)
  · apply hD.subset
    rintro v ⟨n,rfl⟩
    apply hlocal _ (hmem (n+1)) _ (hmem n)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx.monotone (by omega)))]
    exact endpoint_gap_upper σ ℓ hℓ rows ⟨0,hc⟩ H hH x hx hfull n
  · intro n
    exact (profile_pos_iff σ ℓ rows (x n)).2 (hmem n)

end Papers.pisot.Pisot.Observation
