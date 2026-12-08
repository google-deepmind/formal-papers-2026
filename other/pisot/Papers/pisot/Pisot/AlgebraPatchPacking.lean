/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeWindowCut
public import Papers.pisot.Pisot.NativePhaseOffsets
public import Mathlib.Data.Fintype.Pigeonhole

public section

/-! A uniform bound on the number of distinct exact patches at a fixed
physical window in one coarse phase. The phase fibre itself can be infinite. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry

theorem exists_bounded_native_anchor (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (H : ℝ) (hH : ∀ i, ℓ i ≤ H) (z : Suspension σ ℓ) :
    ∃ a i, |a| ≤ H ∧ nativeTileAt σ ℓ z a i := by
  induction z using Quot.ind with
  | _ p =>
    let k := firstNativeStart σ ℓ hℓ p 0
    refine ⟨nativeVertex σ ℓ p k,nativeVertexLabel σ ℓ p k,?_,
      (nativeTileAt_iff_integer_return σ ℓ p _ _).mpr ⟨k,rfl,rfl⟩⟩
    simpa only [sub_zero] using firstNativeStart_overshoot σ ℓ hℓ p 0 H hH

/-- For two true positioned starts in coarse-equal phases, all relative
displacements of bounded length lie in one finite set independent of the
rows and of the labels. Both signs are included by swapping the rows. -/
theorem NativeTorusLift.finite_native_start_offsets {σ : Substitution} {β : ℝ}
    {ℓ : Letter → ℝ} (d : NativeTorusLift σ β ℓ) (η : ℝ) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ {y z : Suspension σ ℓ}, d.phase y = d.phase z →
      ∀ {i j s t}, nativeTileAt σ ℓ y s i → nativeTileAt σ ℓ z t j →
        |s-t| ≤ η → s-t ∈ D := by
  obtain ⟨D,hD,h⟩ := d.exists_finite_near_phase_offsets η
  refine ⟨D,hD,fun he i j s t hs ht hle ↦ ?_⟩
  obtain ⟨p,hp,hps,_⟩ := hs
  obtain ⟨q,hq,hqt,_⟩ := ht
  have hst : q.2-p.2 = s-t := by linarith
  rw [← hp,← hq] at he
  have hq' : |q.2-p.2| ≤ η := by rwa [hst]
  exact hst ▸ h q.1 p.1 q.2 p.2 he.symm hq'

/-- A covering by `B` exact central patch patterns works for every phase.
The anchor can depend on the fibre; `B` depends only on the radius and the
constructed torus lift. The conclusion compares absolute positions. -/
theorem NativeTorusLift.uniform_patch_pigeonhole {σ : Substitution} {β : ℝ}
    {ℓ : Letter → ℝ} (d : NativeTorusLift σ β ℓ) (hℓ : ∀ i, 0 < ℓ i) (R : ℝ) :
    ∃ B : ℕ, ∀ (m : ℕ) (rows : Fin m → Suspension σ ℓ), B < m →
      (∀ r t, d.phase (rows r) = d.phase (rows t)) →
      ∃ r t, r ≠ t ∧ agreeOnStarts σ ℓ (rows r) (rows t) R := by
  classical
  let H := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hH (i : Letter) : ℓ i ≤ H := Finset.le_sup' _ (Finset.mem_univ i)
  obtain ⟨D,hD,hcover⟩ := d.finite_native_start_offsets (R+H)
  let : Fintype D := hD.fintype
  let Profiles := (D × Letter) → Bool
  refine ⟨Fintype.card Profiles, fun m rows hm hphase ↦ ?_⟩
  let r₀ : Fin m := ⟨0,by omega⟩
  obtain ⟨a,b,ha,ht⟩ := exists_bounded_native_anchor σ ℓ hℓ H hH (rows r₀)
  have hsD {r : Fin m} {s i} (hs : |s| ≤ R) (hsi : nativeTileAt σ ℓ (rows r) s i) :
      s-a ∈ D := hcover (hphase r r₀) hsi ht ((abs_sub _ _).trans (add_le_add hs ha))
  let profile (r : Fin m) : Profiles := fun di ↦ decide (nativeTileAt σ ℓ (rows r)
      (a+di.1.val) di.2)
  obtain ⟨r,t,hne,hp⟩ := Fintype.exists_ne_map_eq_of_card_lt profile (by simpa using hm)
  refine ⟨r,t,hne,?_⟩
  intro i s hs
  have he (hd : s-a ∈ D) : nativeTileAt σ ℓ (rows r) s i ↔ nativeTileAt σ ℓ (rows t) s i := by
    have hh := congrFun hp (⟨s-a,hd⟩,i)
    change decide (nativeTileAt σ ℓ (rows r) (a+(s-a)) i) =
      decide (nativeTileAt σ ℓ (rows t) (a+(s-a)) i) at hh
    rw [show a + (s-a) = s by ring] at hh
    simpa using Iff.of_eq (congrArg (fun b : Bool ↦ b = true) hh)
  exact ⟨fun hz ↦ (he (hsD hs hz)).mp hz, fun hz ↦ (he (hsD hs hz)).mpr hz⟩

end Papers.pisot.Pisot.Native
