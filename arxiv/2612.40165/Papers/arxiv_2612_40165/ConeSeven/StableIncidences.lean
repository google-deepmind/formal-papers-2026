/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.Recurrence

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Stability of exposed vertices, edges and squares

Strict inequalities persist by continuity. For an edge or square the
coordinates required to vanish must still vanish exactly. We correct
the test vector by one or two elementary linear eliminations. Witnesses
for the lower-dimensional faces guarantee nonzero pivots.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN

variable {r : ℕ} {P : Params r} {s : Word r} {i j : Index r} {A : Finset (Index r)}

theorem eventually_exposes {z : Params r → Y} (hc : ContinuousAt z P)
    (hz : ∀ᶠ Q in 𝓝 P, ∀ i ∈ A, value Q s (z Q) i = 0)
    (hp : ∀ i ∉ A, 0 < value P s (z P) i) :
    ∀ᶠ Q in 𝓝 P, Exposes Q s A := by
  have hh : ∀ᶠ Q in 𝓝 P, ∀ i ∉ A, 0 < value Q s (z Q) i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ A
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have h := continuousAt_const.eventually_lt
      (value_continuousAt continuousAt_id hc s i) (hp i hi)
    exact h.mono fun _ he _ => he
  exact (hz.and hh).mono fun Q h => ⟨z Q, h⟩

/-- Strict chambers persist without any correction. -/
theorem Exposes.stable_empty (h : Exposes P s ∅) : ∀ᶠ Q in 𝓝 P, Exposes Q s ∅ := by
  obtain ⟨y, _, hpos⟩ := h
  exact eventually_exposes (z := fun _ => y) continuousAt_const
    (Eventually.of_forall (by simp)) hpos

private def correct (P : Params r) (s : Word r) (i : Index r) (x v : Y) : Y :=
  x - (value P s x i / value P s v i) • v

private theorem correct_zero {x : Y} (v : Y) (hz : value P s x i = 0) :
    correct P s i x v = x := by
  rw [correct, hz, zero_div, zero_smul, sub_zero]

private theorem correct_elim (x : Y) {v : Y} (hne : value P s v i ≠ 0) :
    value P s (correct P s i x v) i = 0 := by
  rw [correct, value_sub, value_smul, div_mul_cancel₀ _ hne, sub_self]

private theorem correct_preserves {x v : Y} (hx : value P s x j = 0) (hv : value P s v j = 0) :
    value P s (correct P s i x v) j = 0 := by
  rw [correct, value_sub, value_smul, hx, hv, mul_zero, sub_zero]

private theorem correct_continuous {x v : Params r → Y}
    (hx : ContinuousAt x P) (hv : ContinuousAt v P) (hne : value P s (v P) i ≠ 0) :
    ContinuousAt (fun Q => correct Q s i (x Q) (v Q)) P :=
  hx.sub (((value_continuousAt continuousAt_id hx s i).div
    (value_continuousAt continuousAt_id hv s i) hne).smul hv)

/-- A single zero is stable in the presence of a strict chamber. -/
theorem Exposes.stable_single (h : Exposes P s {i}) (h0 : Exposes P s ∅) :
    ∀ᶠ Q in 𝓝 P, Exposes Q s {i} := by
  obtain ⟨x, hx, hp⟩ := h
  obtain ⟨v, _, hv⟩ := h0
  have hn := (hv i (by simp)).ne'
  let z (Q : Params r) := correct Q s i x v
  have hc : ContinuousAt z P := correct_continuous
    (x := fun _ => x) (v := fun _ => v) continuousAt_const continuousAt_const hn
  apply eventually_exposes hc
  · have hh := (value_continuousAt continuousAt_id
      (continuousAt_const (y := v)) s i).eventually_ne hn
    filter_upwards [hh] with Q hq a ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact correct_elim x hq
  · have he : z P = x := correct_zero v (hx i (by simp))
    rwa [he]

/-- Two simultaneous zeros remain exact. No condition is imposed on the
signs at the vanishing coordinates. -/
theorem Exposes.stable_pair (h : Exposes P s {i, j}) (hi : Exposes P s {i})
    (hj : Exposes P s {j}) (hij : i ≠ j) :
    ∀ᶠ Q in 𝓝 P, Exposes Q s {i, j} := by
  obtain ⟨x, hx, hp⟩ := h
  obtain ⟨u, _, hu⟩ := hj
  obtain ⟨v, hv, hv'⟩ := hi
  have hn := (hu i (by simp [hij])).ne'
  let a (Q : Params r) := correct Q s i x u
  let b (Q : Params r) := correct Q s i v u
  have ha : a P = x := correct_zero u (hx i (by simp))
  have hb : b P = v := correct_zero u (hv i (by simp))
  have hnj : value P s (b P) j ≠ 0 := by rw [hb]; exact (hv' j (by simp [hij.symm])).ne'
  have hca : ContinuousAt a P := correct_continuous (x := fun _ => x)
    (v := fun _ => u) continuousAt_const continuousAt_const hn
  have hcb : ContinuousAt b P := correct_continuous (x := fun _ => v)
    (v := fun _ => u) continuousAt_const continuousAt_const hn
  apply eventually_exposes (correct_continuous hca hcb hnj)
  · have h1 := (value_continuousAt continuousAt_id
      (continuousAt_const (y := u)) s i).eventually_ne hn
    have h2 := (value_continuousAt continuousAt_id hcb s j).eventually_ne hnj
    filter_upwards [h1, h2] with Q h1' h2' k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact correct_preserves (correct_elim x h1') (correct_elim v h1')
    rw [Finset.mem_singleton] at hk
    subst k
    exact correct_elim _ h2'
  · rw [ha, correct_zero _ (hx j (by simp))]
    exact hp

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
