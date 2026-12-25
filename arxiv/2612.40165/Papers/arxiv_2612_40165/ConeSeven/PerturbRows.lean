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

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Papers.arxiv_2612_40165.ConeSeven.GeneralPosition

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Small generic perturbations of the support recurrence

Adjusting one row leaves all preceding rows unchanged. For fixed nonzero
deformation parameter, the generic choices are dense. One can therefore
preserve any finite list of open incidence conditions.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN.GeneralPosition

variable {r : ℕ} {P : Params r} {i : Fin r} {k : ℕ}

/-- Modify precisely the coefficients of row number `i+1`. -/
def adjust (P : Params r) (i : Fin r) (z : Z) : Params r :=
  (P.1, Function.update P.2 i z)

@[simp] theorem adjust_self (P : Params r) (i : Fin r) : adjust P i (P.2 i) = P := by
  simp [adjust]

theorem continuous_adjust (P : Params r) (i : Fin r) : Continuous (adjust P i) := by
  exact continuous_const.prodMk ((continuous_update i).comp
    ((continuous_const (y := P.2)).prodMk continuous_id))

theorem row_adjust (P : Params r) (i : Fin r) (z : Z) (s : Word r) (y : Y) (hk : k ≤ i.val) :
    row (adjust P i z) s y k = row P s y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : k < r := by omega
    have hne : (⟨k, h⟩ : Fin r) ≠ i := fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega
    rw [row_succ _ _ _ h, row_succ _ _ _ h, ih (by omega)]
    simp [adjust, Function.update_of_ne hne]

theorem value_adjust (P : Params r) (i : Fin r) (z : Z) (s : Word r) (y : Y)
    {j : Index r} (hj : j ∈ old r i.val) :
    value (adjust P i z) s y j = value P s y j := by
  cases j with
  | inl k => exact row_adjust _ _ _ _ _ ((mem_old_left _).mp hj)
  | inr j => rfl

theorem regular_adjust (P : Params r) (i : Fin r) (z : Z) (h : Regular P i.val) :
    Regular (adjust P i z) i.val := by
  intro s x hx
  have he : old r i.val ∩ zeroCoords (value (adjust P i z) s x) =
      old r i.val ∩ zeroCoords (value P s x) := by
    ext j
    rw [Finset.mem_inter, Finset.mem_inter, mem_zeroCoords, mem_zeroCoords]
    exact and_congr_right fun hj => by rw [value_adjust _ _ _ _ _ hj]
  rw [he]
  exact h s x hx

theorem new_value (P : Params r) (i : Fin r) (z : Z) (s : Word r) (y : Y) :
    value (adjust P i z) s y (.inl i.succ) =
      z ⬝ᵥ tail y - P.1 * signVal (s (.inl i.castSucc)) * row P s y i.val := by
  rw [value_step, value_left, Fin.val_castSucc, row_adjust _ _ _ _ _ le_rfl]
  simp [adjust]

theorem dense_avoid (hP : P.1 ≠ 0) (i : Fin r) (s : Word r) {y : Y} (hy : y ≠ 0) :
    Dense {z : Z | value (adjust P i z) s y (.inl i.succ) ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨z, hz⟩
  by_cases he : value (adjust P i z) s y (.inl i.succ) = 0
  · have htail : tail y ≠ 0 := by
      intro h
      exact row_ne_zero (P := adjust P i z) hP s hy h (Nat.succ_le_of_lt i.isLt) he
    have hc : Continuous (fun t : ℝ => z + t • tail y) := by fun_prop
    have huv : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • tail y ∈ U :=
      hc.continuousAt.continuousWithinAt.eventually (hu.mem_nhds (by simpa using hz))
    obtain ⟨t, ht, ht'⟩ := (huv.and self_mem_nhdsWithin).exists
    refine ⟨_, ht, ?_⟩
    change value (adjust P i (z + t • tail y)) s y (.inl i.succ) ≠ 0
    rw [new_value, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [new_value] at he
    have hp := mul_ne_zero (show 0 < t from ht').ne' (mt dotProduct_self_eq_zero.mp htail)
    intro e
    exact hp (by linarith)
  exact ⟨z, hz, he⟩

theorem dense_regular_step (hP : P.1 ≠ 0) (i : Fin r) (h : Regular P i.val) :
    Dense {z : Z | Regular (adjust P i z) (i.val + 1)} := by
  let T := {S : Finset (Index r) // S.card = 6}
  have hw (a : Word r × T) : ∃ y : Y, y ≠ 0 ∧ ∀ j ∈ a.2.val, value P a.1 y j = 0 :=
    common_kernel P a.1 a.2.val a.2.property
  choose w hw using hw
  let U (a : Word r × T) :=
    {z : Z | value (adjust P i z) a.1 (w a) (.inl i.succ) ≠ 0}
  have ho (a : Word r × T) : IsOpen (U a) :=
    isOpen_ne_fun ((continuous_value a.1 (.inl i.succ)).comp
      ((continuous_adjust P i).prodMk (continuous_const (y := w a)))) continuous_const
  have hd (a : Word r × T) : Dense (U a) := dense_avoid hP i a.1 (hw a).1
  apply (dense_iInter_of_isOpen ho hd).mono
  intro z hz
  refine regular_step (regular_adjust P i z h) ?_
  intro s S hs hc
  let a : Word r × T := (s, ⟨S, hc⟩)
  refine ⟨w a, ?_, Set.mem_iInter.mp hz a⟩
  intro j hj
  rw [value_adjust _ _ _ _ _ (hs hj)]
  exact (hw a).2 j hj

/-- Inside any open set meeting a fixed nonzero parameter slice, one can
make the first `k` rows regular without changing that parameter. -/
theorem exists_regular (hP : P.1 ≠ 0) {U : Set (Params r)} (ho : IsOpen U) (hu : P ∈ U)
    (hk : k ≤ r) : ∃ Q ∈ U, Q.1 = P.1 ∧ Regular Q k := by
  induction k with
  | zero => exact ⟨P, hu, rfl, regular_zero P⟩
  | succ k ih =>
    obtain ⟨Q, hq, he, h⟩ := ih (by omega)
    let i : Fin r := ⟨k, hk⟩
    have hne : Q.1 ≠ 0 := he ▸ hP
    have hh : (adjust Q i ⁻¹' U).Nonempty := ⟨Q.2 i, by simpa using hq⟩
    obtain ⟨z, hz, hz'⟩ := (dense_regular_step hne i h).exists_mem_open
      (ho.preimage (continuous_adjust Q i)) hh
    exact ⟨adjust Q i z, hz', he, hz⟩

/-- Genericity at fixed nonzero deformation parameter is dense. -/
theorem exists_generic (hP : P.1 ≠ 0) {U : Set (Params r)} (ho : IsOpen U) (hu : P ∈ U) :
    ∃ Q ∈ U, Q.1 = P.1 ∧ Generic Q := by
  obtain ⟨Q, hq, he, h⟩ := exists_regular hP ho hu le_rfl
  exact ⟨Q, hq, he, fun s y hy => by simpa only [old_all, Finset.univ_inter] using h s y hy⟩

/-- All open properties at a limiting system persist at some genuinely
deformed system in general position. -/
theorem exists_good {rows : Rows r} {f : Params r → Prop}
    (hs : ∀ᶠ Q in 𝓝 ((0, rows) : Params r), ∀ s, Exposes Q s ∅)
    (hf : ∀ᶠ Q in 𝓝 ((0, rows) : Params r), f Q) :
    ∃ Q, Good Q ∧ f Q := by
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp (hs.and hf)
  have hc : Continuous (fun t : ℝ => (t, rows)) := by fun_prop
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, (t, rows) ∈ U :=
    hc.continuousAt.continuousWithinAt.eventually (ho.mem_nhds hu)
  obtain ⟨t, ht, ht'⟩ := (hv.and self_mem_nhdsWithin).exists
  have hp : 0 < t := ht'
  obtain ⟨Q, hq, he, h⟩ := exists_generic (P := (t, rows)) hp.ne' ho ht
  exact ⟨Q, ⟨he.symm ▸ hp, (hU hq).1, h⟩, (hU hq).2⟩

end Cubical.ConeSeven.AKN.GeneralPosition

end
end Papers.arxiv_2612_40165
