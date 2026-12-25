module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Tactic

/-!
# ConeClip

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-- Polyhedral cone clipping definition: `RCone`. -/
abbrev RCone := PointedCone ℝ RVec

/-- Finite conic combinations of a finite list of real vectors. -/
def generatedCone {m : ℕ} (v : Fin m → RVec) : RCone where
  carrier := {x | ∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • v i}
  zero_mem' := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨fun i => a i + b i, fun i => add_nonneg (ha i) (hb i),
      by simp [add_smul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ x ⟨a, ha, rfl⟩
    exact ⟨fun i => c * a i, fun i => mul_nonneg hc (ha i),
      by simp [Finset.smul_sum, smul_smul]⟩

theorem generator_mem {m : ℕ} (v : Fin m → RVec) (i : Fin m) :
    v i ∈ generatedCone v := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num,
    by simp⟩

/-- Halfspace clipping balancing lemma for a pointed real cone. -/
theorem clip_balance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : RCone) (v : ι → RVec) (w : κ → RVec) (a : ι → ℝ) (b : κ → ℝ)
    (p : ι → ℝ) (q : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (_hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j)
    (hv : ∀ i, v i ∈ C)
    (hcross : ∀ i j, q j • v i + p i • w j ∈ C)
    (hcut : (∑ j, b j * q j) ≤ ∑ i, a i * p i) :
    (∑ i, a i • v i) + (∑ j, b j • w j) ∈ C := by
  classical
  let P := ∑ i, a i * p i
  let N := ∑ j, b j * q j
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (hq j).le
  have hP : 0 ≤ P := hN.trans hcut
  change N ≤ P at hcut
  by_cases hP0 : P = 0
  · have hN0 : N = 0 := le_antisymm (by simpa [hP0] using hcut) hN
    have hz : ∀ j : κ, b j = 0 := fun j => by
      have hz' : b j * q j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (hb j) (hq j).le).mp hN0 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hz').resolve_right (hq j).ne'
    simp only [hz, zero_smul, Finset.sum_const_zero, add_zero]
    exact C.sum_mem fun i _ => C.smul_mem (ha i) (hv i)
  · have hremain : 0 ≤ P - N := sub_nonneg.mpr hcut
    have hmain : (P - N) • (∑ i, a i • v i) ∈ C :=
      C.smul_mem hremain (C.sum_mem fun i _ => C.smul_mem (ha i) (hv i))
    have hpairs : (∑ i, ∑ j, (a i * b j) • (q j • v i + p i • w j)) ∈ C :=
      C.sum_mem fun i _ => C.sum_mem fun j _ =>
        C.smul_mem (mul_nonneg (ha i) (hb j)) (hcross i j)
    have hid : (P - N) • (∑ i, a i • v i) +
        (∑ i, ∑ j, (a i * b j) • (q j • v i + p i • w j)) =
        P • ((∑ i, a i • v i) + (∑ j, b j • w j)) := by
      simp only [smul_add, Finset.sum_add_distrib, smul_smul]
      have h1 : (∑ i, ∑ j, (a i * b j * q j) • v i) = N • (∑ i, a i • v i) := by
        simp only [← Finset.sum_smul, mul_assoc, ← Finset.mul_sum, N,
          Finset.smul_sum, smul_smul]
        congr 1; funext i; rw [mul_comm]
      have h2 : (∑ i, ∑ j, (a i * b j * p i) • w j) = P • (∑ j, b j • w j) := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul,
          show ∀ i j, a i * b j * p i = a i * p i * b j by intros; ring,
          ← Finset.sum_mul, P, Finset.smul_sum, smul_smul]
      rw [h1, h2]; module
    have hm := C.add_mem hmain hpairs
    rw [hid] at hm
    have hinv := C.smul_mem (inv_nonneg.mpr hP) hm
    simpa only [smul_smul, inv_mul_cancel₀ hP0, one_smul] using hinv

theorem cone_clip {m : ℕ} (C : RCone) (f : RVec →ₗ[ℝ] ℝ) (v : Fin m → RVec) (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hcut : 0 ≤ f (∑ i, a i • v i))
    (hkeep : ∀ i, 0 ≤ f (v i) → v i ∈ C)
    (hpair : ∀ i j, 0 ≤ f (v i) → f (v j) < 0 → (-f (v j)) • v i + f (v i) • v j ∈ C) :
    (∑ i, a i • v i) ∈ C := by
  classical
  let pos := fun i : Fin m => 0 ≤ f (v i)
  have hsplit := Fintype.sum_subtype_add_sum_subtype pos (fun i => a i • v i)
  have hnum := Fintype.sum_subtype_add_sum_subtype pos (fun i => a i * f (v i))
  have hbalance : (∑ j : {i // ¬ pos i}, a j * (-f (v j))) ≤
      ∑ i : {i // pos i}, a i * f (v i) := by
    simp only [map_sum, map_smul, smul_eq_mul] at hcut
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith [hnum]
  rw [← hsplit]
  exact clip_balance C (fun i : {i // pos i} => v i) (fun j : {i // ¬ pos i} => v j)
    (fun i => a i) (fun j => a j) (fun i => f (v i)) (fun j => -f (v j))
    (fun i => ha i) (fun j => ha j) (fun i => i.property)
    (fun j => neg_pos.mpr (lt_of_not_ge j.property))
    (fun i => hkeep i i.property)
    (fun i j => hpair i j i.property (lt_of_not_ge j.property))
    hbalance

/-- Exact integer dot product of two 9-vectors (fast decidable kernel arithmetic). -/
def zdot (h v : ZVec) : ℤ := ∑ j : Fin 9, h j * v j

theorem cutEval_zToR (h v : ZVec) : cutEval h (zToR v) = (zdot h v : ℝ) := by
  simp [cutEval, zToR, zdot]

/-- Integer-scaled nonnegative conic combination: `den > 0`, all weights `w ≥ 0`, and
`∑ (i, w) ∈ ws, w • new i = den • target` in `ℤ^9`. Zero rational GCD overhead! -/
def zcomb {n : ℕ} (r : Fin n → ZVec) : List (Fin n × ℕ) → ZVec
  | [] => fun _ => 0
  | (i, w) :: ws => fun j => (w : ℤ) * r i j + zcomb r ws j

/-- Polyhedral cone clipping definition: `checkZComb`. -/
def checkZComb {n : ℕ} (r : Fin n →
  ZVec) (den : ℕ) (ws : List (Fin n × ℕ)) (target : ZVec) : Bool :=
  (0 < den) && (List.finRange 9).all (fun j => zcomb r ws j == (den : ℤ) * target j)

theorem zcomb_mem_cone {n : ℕ} (C : RCone) (r : Fin n → ZVec)
    (hr : ∀ i, zToR (r i) ∈ C) (ws : List (Fin n × ℕ)) :
    zToR (zcomb r ws) ∈ C := by
  induction ws with
  | nil =>
    have hz : zToR (zcomb r []) = 0 := by ext j; simp [zcomb, zToR]
    rw [hz]; exact C.zero_mem
  | cons p ws ih =>
    obtain ⟨i, w⟩ := p
    have hsplit : zToR (zcomb r ((i, w) :: ws)) = (w : ℝ) • zToR (r i) + zToR (zcomb r ws) := by
      ext j; simp [zcomb, zToR]
    rw [hsplit]
    exact C.add_mem (C.smul_mem (Nat.cast_nonneg w) (hr i)) ih

theorem mem_cone_of_checkZComb {n : ℕ} (C : RCone) (r : Fin n → ZVec)
    (hr : ∀ i, zToR (r i) ∈ C) (den : ℕ) (ws : List (Fin n × ℕ)) (target : ZVec)
    (hok : checkZComb r den ws target = true) :
    zToR target ∈ C := by
  simp only [checkZComb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hok
  obtain ⟨hden, hcoords⟩ := hok
  have heq : zToR (zcomb r ws) = (den : ℝ) • zToR target := by
    ext j
    have hj := hcoords j (List.mem_finRange j)
    simp only [zToR, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hj
  have hmem := zcomb_mem_cone C r hr ws
  rw [heq] at hmem
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hinv := C.smul_mem (inv_nonneg.mpr hdenR.le) hmem
  simpa only [smul_smul, inv_mul_cancel₀ hdenR.ne', one_smul] using hinv

/-- Integer-certificate halfspace clipping: checks every kept ray and every `(pos, neg)`
crossing pair purely in `ℤ` via `checkZComb`, yielding a universal real-cone inclusion! -/
theorem checked_clip_int {m n : ℕ} (old : Fin m → ZVec) (new : Fin n → ZVec) (h : ZVec)
    (keepCert : Fin m → ℕ × List (Fin n × ℕ))
    (pairCert : Fin m → Fin m → ℕ × List (Fin n × ℕ))
    (hkeep : ∀ i : Fin m, 0 ≤ zdot h (old i) →
      checkZComb new (keepCert i).1 (keepCert i).2 (old i) = true)
    (hpairs : ∀ i j : Fin m, 0 ≤ zdot h (old i) → zdot h (old j) < 0 →
      checkZComb new (pairCert i j).1 (pairCert i j).2
        (fun c => (-zdot h (old j)) * old i c + zdot h (old i) * old j c) = true)
    (x : RVec) (hx : x ∈ generatedCone (fun i => zToR (old i)))
    (hcut : 0 ≤ cutEval h x) :
    x ∈ generatedCone (fun i => zToR (new i)) := by
  obtain ⟨a, ha, rfl⟩ := hx
  apply cone_clip _ (cutEval h) (fun i => zToR (old i)) a ha hcut
  · intro i hi
    rw [cutEval_zToR] at hi
    exact mem_cone_of_checkZComb _ new (generator_mem _) _ _ _
      (hkeep i (by exact_mod_cast hi))
  · intro i j hi hj
    rw [cutEval_zToR] at hi hj
    have hmem := mem_cone_of_checkZComb _ new (generator_mem _) _ _ _
      (hpairs i j (by exact_mod_cast hi) (by exact_mod_cast hj))
    have hvec : zToR (fun c => (-zdot h (old j)) * old i c + zdot h (old i) * old j c) =
        (-cutEval h (zToR (old j))) • zToR (old i) + cutEval h (zToR (old i)) • zToR (old j) := by
      ext c
      simp [zToR, cutEval_zToR]
    rwa [hvec] at hmem

end APPTAllP

end

end Papers.appt_spectral_moments
