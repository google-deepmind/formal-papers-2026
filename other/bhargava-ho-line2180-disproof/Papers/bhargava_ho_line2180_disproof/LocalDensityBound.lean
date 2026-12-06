module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.bhargava_ho_line2180_disproof.SingularLocusBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Unconditional Local Density Bound `ρ(p^2) ≤ 14 / p^2` and Proposition 8.5 Analytic Sieve Tail

This module re-exports the finite-field nodal and singular locus bounds (`NodalAndRank1Bounds`,
`SingularLocusBound`) and proves:

1. `card_a4_smooth_mod_p_le`: for every odd prime `p`,
   `#{M ∈ V(𝔽_p) | IsA4Smooth p M} ≤ (p^2 + p + 1) * (p^3 - 1) * p^12`.
2. `card_hensel_fiber_eq`: constructive Hensel linear lifting mod `p^2`, showing that every
   smooth point `M̄ ∈ V(𝔽_p)` has exact fiber cardinality `p^17` inside `{a4Int = 0} ⊂ V(ℤ/p^2ℤ)`.
3. `card_a4_smooth_mod_p2_le`: for every odd prime `p`,
   `#{M ∈ V(ℤ/p^2ℤ) | a4Int M = 0 ∧ IsA4Smooth p (M mod p)} ≤ (p^2 + p + 1) * (p^3 - 1) * p^29`.
4. `card_a4Int_mod_p2_le` (**Headline Unconditional Density Theorem**): for EVERY prime `p ≥ 2`
   (zero excluded primes, zero Lang-Weil),
   `#{M ∈ V(ℤ/p^2ℤ) | a4Int M = 0} ≤ 14 * p^34`,
   with rational density corollary `local_density_a4Int_mod_p2_le` (`ρ(p^2) ≤ 14 / p^2`).
5. **Proposition 8.5 Analytic Sieve Tail (`o_M(1)`)**: defining the real prime-supported density
   `localDensityA4ModP2`, proves global summability (`summable_localDensityA4ModP2`), the explicit
   telescoping tail bound `∑'_{p > M} ρ(p^2) ≤ 14 / M` (`tsum_tail_localDensityA4ModP2_le`), and
   `∑'_{p > M} ρ(p^2) → 0` as `M → ∞` (`tendsto_tail_localDensityA4ModP2_zero`).
-/

namespace Papers.bhargava_ho_line2180_disproof

public section

open scoped BigOperators Matrix

/-! ### Section 1: Reduction Map and Smooth Mod-`p` Cardinality Bound -/

/-- Canonical reduction ring homomorphism `ℤ / p^2 ℤ →+* ℤ / p ℤ`. -/
@[expose] def redModP (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)

/-- Smooth mod-`p` cardinality bound: every smooth point of `{a4Int = 0}` over `𝔽_p` (`p ≠ 2`)
admits a rank-1 slice by `ker_adj6x6_rank1_of_dim_one`, giving at most
`(p^2 + p + 1) * (p^3 - 1) * p^12` smooth points. -/
theorem card_a4_smooth_mod_p_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Fintype.card {M : SymTriple (ZMod p) // IsA4Smooth p M.1} ≤
      (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 12 := by
  classical
  have hp_prime : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd; have hge := hp_prime.two_le; omega
  have himp : ∀ M : SymTriple (ZMod p), IsA4Smooth p M.1 →
      ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
        (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0 ∧
        w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0 := by
    rintro M ⟨ha4, W, hder⟩
    have hdet : (adj6x6 M.1).det = 0 := by simpa [a4Int] using ha4
    have hadj : (adj6x6 M.1).adjugate ≠ 0 := adjugate_ne_zero_of_derivA4_ne_zero hder
    have hdim : Module.finrank (ZMod p) (LinearMap.ker (adj6x6 M.1).mulVecLin) = 1 :=
      finrank_ker_eq_one_of_det_zero_adjugate_ne_zero hdet hadj
    obtain ⟨w, hw, hwa, hwn, _⟩ := ker_adj6x6_rank1_of_dim_one h2 M.2 hdim
    exact ⟨w, hw, hwa, hwn⟩
  have hle : Fintype.card {M : SymTriple (ZMod p) // IsA4Smooth p M.1} ≤
      Fintype.card {M : SymTriple (ZMod p) //
        ∃ w : Fin 3 → ZMod p, w ≠ 0 ∧
          (w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2).adjugate = 0 ∧
          w 0 • M.1 0 + w 1 • M.1 1 + w 2 • M.1 2 ≠ 0} := by
    refine Fintype.card_le_of_injective (fun x => ⟨x.1, himp x.1 x.2⟩) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hxy; exact Subtype.ext (Subtype.mk.inj hxy)
  exact hle.trans (card_rank1_slice_le p)

/-! ### Section 2: Constructive Mod-`p^2` Fiber Bijection and Hensel Linear Lifting -/

private def liftSymTripleInt {n : ℕ} (M : SymTriple (ZMod n)) : SymTriple ℤ :=
  ⟨fun i => symMatOfVec6 (fun j => ((vec6OfSymMat (M.1 i) j).val : ℤ)),
   fun _ => symMatOfVec6_transpose _⟩

private lemma map_liftSymTripleInt {n : ℕ} [NeZero n] (M : SymTriple (ZMod n)) :
    mapTriple (Int.castRingHom (ZMod n)) (liftSymTripleInt M).1 = M.1 := by
  ext i r c
  have h1 : (symMatOfVec6 (fun j => ((vec6OfSymMat (M.1 i) j).val : ℤ))).map
      (Int.castRingHom (ZMod n)) = symMatOfVec6 (vec6OfSymMat (M.1 i)) := by
    ext a b
    rw [Matrix.map_apply]
    match a, b with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp only [symMatOfVec6, Matrix.cons_val, Int.coe_castRingHom, Int.cast_natCast,
        ZMod.natCast_zmod_val]
  have h2 := congrFun (congrFun (h1.trans (symMatOfVec6_vec6OfSymMat (M.2 i))) r) c
  simpa [mapTriple, liftSymTripleInt] using h2

private lemma isSymTriple_mapTriple {R S : Type*} (f : R → S) {M : MatTriple R}
    (hM : IsSymTriple M) : IsSymTriple (mapTriple f M) := by
  intro i; ext r c
  have h := congrFun (congrFun (hM i) r) c
  simpa [mapTriple, Matrix.transpose_apply, Matrix.map_apply] using congrArg f h

private lemma redModP_intCast (p : ℕ) (z : ℤ) :
    redModP p ((z : ZMod (p ^ 2))) = (z : ZMod p) := by
  simp [redModP]

private def fiberMap (p : ℕ) [Fact p.Prime] (Mbar : SymTriple (ZMod p)) (W : SymTriple (ZMod p)) :
    {M : SymTriple (ZMod (p ^ 2)) // mapTriple (redModP p) M.1 = Mbar.1} :=
  let M0 := liftSymTripleInt Mbar
  let W0 := liftSymTripleInt W
  let Msum : MatTriple ℤ := fun i => M0.1 i + (p : ℤ) • W0.1 i
  have hsym : IsSymTriple Msum := fun i => by
    simp only [Msum, Matrix.transpose_add, Matrix.transpose_smul, M0.2 i, W0.2 i]
  ⟨⟨mapTriple (Int.castRingHom (ZMod (p ^ 2))) Msum, isSymTriple_mapTriple _ hsym⟩, by
    ext i r c
    have hM0 : ((M0.1 i r c : ℤ) : ZMod p) = Mbar.1 i r c := by
      have h := congrFun (congrFun (congrFun (map_liftSymTripleInt Mbar) i) r) c
      simpa [mapTriple, Matrix.map_apply, Int.coe_castRingHom] using h
    change redModP p ((Int.castRingHom (ZMod (p ^ 2))) (Msum i r c)) = Mbar.1 i r c
    rw [Int.coe_castRingHom, redModP_intCast]
    simp only [Msum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      hM0, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]⟩

private lemma fiberMap_bijective (p : ℕ) [Fact p.Prime] (Mbar : SymTriple (ZMod p)) :
    Function.Bijective (fiberMap p Mbar) := by
  have hp_prime : p.Prime := Fact.out
  have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  let M0 := liftSymTripleInt Mbar
  constructor
  · intro W1 W2 h12
    let W10 := liftSymTripleInt W1
    let W20 := liftSymTripleInt W2
    apply Subtype.ext; ext i r c
    have heq := congrFun (congrFun (congrFun (congrArg (fun x => x.1.1) h12) i) r) c
    simp only [fiberMap, mapTriple, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Int.coe_castRingHom, smul_eq_mul] at heq
    have hsub0 : (((p : ℤ) * (W10.1 i r c - W20.1 i r c) : ℤ) : ZMod (p ^ 2)) = 0 := by
      change ((M0.1 i r c + (p : ℤ) * W10.1 i r c : ℤ) : ZMod (p ^ 2)) =
        ((M0.1 i r c + (p : ℤ) * W20.1 i r c : ℤ) : ZMod (p ^ 2)) at heq
      push_cast at heq ⊢
      linear_combination heq
    have hdvd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * (W10.1 i r c - W20.1 i r c) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hsub0
    have hdvd1 : (p : ℤ) ∣ W10.1 i r c - W20.1 i r c := by
      have hdvd2' : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * (W10.1 i r c - W20.1 i r c) := by
        simpa [sq] using hdvd2
      exact (mul_dvd_mul_iff_left hpZ).mp hdvd2'
    have hmodp : ((W10.1 i r c - W20.1 i r c : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd1
    have hW1 : ((W10.1 i r c : ℤ) : ZMod p) = W1.1 i r c := by
      have h := congrFun (congrFun (congrFun (map_liftSymTripleInt W1) i) r) c
      simpa [mapTriple, Matrix.map_apply, Int.coe_castRingHom] using h
    have hW2 : ((W20.1 i r c : ℤ) : ZMod p) = W2.1 i r c := by
      have h := congrFun (congrFun (congrFun (map_liftSymTripleInt W2) i) r) c
      simpa [mapTriple, Matrix.map_apply, Int.coe_castRingHom] using h
    rw [Int.cast_sub, hW1, hW2, sub_eq_zero] at hmodp
    exact hmodp
  · rintro ⟨M, hMred⟩
    let Mint := liftSymTripleInt M
    let W : SymTriple (ZMod p) :=
      ⟨fun i => symMatOfVec6 (fun j =>
          Int.castRingHom (ZMod p)
            ((vec6OfSymMat (Mint.1 i) j - vec6OfSymMat (M0.1 i) j) / (p : ℤ))),
       fun _ => symMatOfVec6_transpose _⟩
    refine ⟨W, Subtype.ext (Subtype.ext ?_)⟩
    let W0 := liftSymTripleInt W
    have hdiff_dvd : ∀ i r c, (p : ℤ) ∣ Mint.1 i r c - M0.1 i r c := by
      intro i r c
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      have hMint : ((Mint.1 i r c : ℤ) : ZMod (p ^ 2)) = M.1 i r c := by
        have h := congrFun (congrFun (congrFun (map_liftSymTripleInt M) i) r) c
        simpa [mapTriple, Matrix.map_apply, Int.coe_castRingHom] using h
      have hM0 : ((M0.1 i r c : ℤ) : ZMod p) = Mbar.1 i r c := by
        have h := congrFun (congrFun (congrFun (map_liftSymTripleInt Mbar) i) r) c
        simpa [mapTriple, Matrix.map_apply, Int.coe_castRingHom] using h
      have hred : redModP p (M.1 i r c) = Mbar.1 i r c := by
        have h := congrFun (congrFun (congrFun hMred i) r) c
        simpa [mapTriple, Matrix.map_apply] using h
      rw [Int.cast_sub, ← redModP_intCast p (Mint.1 i r c), hMint, hred, hM0, sub_self]
    have hWval : ∀ i r c,
        W.1 i r c = Int.castRingHom (ZMod p) ((Mint.1 i r c - M0.1 i r c) / (p : ℤ)) := by
      intro i r c
      have hsymMint : ∀ a b, Mint.1 i a b = Mint.1 i b a := fun a b => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (Mint.2 i) b) a
      have hsymM0 : ∀ a b, M0.1 i a b = M0.1 i b a := fun a b => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (M0.2 i) b) a
      match r, c with
      | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 2 => rfl
      | 1, 0 => simp [W, symMatOfVec6, vec6OfSymMat, hsymMint 1 0, hsymM0 1 0]
      | 2, 0 => simp [W, symMatOfVec6, vec6OfSymMat, hsymMint 2 0, hsymM0 2 0]
      | 2, 1 => simp [W, symMatOfVec6, vec6OfSymMat, hsymMint 2 1, hsymM0 2 1]
    ext i r c
    have hMint : ((Mint.1 i r c : ℤ) : ZMod (p ^ 2)) = M.1 i r c := by
      have h := congrFun (congrFun (congrFun (map_liftSymTripleInt M) i) r) c
      simpa [mapTriple, Matrix.map_apply, Int.coe_castRingHom] using h
    have hW0p : ((W0.1 i r c : ℤ) : ZMod p) =
        Int.castRingHom (ZMod p) ((Mint.1 i r c - M0.1 i r c) / (p : ℤ)) := by
      have h := congrFun (congrFun (congrFun (map_liftSymTripleInt W) i) r) c
      rw [← hWval i r c]
      simpa [mapTriple, Matrix.map_apply, Int.coe_castRingHom] using h
    have hdvdW : (p : ℤ) ∣ W0.1 i r c - (Mint.1 i r c - M0.1 i r c) / (p : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      rw [Int.cast_sub, hW0p, Int.coe_castRingHom, sub_self]
    have hdvd_full : ((p ^ 2 : ℕ) : ℤ) ∣ M0.1 i r c + (p : ℤ) * W0.1 i r c - Mint.1 i r c := by
      have hmul : (p : ℤ) * (p : ℤ) ∣
          (p : ℤ) * (W0.1 i r c - (Mint.1 i r c - M0.1 i r c) / (p : ℤ)) :=
        mul_dvd_mul_left (p : ℤ) hdvdW
      have hdiv_mul : (p : ℤ) * ((Mint.1 i r c - M0.1 i r c) / (p : ℤ)) =
          Mint.1 i r c - M0.1 i r c := Int.mul_ediv_cancel' (hdiff_dvd i r c)
      have heq_alg : (p : ℤ) * (W0.1 i r c - (Mint.1 i r c - M0.1 i r c) / (p : ℤ)) =
          M0.1 i r c + (p : ℤ) * W0.1 i r c - Mint.1 i r c := by
        rw [mul_sub, hdiv_mul]; ring
      rw [heq_alg] at hmul
      simpa [sq] using hmul
    have hz : ((M0.1 i r c + (p : ℤ) * W0.1 i r c - Mint.1 i r c : ℤ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hdvd_full
    have hz' : ((M0.1 i r c + (p : ℤ) * W0.1 i r c : ℤ) : ZMod (p ^ 2)) =
        ((Mint.1 i r c : ℤ) : ZMod (p ^ 2)) := sub_eq_zero.mp (by simpa using hz)
    simp only [fiberMap, mapTriple, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Int.coe_castRingHom, smul_eq_mul]
    rw [← hMint]
    simpa [M0, W0] using hz'

private lemma card_fiber_mod_p2 (p : ℕ) [Fact p.Prime] (Mbar : SymTriple (ZMod p)) :
    Fintype.card {M : SymTriple (ZMod (p ^ 2)) // mapTriple (redModP p) M.1 = Mbar.1} =
      p ^ 18 := by
  rw [← Fintype.card_congr (Equiv.ofBijective (fiberMap p Mbar) (fiberMap_bijective p Mbar)),
    card_symTriple_zmod]

/-- **Constructive Hensel Linear Lifting Mod `p^2`**: for any smooth point `M̄ ∈ V(𝔽_p)` of
`{a4Int = 0}`, the exact number of lifts `M ∈ V(ℤ / p^2 ℤ)` with `M ≡ M̄ (mod p)` and
`a4Int M = 0 (mod p^2)` is `p ^ 17`. -/
theorem card_hensel_fiber_eq (p : ℕ) [Fact p.Prime] (Mbar : SymTriple (ZMod p))
    (hsm : IsA4Smooth p Mbar.1) :
    Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
      mapTriple (redModP p) M.1 = Mbar.1 ∧ a4Int M.1 = 0} = p ^ 17 := by
  have hp_prime : p.Prime := Fact.out
  have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  let M0 := liftSymTripleInt Mbar
  have ha4_dvd : (p : ℤ) ∣ a4Int M0.1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have h1 := map_a4Int (Int.castRingHom (ZMod p)) M0.1
    rw [map_liftSymTripleInt Mbar] at h1
    simpa [Int.coe_castRingHom, hsm.1] using h1
  let q0 : ℤ := a4Int M0.1 / (p : ℤ)
  have hq0 : a4Int M0.1 = (p : ℤ) * q0 := (Int.mul_ediv_cancel' ha4_dvd).symm
  let c0 : ZMod p := -(q0 : ZMod p)
  -- Translate a4Int (fiberMap W) = 0 to derivA4 Mbar W = c0.
  let eFib := Equiv.ofBijective (fiberMap p Mbar) (fiberMap_bijective p Mbar)
  have hcond : ∀ W : SymTriple (ZMod p),
      a4Int (eFib W).1.1 = 0 ↔ derivA4 Mbar.1 W.1 = c0 := by
    intro W
    let W0 := liftSymTripleInt W
    let Msum : MatTriple ℤ := fun i => M0.1 i + (p : ℤ) • W0.1 i
    have hmap : a4Int (eFib W).1.1 = ((a4Int Msum : ℤ) : ZMod (p ^ 2)) := by
      have h := map_a4Int (Int.castRingHom (ZMod (p ^ 2))) Msum
      simpa [eFib, fiberMap, Int.coe_castRingHom, M0, W0, Msum] using h.symm
    have hmod := a4Int_add_smul_mod_sq M0.1 W0.1 (p : ℤ)
    have hder_map : ((derivA4 M0.1 W0.1 : ℤ) : ZMod p) = derivA4 Mbar.1 W.1 := by
      have h := map_derivA4 (Int.castRingHom (ZMod p)) M0.1 W0.1
      rw [map_liftSymTripleInt Mbar, map_liftSymTripleInt W] at h
      simpa [Int.coe_castRingHom] using h
    rw [hmap, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; rfl
    rw [hsq, Int.ModEq.dvd_iff hmod, hq0, ← mul_add, sq, mul_dvd_mul_iff_left hpZ,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hder_map]
    constructor
    · intro h; simp only [c0]; exact eq_neg_of_add_eq_zero_right h
    · intro h; rw [h]; simp [c0]
  have hcard1 :
      Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
        mapTriple (redModP p) M.1 = Mbar.1 ∧ a4Int M.1 = 0} =
      Fintype.card {W : SymTriple (ZMod p) // derivA4 Mbar.1 W.1 = c0} := by
    let e1 : {M : SymTriple (ZMod (p ^ 2)) //
        mapTriple (redModP p) M.1 = Mbar.1 ∧ a4Int M.1 = 0} ≃
        {x : {M : SymTriple (ZMod (p ^ 2)) // mapTriple (redModP p) M.1 = Mbar.1} //
          a4Int x.1.1 = 0} :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e1]
    exact (Fintype.card_congr (Equiv.subtypeEquiv eFib (fun W => (hcond W).symm))).symm
  rw [hcard1]
  -- Count the affine hyperplane `{W | derivA4 Mbar W = c0}` via `Wstar` with nonzero derivative.
  obtain ⟨Wstar, hWstar⟩ := hsm.2
  let dstar : ZMod p := derivA4 Mbar.1 Wstar.1
  have hdstar : dstar ≠ 0 := hWstar
  let eHyp : {W : SymTriple (ZMod p) // derivA4 Mbar.1 W.1 = c0} × ZMod p ≃
      SymTriple (ZMod p) :=
    { toFun := fun wt =>
        ⟨fun i => wt.1.1.1 i + wt.2 • Wstar.1 i, fun i => by
          simp only [Matrix.transpose_add, Matrix.transpose_smul, wt.1.1.2 i, Wstar.2 i]⟩
      invFun := fun U =>
        let t : ZMod p := (derivA4 Mbar.1 U.1 - c0) / dstar
        (⟨⟨fun i => U.1 i + (-t) • Wstar.1 i, fun i => by
            simp only [Matrix.transpose_add, Matrix.transpose_smul, U.2 i, Wstar.2 i]⟩, by
          rw [derivA4_add_right, derivA4_smul_right]
          change derivA4 Mbar.1 U.1 + -t * dstar = c0
          simp only [t, neg_mul, div_mul_cancel₀ _ hdstar]
          ring⟩, t)
      left_inv := by
        rintro ⟨⟨W, hWc⟩, t⟩
        have ht : (derivA4 Mbar.1 (fun i => W.1 i + t • Wstar.1 i) - c0) / dstar = t := by
          rw [derivA4_add_right, derivA4_smul_right, hWc]
          change (c0 + t * dstar - c0) / dstar = t
          rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hWstar]
        apply Prod.ext
        · apply Subtype.ext; apply Subtype.ext; ext i r c
          simp only [ht, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        · exact ht
      right_inv := by
        intro U
        apply Subtype.ext; ext i r c
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring }
  have hmul := Fintype.card_congr eHyp
  rw [Fintype.card_prod, ZMod.card, card_symTriple_zmod] at hmul
  have hpow : p ^ 18 = p ^ 17 * p := by ring
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul

/-! ### Section 3: Smooth and Singular Mod-`p^2` Cardinality Bounds -/

private lemma card_mod_p2_eq_sum_fibers (p : ℕ) [Fact p.Prime]
    (P : MatTriple (ZMod p) → Prop) [DecidablePred P] :
    Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
      a4Int M.1 = 0 ∧ P (mapTriple (redModP p) M.1)} =
    ∑ Mbar : {Mbar : SymTriple (ZMod p) // P Mbar.1},
      Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
        mapTriple (redModP p) M.1 = Mbar.1.1 ∧ a4Int M.1 = 0} := by
  let e : {M : SymTriple (ZMod (p ^ 2)) //
      a4Int M.1 = 0 ∧ P (mapTriple (redModP p) M.1)} ≃
      Σ Mbar : {Mbar : SymTriple (ZMod p) // P Mbar.1},
        {M : SymTriple (ZMod (p ^ 2)) //
          mapTriple (redModP p) M.1 = Mbar.1.1 ∧ a4Int M.1 = 0} :=
    { toFun := fun M =>
        ⟨⟨⟨mapTriple (redModP p) M.1.1, isSymTriple_mapTriple _ M.1.2⟩, M.2.2⟩,
         ⟨M.1, rfl, M.2.1⟩⟩
      invFun := fun s => ⟨s.2.1, s.2.2.2, by rw [s.2.2.1]; exact s.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨Mbar, hP⟩, ⟨M, hred, ha4⟩⟩
        cases Mbar with | mk Mbarv Mbarsym =>
        dsimp only at hred
        subst hred
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

/-- **Smooth Mod-`p^2` Cardinality Bound**: for every odd prime `p`, the number of triples
`M ∈ V(ℤ / p^2 ℤ)` with `a4Int M = 0` whose reduction mod `p` is smooth on `{a4Int = 0}` is at
most `(p^2 + p + 1) * (p^3 - 1) * p^29`. -/
theorem card_a4_smooth_mod_p2_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
      a4Int M.1 = 0 ∧ IsA4Smooth p (mapTriple (redModP p) M.1)} ≤
      (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 29 := by
  rw [card_mod_p2_eq_sum_fibers p (IsA4Smooth p)]
  have hterm : ∀ Mbar : {Mbar : SymTriple (ZMod p) // IsA4Smooth p Mbar.1},
      Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
        mapTriple (redModP p) M.1 = Mbar.1.1 ∧ a4Int M.1 = 0} = p ^ 17 :=
    fun Mbar => card_hensel_fiber_eq p Mbar.1 Mbar.2
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc Fintype.card {Mbar : SymTriple (ZMod p) // IsA4Smooth p Mbar.1} * p ^ 17
      ≤ ((p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 12) * p ^ 17 :=
        Nat.mul_le_mul_right _ (card_a4_smooth_mod_p_le p hp2)
    _ = (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 29 := by ring

private lemma card_a4_sing_mod_p2_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
      a4Int M.1 = 0 ∧ IsA4Sing p (mapTriple (redModP p) M.1)} ≤ 12 * p ^ 34 := by
  rw [card_mod_p2_eq_sum_fibers p (IsA4Sing p)]
  have hterm : ∀ Mbar : {Mbar : SymTriple (ZMod p) // IsA4Sing p Mbar.1},
      Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
        mapTriple (redModP p) M.1 = Mbar.1.1 ∧ a4Int M.1 = 0} ≤ p ^ 18 := by
    intro Mbar
    calc Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
            mapTriple (redModP p) M.1 = Mbar.1.1 ∧ a4Int M.1 = 0}
        ≤ Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
            mapTriple (redModP p) M.1 = Mbar.1.1} := by
          refine Fintype.card_le_of_injective (fun x => ⟨x.1, x.2.1⟩) ?_
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hxy; exact Subtype.ext (Subtype.mk.inj hxy)
      _ = p ^ 18 := card_fiber_mod_p2 p Mbar.1
  calc ∑ Mbar : {Mbar : SymTriple (ZMod p) // IsA4Sing p Mbar.1},
          Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
            mapTriple (redModP p) M.1 = Mbar.1.1 ∧ a4Int M.1 = 0}
      ≤ ∑ _Mbar : {Mbar : SymTriple (ZMod p) // IsA4Sing p Mbar.1}, p ^ 18 :=
        Finset.sum_le_sum fun Mbar _ => hterm Mbar
    _ = Fintype.card {Mbar : SymTriple (ZMod p) // IsA4Sing p Mbar.1} * p ^ 18 := by
        simp [Finset.sum_const, Finset.card_univ]
    _ ≤ (12 * p ^ 16) * p ^ 18 := Nat.mul_le_mul_right _ (card_a4_sing_le_twelve p hp5)
    _ = 12 * p ^ 34 := by ring

/-! ### Section 4: Headline Unconditional Local Density Bound for ALL Primes `p ≥ 2` -/

/-- **Headline Unconditional Mod-`p^2` Cardinality Bound (ZERO Excluded Primes!)**: for EVERY
prime `p ≥ 2`, the vanishing locus `{M ∈ V(ℤ / p^2 ℤ) | a4Int M = 0}` has cardinality at most
`14 * p ^ 34`. -/
theorem card_a4Int_mod_p2_le (p : ℕ) [Fact p.Prime] :
    Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0} ≤ 14 * p ^ 34 := by
  have hp_prime : p.Prime := Fact.out
  by_cases hp5 : 5 ≤ p
  · have hp2 : p ≠ 2 := by omega
    have hsplit : ∀ M : SymTriple (ZMod (p ^ 2)), a4Int M.1 = 0 →
        (a4Int M.1 = 0 ∧ IsA4Smooth p (mapTriple (redModP p) M.1)) ∨
        (a4Int M.1 = 0 ∧ IsA4Sing p (mapTriple (redModP p) M.1)) := by
      intro M ha4
      have hred0 : a4Int (mapTriple (redModP p) M.1) = 0 := by
        rw [← map_a4Int (redModP p) M.1, ha4, map_zero]
      by_cases hex : ∃ W : SymTriple (ZMod p), derivA4 (mapTriple (redModP p) M.1) W.1 ≠ 0
      · exact Or.inl ⟨ha4, hred0, hex⟩
      · push Not at hex
        exact Or.inr ⟨ha4, hred0, hex⟩
    have hle1 : Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0} ≤
        Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
          a4Int M.1 = 0 ∧ IsA4Smooth p (mapTriple (redModP p) M.1)} +
        Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
          a4Int M.1 = 0 ∧ IsA4Sing p (mapTriple (redModP p) M.1)} := by
      calc Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0}
          ≤ Fintype.card {M : SymTriple (ZMod (p ^ 2)) //
              (a4Int M.1 = 0 ∧ IsA4Smooth p (mapTriple (redModP p) M.1)) ∨
              (a4Int M.1 = 0 ∧ IsA4Sing p (mapTriple (redModP p) M.1))} := by
            refine Fintype.card_le_of_injective (fun x => ⟨x.1, hsplit x.1 x.2⟩) ?_
            rintro ⟨a, ha⟩ ⟨b, hb⟩ hxy; exact Subtype.ext (Subtype.mk.inj hxy)
        _ ≤ _ := by
            rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, Finset.filter_or]
            exact Finset.card_union_le _ _
    have hsm : (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 29 ≤ 2 * p ^ 34 := by
      have hQ : p ^ 2 + p + 1 ≤ 2 * p ^ 2 := by nlinarith
      have hsub : p ^ 3 - 1 ≤ p ^ 3 := Nat.sub_le _ _
      calc (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 29
          ≤ (2 * p ^ 2) * p ^ 3 * p ^ 29 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hQ hsub)
        _ = 2 * p ^ 34 := by ring
    calc Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0}
        ≤ (p ^ 2 + p + 1) * (p ^ 3 - 1) * p ^ 29 + 12 * p ^ 34 :=
          hle1.trans (Nat.add_le_add (card_a4_smooth_mod_p2_le p hp2)
            (card_a4_sing_mod_p2_le p hp5))
      _ ≤ 2 * p ^ 34 + 12 * p ^ 34 := Nat.add_le_add_right hsm _
      _ = 14 * p ^ 34 := by ring
  · have hp3 : p ≤ 3 := by
      have hlt : p < 5 := Nat.lt_of_not_ge hp5
      have hne4 : p ≠ 4 := fun h => by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      omega
    have hp2le : p ^ 2 ≤ 14 := by nlinarith
    calc Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0}
        ≤ Fintype.card (SymTriple (ZMod (p ^ 2))) := Fintype.card_subtype_le _
      _ = (p ^ 2) ^ 18 := card_symTriple_zmod (p ^ 2)
      _ = p ^ 2 * p ^ 34 := by ring
      _ ≤ 14 * p ^ 34 := Nat.mul_le_mul_right _ hp2le

/-- **Rational Local Density Corollary**: for EVERY prime `p ≥ 2`, the mod-`p^2` local density
`ρ(p^2) = #{M ∈ V(ℤ / p^2 ℤ) | a4Int M = 0} / |V(ℤ / p^2 ℤ)|` satisfies `ρ(p^2) ≤ 14 / p^2`. -/
theorem local_density_a4Int_mod_p2_le (p : ℕ) [Fact p.Prime] :
    (Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0} : ℚ) /
      (Fintype.card (SymTriple (ZMod (p ^ 2))) : ℚ) ≤ 14 / (p : ℚ) ^ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hppos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_prime.pos
  have hden : (Fintype.card (SymTriple (ZMod (p ^ 2))) : ℚ) = (p : ℚ) ^ 36 := by
    rw [card_symTriple_zmod (p ^ 2)]
    push_cast; ring
  have hnum : (Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0} : ℚ) ≤
      14 * (p : ℚ) ^ 34 := by
    exact_mod_cast card_a4Int_mod_p2_le p
  rw [hden, div_le_div_iff₀ (pow_pos hppos 36) (pow_pos hppos 2)]
  calc (Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0} : ℚ) * (p : ℚ) ^ 2
      ≤ (14 * (p : ℚ) ^ 34) * (p : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (pow_nonneg hppos.le 2)
    _ = 14 * (p : ℚ) ^ 36 := by ring

/-! ### Section 5: Bhargava-Ho Proposition 8.5 Analytic Sieve Tail (`o_M(1)`) -/

/-- Prime-supported real-valued mod-`p^2` local density of `{a4Int = 0}`, equal to
`#{M ∈ V(ℤ / p^2 ℤ) | a4Int M = 0} / |V(ℤ / p^2 ℤ)|` for prime `p` and `0` otherwise. -/
@[expose] noncomputable def localDensityA4ModP2 (p : ℕ) : ℝ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    (Fintype.card {M : SymTriple (ZMod (p ^ 2)) // a4Int M.1 = 0} : ℝ) /
      (Fintype.card (SymTriple (ZMod (p ^ 2))) : ℝ)
  else 0

/-- Nonnegativity of `localDensityA4ModP2 p` for every `p : ℕ`. -/
theorem localDensityA4ModP2_nonneg (p : ℕ) : 0 ≤ localDensityA4ModP2 p := by
  unfold localDensityA4ModP2
  split_ifs with h
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Pointwise upper bound `localDensityA4ModP2 p ≤ 14 / p^2` for every `p : ℕ`. -/
theorem localDensityA4ModP2_le (p : ℕ) : localDensityA4ModP2 p ≤ 14 / (p : ℝ) ^ 2 := by
  unfold localDensityA4ModP2
  split_ifs with h
  · have : Fact p.Prime := ⟨h⟩
    have hr := Rat.cast_le (K := ℝ).mpr (local_density_a4Int_mod_p2_le p)
    simpa using hr
  · exact div_nonneg (by norm_num) (sq_nonneg _)

/-- **Global Summability**: the mod-`p^2` local densities of `{a4Int = 0}` over all primes `p`
form a summable real series. -/
theorem summable_localDensityA4ModP2 : Summable localDensityA4ModP2 := by
  have hinv : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have hmaj : Summable (fun n : ℕ => 14 / (n : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hinv.mul_left 14
  exact Summable.of_nonneg_of_le localDensityA4ModP2_nonneg localDensityA4ModP2_le hmaj

/-- **Explicit Sieve Tail Bound**: for every `M ≥ 1`,
`∑'_{p > M} localDensityA4ModP2 p ≤ 14 / M`, proved via the elementary telescoping bound
`1 / k^2 ≤ 1 / (k - 1) - 1 / k`. -/
theorem tsum_tail_localDensityA4ModP2_le (M : ℕ) (hM : 1 ≤ M) :
    ∑' p : {p : ℕ // M < p}, localDensityA4ModP2 p.1 ≤ 14 / (M : ℝ) := by
  refine Real.tsum_le_of_sum_le (fun p => localDensityA4ModP2_nonneg p.1) fun u => ?_
  let d : ℕ := u.sup Subtype.val - M
  let φ : ℕ → ℕ := fun i => M + 1 + i
  have hφ_inj : Function.Injective φ := fun a b hab => by
    dsimp only [φ] at hab; omega
  have hsub : u.image Subtype.val ⊆ (Finset.range d).image φ := by
    intro k hk
    rw [Finset.mem_image] at hk ⊢
    obtain ⟨x, hxu, rfl⟩ := hk
    have hgt : M < x.1 := x.2
    have hle : x.1 ≤ u.sup Subtype.val := Finset.le_sup (f := Subtype.val) hxu
    refine ⟨x.1 - (M + 1), Finset.mem_range.mpr ?_, ?_⟩
    · dsimp only [d]; omega
    · dsimp only [φ]; omega
  have htele : ∀ i : ℕ,
      14 / ((M + 1 + i : ℕ) : ℝ) ^ 2 ≤
        14 * (1 / ((M + i : ℕ) : ℝ) - 1 / ((M + (i + 1) : ℕ) : ℝ)) := by
    intro i
    have hMi : (0 : ℝ) < ((M + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1i : (0 : ℝ) < ((M + 1 + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((M + (i + 1) : ℕ) : ℝ) = ((M + 1 + i : ℕ) : ℝ) := by
      congr 1; omega
    have hcast2 : ((M + 1 + i : ℕ) : ℝ) = ((M + i : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast]
    have hdiff : 1 / ((M + i : ℕ) : ℝ) - 1 / ((M + 1 + i : ℕ) : ℝ) =
        1 / (((M + i : ℕ) : ℝ) * ((M + 1 + i : ℕ) : ℝ)) := by
      field_simp
      linarith [hcast2]
    rw [hdiff]
    have hle : ((M + i : ℕ) : ℝ) * ((M + 1 + i : ℕ) : ℝ) ≤ ((M + 1 + i : ℕ) : ℝ) ^ 2 := by
      nlinarith [hcast2]
    have hinv : 1 / ((M + 1 + i : ℕ) : ℝ) ^ 2 ≤
        1 / (((M + i : ℕ) : ℝ) * ((M + 1 + i : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hMi hM1i) hle
    have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 14)
    rwa [mul_one_div] at hmul
  calc ∑ x ∈ u, localDensityA4ModP2 x.1
      ≤ ∑ x ∈ u, 14 / (x.1 : ℝ) ^ 2 := Finset.sum_le_sum fun x _ => localDensityA4ModP2_le x.1
    _ = ∑ k ∈ u.image Subtype.val, 14 / (k : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    _ ≤ ∑ k ∈ (Finset.range d).image φ, 14 / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          div_nonneg (by norm_num) (sq_nonneg _)
    _ = ∑ i ∈ Finset.range d, 14 / ((M + 1 + i : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
    _ ≤ ∑ i ∈ Finset.range d,
          14 * (1 / ((M + i : ℕ) : ℝ) - 1 / ((M + (i + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => htele i
    _ = 14 * ∑ i ∈ Finset.range d,
          (1 / ((M + i : ℕ) : ℝ) - 1 / ((M + (i + 1) : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = 14 * (1 / ((M + 0 : ℕ) : ℝ) - 1 / ((M + d : ℕ) : ℝ)) := by
        rw [Finset.sum_range_sub' (fun i => 1 / ((M + i : ℕ) : ℝ)) d]
    _ ≤ 14 * (1 / (M : ℝ)) := by
        have hnonneg : (0 : ℝ) ≤ 1 / ((M + d : ℕ) : ℝ) :=
          div_nonneg (by norm_num) (Nat.cast_nonneg _)
        simp only [Nat.add_zero]
        nlinarith
    _ = 14 / (M : ℝ) := by ring

/-- **Bhargava-Ho Proposition 8.5 `o_M(1)` Analytic Sieve Tail**: the tail sum
`∑'_{p > M} localDensityA4ModP2 p` tends to `0` as `M → ∞`, unconditionally rescuing the
Proposition 8.5 tail estimate without Lang-Weil or excluded primes. -/
theorem tendsto_tail_localDensityA4ModP2_zero :
    Filter.Tendsto (fun M : ℕ ↦ ∑' p : {p : ℕ // M < p}, localDensityA4ModP2 p.1)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat 14) ?_ ?_
  · exact Filter.Eventually.of_forall fun M =>
      tsum_nonneg fun p => localDensityA4ModP2_nonneg p.1
  · exact Filter.eventually_atTop.mpr ⟨1, fun M hM => tsum_tail_localDensityA4ModP2_le M hM⟩

end

end Papers.bhargava_ho_line2180_disproof
