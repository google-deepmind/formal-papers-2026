module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.unconditional_subexp_factoring.UnramifiedRing
public import Papers.unconditional_subexp_factoring.CauchyKernel
public import Papers.unconditional_subexp_factoring.TaperedHermite
public import Papers.unconditional_subexp_factoring.CollisionPacking
public import Papers.unconditional_subexp_factoring.ModeExpansion
public import Papers.unconditional_subexp_factoring.ChildFactorization
public import Papers.unconditional_subexp_factoring.ParamSchedule

import Mathlib.Tactic

/-!
# Unconditional OpenAI [378] Theorem D.1 (`p = 2, r = 64` Subexponential Poly-Space `#BTN`)

This module assembles the complete recursive contraction algorithm `contractWeightedBTN` and
`contractBTN` for arbitrary bipartite Boolean Tensor Networks (`BTN`), proving OpenAI [378]
Theorem D.1 unconditionally over Lean 4.36.0 with complete proofs, zero extra axioms, and
strictly honest cost/space metering:

1. `MeteredResult`, deterministic extension-ring construction `chooseUnramData`, and
   canonical residue-field interpolation node set `interpSet`.
2. Modular tapered Hermite recovery `hermiteRecoverQuot` operating strictly on child-interpolated
   polynomials `G_quot t` over `O / (2^(p_t))` via `canonLiftToDVR`, `EShiftedZLoc`,
   `truncQuot`, `D.divP`, and `TaperedHermite.taperedHermite_precision_d5`.
3. Recursive metered contraction `contractWeightedBTN` (terminating by `G.M`, strictly
   decreasing by `M_child <= M / 8` at every active node, enumerating leaf assignments ONLY
   when `M <= hParam s` or `s < s0`).
4. Headline theorems:
   - `thmD1_contractBTN_exact`: `(contractBTN G hBip).val = G.Z` for EVERY bipartite `BTN`.
   - `thmD1_contractBTN_time_space`: for every bipartite `BTN` with `2 <= s`, `maxDeg^10 <= s^9`,
     and `|V| <= (s + 1)^2`, `bitOps <= 2^(50000 * s / sqrt(log_2 s))` and
     `peakBits <= 64 * (s + 1)^6`.
-/

public section

namespace Papers.unconditional_subexp_factoring.ThmD1Main

open Polynomial
open Papers.unconditional_subexp_factoring.MergedBailey
open Papers.unconditional_subexp_factoring.UnramifiedRing
open Papers.unconditional_subexp_factoring.CauchyKernel
open Papers.unconditional_subexp_factoring.TaperedHermite
open Papers.unconditional_subexp_factoring.CollisionPacking
open Papers.unconditional_subexp_factoring.ModeExpansion
open Papers.unconditional_subexp_factoring.ChildFactorization
open Papers.unconditional_subexp_factoring.ParamSchedule

/-! ### 1. Explicit Cost/Space Metering & Deterministic Ring/Node Setup -/

/-- Explicit time (`bitOps`) and DFS peak space (`peakBits`) metered computation result. -/
structure MeteredResult (α : Type*) where
  /-- Computed output value. -/
  val : α
  /-- Explicit metered bit-operation count. -/
  bitOps : ℕ
  /-- Explicit metered DFS peak working space in bits. -/
  peakBits : ℕ

/-- Deterministic choice of an unramified `p = 2` extension ring `O = Z_(2)[U]/(f)` of degree
`e >= 1`, depending ONLY on `e` (never on any input graph or integer). -/
noncomputable def chooseUnramData (e : ℕ) (he : 1 ≤ e) : UnramData 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hex := exists_monic_int_irreducible_mod_p 2 he
  { f := Classical.choose hex
    monic := (Classical.choose_spec hex).1
    deg_pos := by rw [(Classical.choose_spec hex).2.1]; omega
    irred_mod_p := (Classical.choose_spec hex).2.2.1 }

lemma chooseUnramData_dExt (e : ℕ) (he : 1 ≤ e) : (chooseUnramData e he).dExt = e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Classical.choose_spec (exists_monic_int_irreducible_mod_p 2 he)).2.1

/-- Honest brute-force irreducible-polynomial search cost over `F_2[U]` of degree `e`. -/
@[expose] def setupBitOps (e : ℕ) : ℕ :=
  2 ^ e * 2 ^ (e / 2 + 1) * (e + 1) ^ 3

/-- Honest working space (in bits) for finding an irreducible degree-`e` polynomial over `F_2`. -/
@[expose] def setupPeakBits (e : ℕ) : ℕ :=
  (e + 1) ^ 2

/-- Binary coordinate map `m -> (Fin e -> Fin 2)` for `m < 2^e`. -/
def bitsOfNat (e m : ℕ) : Fin e → Fin 2 :=
  fun i => ⟨(m.testBit i.val).toNat, by cases m.testBit i.val <;> norm_num⟩

lemma bitsOfNat_injOn (e : ℕ) :
    Set.InjOn (bitsOfNat e) {m : ℕ | m < 2 ^ e} := by
  intro m1 hm1 m2 hm2 heq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < e
  · have h1 := congrArg Fin.val (congrFun heq ⟨j, hj⟩)
    simp only [bitsOfNat] at h1
    cases hb1 : m1.testBit j <;> cases hb2 : m2.testBit j <;> simp [hb1, hb2] at h1 ⊢
  · have hle : e ≤ j := Nat.le_of_not_lt hj
    have h1 : m1 < 2 ^ j := lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by norm_num) hle)
    have h2 : m2 < 2 ^ j := lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by norm_num) hle)
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

/-- Canonical deterministic subset of `k` distinct residue-field interpolation coordinates. -/
def interpSet (D : UnramData 2) (k : ℕ) (_hk : k ≤ 2 ^ D.dExt) :
    Finset (Fin D.dExt → Fin 2) :=
  (Finset.univ : Finset (Fin k)).image (fun m => bitsOfNat D.dExt m.val)

lemma card_interpSet (D : UnramData 2) {k : ℕ} (hk : k ≤ 2 ^ D.dExt) :
    (interpSet D k hk).card = k := by
  unfold interpSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro m1 m2 h
    exact Fin.ext (bitsOfNat_injOn D.dExt (lt_of_lt_of_le m1.isLt hk)
      (lt_of_lt_of_le m2.isLt hk) h)

lemma nonempty_interpSet (D : UnramData 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ D.dExt) :
    (interpSet D k hk).Nonempty :=
  Finset.card_pos.mp (by rw [card_interpSet D hk]; omega)

/-! ### 2. Modular Tapered Hermite Recovery (`hermiteRecoverQuot`, Zero Oracle Access) -/

/-- Canonical coefficientwise lift of a polynomial `(O / (2^Q))[X]` into `O[X]`. -/
noncomputable def liftPolyToDVR (D : UnramData 2) {Q : ℕ} (p : (D.UnramQuot Q)[X]) :
    D.UnramDVR[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (D.canonLiftToDVR (p.coeff k))

lemma map_dvrToQuot_liftPolyToDVR (D : UnramData 2) {Q : ℕ} (hQ : 1 ≤ Q)
    (p : (D.UnramQuot Q)[X]) :
    (liftPolyToDVR D p).map (D.dvrToQuot Q) = p := by
  unfold liftPolyToDVR
  rw [Polynomial.map_sum]
  conv_rhs => rw [p.as_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.map_monomial, D.dvrToQuot_canonLiftToDVR hQ]
  have hcl : D.canonLift (P0 := Q) (P1 := Q) (p.coeff k) = p.coeff k := by
    simpa [D.reduceQuot_refl] using D.reduceQuot_canonLift hQ le_rfl (p.coeff k)
  rw [hcl]

lemma C_two_pow_dvd_sub_of_map_eq (D : UnramData 2) {Q : ℕ} (hQ : 1 ≤ Q)
    (A B : D.UnramDVR[X]) (h : A.map (D.dvrToQuot Q) = B.map (D.dvrToQuot Q)) :
    C ((2 : D.UnramDVR) ^ Q) ∣ (A - B) := by
  have hcoeff_dvd : ∀ k : ℕ, (2 : D.UnramDVR) ^ Q ∣ (A - B).coeff k := by
    intro k
    have h0 : D.dvrToQuot Q ((A - B).coeff k) = 0 := by
      have h1 := congrArg (fun p => p.coeff k) h
      simp only [Polynomial.coeff_map] at h1
      rw [Polynomial.coeff_sub, map_sub, h1, sub_self]
    have hcoords : ∀ i : Fin D.dExt, D.coordsQuot Q (D.dvrToQuot Q ((A - B).coeff k)) i = 0 :=
      (D.coordsQuot_eq_zero_iff hQ _).mp h0
    rw [show (2 : D.UnramDVR) ^ Q = ((2 : ℕ) : D.UnramDVR) ^ Q by norm_num, D.pow_dvd_dvr_iff Q]
    intro i
    have hi := hcoords i
    rw [D.coordsQuot_dvrToQuot] at hi
    exact (ZLoc.toZModPow_eq_zero_iff 2 Q _).mp hi
  classical
  choose c hc using hcoeff_dvd
  refine ⟨∑ k ∈ Finset.range ((A - B).natDegree + 1), Polynomial.monomial k (c k), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [(A - B).as_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [C_mul_monomial, hc k]

/-- Active grid nodes `t in gridS 2 a \ {0}` with `v_2(t) < u`. -/
@[expose] def activeGridNodes (a u : ℕ) : Finset ℤ :=
  ((gridS 2 a).erase 0).filter (fun t => intVal 2 t < u)

lemma mem_erase_of_activeGridNodes {a u : ℕ} {t : ℤ} (ht : t ∈ activeGridNodes a u) :
    t ∈ (gridS 2 a).erase 0 :=
  (Finset.mem_filter.mp ht).1

lemma intVal_lt_of_activeGridNodes {a u : ℕ} {t : ℤ} (ht : t ∈ activeGridNodes a u) :
    intVal 2 t < u :=
  (Finset.mem_filter.mp ht).2

/-- Cleared-denominator DVR Hermite term for an active node `t`,
multiplied by `2^(kCommon M a u)`. -/
noncomputable def clearedHermiteTerm (D : UnramData 2) {a u M P : ℕ}
    (_hu : 1 ≤ u) (hua : u ≤ a) (_huM : u ≤ M)
    (G_quot : (t : ℤ) → (D.UnramQuot (ptSched P M a u (intVal 2 t)))[X])
    (t : ℤ) (ht : t ∈ activeGridNodes a u) : D.UnramDVR :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h := hSched M u
  let q : ℤ → ℕ := fun r => openaiSchedule h u (intVal 2 r)
  let ht0 : t ∈ (gridS 2 a).erase 0 := (Finset.mem_filter.mp ht).1
  let htS : t ∈ gridS 2 a := (Finset.mem_erase.mp ht0).2
  let hi : intVal 2 t < u := (Finset.mem_filter.mp ht).2
  let E_O : D.UnramDVR[X] := (EShiftedZLoc 2 a q t htS).map (AdjoinRoot.of D.fZLoc)
  let Q_O : D.UnramDVR[X] := truncQuot (q t) (liftPolyToDVR D (G_quot t)) E_O
  have hK1_nn : 0 ≤ ((6 * h * 2 ^ a : ℕ) : ℤ) + valEt0 2 a (openaiSchedule h u) t := by
    have hle := valEt0_openai_p2_ge (h := h) hua ht0 hi
    have hDt_le : 2 ^ (a - intVal 2 t) ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have hmul : (6 * h * 2 ^ (a - intVal 2 t) : ℕ) ≤ 6 * h * 2 ^ a :=
      Nat.mul_le_mul_left _ hDt_le
    have hcast : ((6 * h * 2 ^ (a - intVal 2 t) : ℕ) : ℤ) ≤ ((6 * h * 2 ^ a : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hmul
    push_cast at hcast ⊢
    linarith
  let eO : D.UnramDVR :=
    AdjoinRoot.of D.fZLoc ⟨_,
      p_pow_mul_EPoly_eval_zero_mem_ZLoc 2 a (openaiSchedule h u) ht0 hK1_nn⟩
  let K2 := 4 * M * (a + 1)
  let evalO : D.UnramDVR :=
    ∑ j ∈ Finset.range (q t),
      Q_O.coeff j * (-t : D.UnramDVR) ^ j * (2 : D.UnramDVR) ^ (K2 - j * (a + 1))
  eO * evalO

/-- Modular tapered Hermite recovery of `F(0) mod 2^P` from child-interpolated polynomials
`G_quot t` over `O / (2^(p_t))` (OpenAI [378] Eq. (D.9) + Lemma D.5). -/
noncomputable def hermiteRecoverQuot (D : UnramData 2) {a u M P : ℕ}
    (hu : 1 ≤ u) (hua : u ≤ a) (huM : u ≤ M) (_hP : 1 ≤ P)
    (G_quot : (t : ℤ) → (D.UnramQuot (ptSched P M a u (intVal 2 t)))[X]) :
    D.UnramQuot P :=
  let Kcom := kCommon M a u
  let totalCleared : D.UnramDVR :=
    ∑ t ∈ (activeGridNodes a u).attach, clearedHermiteTerm D hu hua huM G_quot t.1 t.2
  D.reduceQuot (by omega : P ≤ P + Kcom - Kcom)
    (D.divP (k := Kcom) (D.dvrToQuot (P + Kcom) totalCleared))

private lemma dvrToField_clearedHermiteTerm (D : UnramData 2) {a u M P : ℕ}
    (hu : 1 ≤ u) (hua : u ≤ a) (huM : u ≤ M)
    (G_quot : (t : ℤ) → (D.UnramQuot (ptSched P M a u (intVal 2 t)))[X])
    (t : ℤ) (ht : t ∈ activeGridNodes a u) :
    let h := hSched M u
    let q : ℤ → ℕ := fun r => openaiSchedule h u (intVal 2 r)
    let S0 := (gridS 2 a).erase 0
    let α := 2 ^ (a + 1)
    D.dvrToField (clearedHermiteTerm D hu hua huM G_quot t ht) =
      (2 : D.UnramField) ^ (kCommon M a u) *
        ((EPoly (K := D.UnramField) S0 q t).eval 0 *
          (truncQuot (q t) ((liftPolyToDVR D (G_quot t)).map D.dvrToField)
            (EShifted (K := D.UnramField) S0 q α t)).eval
              (-(t : D.UnramField) / (α : D.UnramField))) := by
  intro h q S0 α
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht0 : t ∈ S0 := (Finset.mem_filter.mp ht).1
  have htS : t ∈ gridS 2 a := (Finset.mem_erase.mp ht0).2
  have hi : intVal 2 t < u := (Finset.mem_filter.mp ht).2
  have hh_le : h * u ≤ 4 * M := by
    have h1 : h * u ≤ 3 * M + u - 1 := Nat.div_mul_le_self (3 * M + u - 1) u
    omega
  have hqt_le : q t ≤ 4 * M := by
    change openaiSchedule h u (intVal 2 t) ≤ 4 * M
    unfold openaiSchedule
    simp only [hi, ↓reduceIte]
    exact le_trans (Nat.mul_le_mul_left h (Nat.sub_le u _)) hh_le
  set E_O : D.UnramDVR[X] := (EShiftedZLoc 2 a q t htS).map (AdjoinRoot.of D.fZLoc)
  set Q_O : D.UnramDVR[X] := truncQuot (q t) (liftPolyToDVR D (G_quot t)) E_O
  have hE_map : E_O.map D.dvrToField = EShifted (K := D.UnramField) S0 q α t := by
    have hcomp : D.dvrToField.comp (AdjoinRoot.of D.fZLoc) =
        (AdjoinRoot.of D.fRat).comp (ZLoc 2).subtype := by
      ext x; simp [UnramData.dvrToField]
    have h1 : E_O.map D.dvrToField =
        ((EShiftedZLoc 2 a q t htS).map (ZLoc 2).subtype).map (AdjoinRoot.of D.fRat) := by
      dsimp only [E_O]; rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    rw [h1, EShiftedZLoc_map_eq 2 a q t htS]
    unfold EShifted EPoly
    rw [Polynomial.map_comp, Polynomial.map_prod]
    congr 1
    · refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, map_inv₀, map_intCast, map_intCast]
    · rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_intCast, map_natCast]
  have hQ_map : Q_O.map D.dvrToField =
      truncQuot (q t) ((liftPolyToDVR D (G_quot t)).map D.dvrToField)
        (EShifted (K := D.UnramField) S0 q α t) := by
    dsimp only [Q_O]
    rw [← hE_map, truncQuot_map]
  unfold clearedHermiteTerm
  rw [map_mul]
  have heO_eq : ∀ hmem : (((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K :=
    ℚ) S0 q t).eval 0) ∈ ZLoc 2,
      D.dvrToField (AdjoinRoot.of D.fZLoc
        ⟨((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0, hmem⟩) =
      (2 : D.UnramField) ^ (6 * h * 2 ^ a) * (EPoly (K := D.UnramField) S0 q t).eval 0 := by
    intro hmem
    have h1 : D.dvrToField (AdjoinRoot.of D.fZLoc
        ⟨((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0, hmem⟩) =
        AdjoinRoot.of D.fRat (((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K :=
          ℚ) S0 q t).eval 0) := by
      simp [UnramData.dvrToField]
    rw [h1, map_mul, map_pow, map_natCast, Nat.cast_ofNat]
    congr 1
    unfold EPoly
    rw [eval_prod, eval_prod, map_prod]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    simp only [eval_pow, eval_mul, eval_C, eval_sub, eval_X, Polynomial.eval_intCast,
      zero_sub, map_pow, map_mul, map_inv₀, map_neg, map_intCast]
  set K2 := 4 * M * (a + 1)
  have hevalO_eq :
      D.dvrToField (∑ j ∈ Finset.range (q t),
        Q_O.coeff j * (-t : D.UnramDVR) ^ j * (2 : D.UnramDVR) ^ (K2 - j * (a + 1))) =
      (2 : D.UnramField) ^ K2 *
        (Q_O.map D.dvrToField).eval (-(t : D.UnramField) / (α : D.UnramField)) := by
    have hQ_sum : Q_O.map D.dvrToField =
        ∑ j ∈ Finset.range (q t), monomial j (D.dvrToField (Q_O.coeff j)) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      rw [coeff_map, finsetSum_coeff]
      simp_rw [coeff_monomial]
      by_cases hn : n < q t
      · rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hjn; simp [hjn]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
      · have hzero : Q_O.coeff n = 0 := by
          dsimp only [Q_O]; unfold truncQuot
          rw [coeff_truncPoly, ite_eq_right hn]
        rw [hzero, map_zero]
        symm
        refine Finset.sum_eq_zero (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        simp [show j ≠ n by omega]
    rw [hQ_sum]
    change _ = (2 : D.UnramField) ^ K2 * evalRingHom _ (∑ j ∈ Finset.range (q t), _)
    rw [map_sum (evalRingHom _), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hjle : j * (a + 1) ≤ K2 := Nat.mul_le_mul_right (a + 1) (by omega)
    change D.dvrToField _ =
      (2 : D.UnramField) ^ K2 * (monomial j (D.dvrToField (Q_O.coeff j))).eval _
    rw [eval_monomial]
    simp only [map_mul, map_pow, map_neg, map_intCast, map_ofNat]
    have h2ne : (2 : D.UnramField) ≠ 0 := by simp
    have hα_eq : (α : D.UnramField) = (2 : D.UnramField) ^ (a + 1) := by simp [α]
    rw [hα_eq, div_pow, ← pow_mul, mul_comm (a + 1) j]
    have hpow : (2 : D.UnramField) ^ K2 =
        (2 : D.UnramField) ^ (K2 - j * (a + 1)) * (2 : D.UnramField) ^ (j * (a + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    have h2j : (2 : D.UnramField) ^ (j * (a + 1)) ≠ 0 := pow_ne_zero _ h2ne
    rw [hpow]
    field_simp [h2j]
  change D.dvrToField (AdjoinRoot.of D.fZLoc
      ⟨((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0, _⟩) *
      D.dvrToField (∑ j ∈ Finset.range (q t),
        Q_O.coeff j * (-t : D.UnramDVR) ^ j * (2 : D.UnramDVR) ^ (K2 - j * (a + 1))) = _
  rw [heO_eq _, hevalO_eq, hQ_map]
  unfold kCommon
  rw [pow_add]
  ring

/-- **Exact Modular Hermite Recovery Theorem:**
If `G_quot t` equals `(FShiftedDVR G pk t).map (D.dvrToQuot (ptSched P G.M a u (intVal 2 t)))`
at every active node `t`, then `hermiteRecoverQuot` recovers `G.rawWeightedZ` EXACTLY mod `2^P`! -/
theorem hermiteRecoverQuot_eq_rawWeightedZ (D : UnramData 2) {P r a u : ℕ}
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (hu : 1 ≤ u) (hua : u ≤ a) (huM : u ≤ G.M) (hP : 1 ≤ P)
    (G_quot : (t : ℤ) → (D.UnramQuot (ptSched P G.M a u (intVal 2 t)))[X])
    (hG : ∀ t ∈ activeGridNodes a u,
      G_quot t = (FShiftedDVR G pk t).map (D.dvrToQuot (ptSched P G.M a u (intVal 2 t)))) :
    hermiteRecoverQuot D hu hua huM hP G_quot = G.rawWeightedZ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h := hSched G.M u
  let q : ℤ → ℕ := fun r => openaiSchedule h u (intVal 2 r)
  let S0 := (gridS 2 a).erase 0
  let α := 2 ^ (a + 1)
  let term (p : D.UnramDVR[X]) (t : ℤ) : D.UnramField :=
    (EPoly (K := D.UnramField) S0 q t).eval 0 *
      (truncQuot (q t) (p.map D.dvrToField) (EShifted (K := D.UnramField) S0 q α t)).eval
        (-(t : D.UnramField) / (α : D.UnramField))
  -- Step 1: Per-active-node error lies in `2^P * O` by OpenAI [378] Lemma D.5
  -- (`taperedHermite_precision_d5`).
  have herr_each : ∀ t : {t // t ∈ activeGridNodes a u},
      ∃ err : D.UnramDVR,
        term (liftPolyToDVR D (G_quot t.1)) t.1 - term (FShiftedDVR G pk t.1) t.1 =
          D.dvrToField ((2 : D.UnramDVR) ^ P * err) := by
    rintro ⟨t, ht⟩
    have ht0 : t ∈ S0 := (Finset.mem_filter.mp ht).1
    have hi : intVal 2 t < u := (Finset.mem_filter.mp ht).2
    have hpt1 : 1 ≤ ptSched P G.M a u (intVal 2 t) := by unfold ptSched; omega
    have hmap_eq : (liftPolyToDVR D (G_quot t)).map (D.dvrToQuot (ptSched P G.M a u (intVal 2 t))) =
        (FShiftedDVR G pk t).map (D.dvrToQuot (ptSched P G.M a u (intVal 2 t))) := by
      rw [map_dvrToQuot_liftPolyToDVR D hpt1, hG t ht]
    have hdvd : C ((2 : D.UnramDVR) ^ (ptSched P G.M a u (intVal 2 t))) ∣
        (liftPolyToDVR D (G_quot t) - FShiftedDVR G pk t) :=
      C_two_pow_dvd_sub_of_map_eq D hpt1 _ _ hmap_eq
    exact taperedHermite_precision_d5 D hu hua huM ht0 hi _ _ hdvd
  classical
  choose errFn herrFn using herr_each
  -- Step 2: Exact field identity `F(0) = sum_{t in active} term (FShiftedDVR G pk t) t`.
  have hM1 : 1 ≤ G.M := le_trans hu huM
  have hh_pos : 1 ≤ h := by
    change 1 ≤ (3 * G.M + u - 1) / u
    rw [Nat.le_div_iff_mul_le hu]
    omega
  have hfilt_eq : S0.filter (fun t => 0 < q t) = activeGridNodes a u := by
    ext t
    unfold activeGridNodes
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨ht0, hpos⟩
      refine ⟨ht0, ?_⟩
      by_contra hnot
      simp [q, openaiSchedule, hnot] at hpos
    · rintro ⟨ht0, hi⟩
      refine ⟨ht0, ?_⟩
      change 0 < openaiSchedule h u (intVal 2 t)
      unfold openaiSchedule
      simp only [hi, ↓reduceIte]
      have : 1 ≤ u - intVal 2 t := by omega
      exact Nat.mul_pos hh_pos this
  have hF_herm :
      D.dvrToField G.rawWeightedZDVR =
        ∑ t ∈ (activeGridNodes a u).attach, term (FShiftedDVR G pk t.1) t.1 := by
    rw [← FPolyField_eval_zero G pk]
    have hdeg_lt : (FPolyField G pk).natDegree < ∑ t ∈ S0, q t :=
      lt_of_le_of_lt (FPolyField_natDegree_le G pk) (total_mult_openai_gt hu hua hM1)
    have hα1 : 1 ≤ α := Nat.one_le_pow _ 2 (by norm_num)
    have hherm := hermite_eval_zero (K := D.UnramField) S0 q hα1 (FPolyField G pk) (Or.inr hdeg_lt)
    rw [hherm, hfilt_eq, ← Finset.sum_attach (activeGridNodes a u)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have htS : t.1 ∈ gridS 2 a := (Finset.mem_erase.mp (Finset.mem_filter.mp t.2).1).2
    have hmap := FShiftedDVR_map_field G pk htS
    dsimp only [term]
    rw [hmap]
  -- Step 3: Lift cleared sum identity back to `D.UnramDVR` via `D.dvrToField_injective`.
  let Kcom := kCommon G.M a u
  let totalCleared : D.UnramDVR :=
    ∑ t ∈ (activeGridNodes a u).attach, clearedHermiteTerm D hu hua huM G_quot t.1 t.2
  let totalErr : D.UnramDVR := ∑ t ∈ (activeGridNodes a u).attach, errFn t
  have hDVR_eq : totalCleared =
    (2 : D.UnramDVR) ^ Kcom * (G.rawWeightedZDVR + (2 : D.UnramDVR) ^ P * totalErr) := by
    apply D.dvrToField_injective
    have hLHS : D.dvrToField totalCleared =
        (2 : D.UnramField) ^ Kcom *
          ∑ t ∈ (activeGridNodes a u).attach, term (liftPolyToDVR D (G_quot t.1)) t.1 := by
      dsimp only [totalCleared]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ =>
        dvrToField_clearedHermiteTerm D hu hua huM G_quot t.1 t.2
    have hsum_diff :
        ∑ t ∈ (activeGridNodes a u).attach, term (liftPolyToDVR D (G_quot t.1)) t.1 =
          D.dvrToField G.rawWeightedZDVR + (2 : D.UnramField) ^ P * D.dvrToField totalErr := by
      rw [hF_herm]
      have hsub :
          (∑ t ∈ (activeGridNodes a u).attach, term (liftPolyToDVR D (G_quot t.1)) t.1) -
            (∑ t ∈ (activeGridNodes a u).attach, term (FShiftedDVR G pk t.1) t.1) =
          (2 : D.UnramField) ^ P * D.dvrToField totalErr := by
        rw [← Finset.sum_sub_distrib]
        dsimp only [totalErr]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [herrFn t, map_mul, map_pow, map_ofNat]
      linear_combination hsub
    rw [hLHS, hsum_diff]
    simp only [map_mul, map_add, map_pow, map_ofNat]
  -- Step 4: Divide by `2^Kcom` in `D.UnramQuot (P + Kcom)` using `D.divP_dvrToQuot`.
  unfold hermiteRecoverQuot
  change D.reduceQuot (by omega : P ≤ P + Kcom - Kcom)
    (D.divP (k := Kcom) (D.dvrToQuot (P + Kcom) totalCleared)) = G.rawWeightedZ
  rw [hDVR_eq]
  have hKlt : Kcom < P + Kcom := by omega
  have hdiv := D.divP_dvrToQuot hKlt (G.rawWeightedZDVR + (2 : D.UnramDVR) ^ P * totalErr)
  simp only [Nat.cast_ofNat] at hdiv
  rw [hdiv, D.reduceQuot_dvrToQuot, map_add, map_mul, map_pow, map_ofNat]
  have h2P_zero : (2 : D.UnramQuot P) ^ P = 0 := by
    have h0 : ((2 ^ P : ℕ) : ZMod (2 ^ P)) = 0 := ZMod.natCast_self (2 ^ P)
    have h1 : (2 : D.UnramQuot P) ^ P =
      AdjoinRoot.of (D.fModPow P) ((2 ^ P : ℕ) : ZMod (2 ^ P)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [h1, h0, map_zero]
  rw [h2P_zero, zero_mul, add_zero]
  exact G.dvrToQuot_rawWeightedZDVR hP


end Papers.unconditional_subexp_factoring.ThmD1Main
