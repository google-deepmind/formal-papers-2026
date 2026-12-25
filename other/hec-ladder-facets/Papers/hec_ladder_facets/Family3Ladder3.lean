module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two Ladder Families of Facets of the Holographic Entropy Cone",
Hexagon 2612.05294v1 (2026), https://hexagonmath.org/2612.05294v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85
-/

public import Papers.hec_ladder_facets.Family3Ladder2
public import Papers.hec_ladder_facets.Family2Ladder

/-!
# Family3Ladder3

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## 3. Exact Role-Diff Formula (`evalRoleDiff3`), Superbalance, `K(4) ≤ 4`, Base-41 & Anchor -/

/-- Auxiliary definition `baseRole3L` in `Family3Ladder3`. -/
def baseRole3L (i : Fin 10) (r : Fin 10) : Bool :=
  match i.val with
  | 0 => r.val == 0 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 8
  | 1 => r.val == 1 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 8
  | 2 => r.val == 2 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 8
  | 3 => r.val == 3 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 8
  | 4 => r.val == 2 || r.val == 3 || r.val == 8
  | 5 => r.val == 0 || r.val == 1 || r.val == 4 || r.val == 6 || r.val == 7
  | 6 => r.val == 0 || r.val == 1 || r.val == 2 || r.val == 5 || r.val == 6 || r.val == 7 || r.val == 8
  | 7 => r.val == 0 || r.val == 1 || r.val == 3 || r.val == 5 || r.val == 6 || r.val == 7
  | 8 => r.val == 0 || r.val == 2 || r.val == 3 || r.val == 5 || r.val == 6 || r.val == 8
  | _ => r.val == 1 || r.val == 2 || r.val == 3 || r.val == 5 || r.val == 7 || r.val == 8

/-- Auxiliary definition `baseRole3R` in `Family3Ladder3`. -/
def baseRole3R (j : Fin 12) (r : Fin 10) : Bool :=
  match j.val with
  | 0 => r.val == 4 || r.val == 5 || r.val == 6 || r.val == 8
  | 1 => r.val == 0 || r.val == 6
  | 2 => r.val == 1 || r.val == 7
  | 3 => r.val == 2 || r.val == 8
  | 4 => r.val == 3
  | 5 => r.val == 0 || r.val == 4 || r.val == 6
  | 6 => r.val == 1 || r.val == 4 || r.val == 7
  | 7 => r.val == 0 || r.val == 1 || r.val == 5 || r.val == 6 || r.val == 7
  | 8 => r.val == 2 || r.val == 3 || r.val == 5 || r.val == 8
  | 9 => r.val == 0 || r.val == 1 || r.val == 2 || r.val == 3 || r.val == 5 || r.val == 6 || r.val == 7 || r.val == 8
  | 10 => r.val == 0 || r.val == 1 || r.val == 2 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 7 || r.val == 8
  | _ => r.val == 0 || r.val == 1 || r.val == 3 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 7

/-- Auxiliary definition `stepRole3A` in `Family3Ladder3`. -/
def stepRole3A {r : Nat} (rv : Fin r → Fin 10) (m : Fin r) (isR : Bool) (i : Fin r) : Bool :=
  if i == m then isR
  else match (rv i).val with
  | 1 | 2 | 3 | 4 | 5 | 8 => true
  | 6 => decide (m.val < i.val)
  | 7 => decide (i.val < m.val)
  | _ => false

/-- Auxiliary definition `stepRole3B` in `Family3Ladder3`. -/
def stepRole3B {r : Nat} (rv : Fin r → Fin 10) (adj : Fin r → Bool) (m : Fin r) (isL : Bool) (i : Fin r) : Bool :=
  if i == m then isL
  else match (rv i).val with
  | 1 | 4 | 5 => true
  | 6 => decide (m.val < i.val)
  | 7 => decide (i.val < m.val)
  | 8 => decide (m.val < i.val) && !(decide (i.val = m.val + 1) && adj m)
  | _ => false

/-- Auxiliary definition `stepRole3C` in `Family3Ladder3`. -/
def stepRole3C {r : Nat} (rv : Fin r → Fin 10) (adj : Fin r → Bool) (m : Fin r) (isR : Bool) (i : Fin r) : Bool :=
  if i == m then isR
  else match (rv i).val with
  | 0 | 1 | 3 | 4 | 5 | 6 => true
  | 7 => decide (i.val < m.val) && !(decide (i.val + 1 = m.val) && adj i)
  | 8 => decide (m.val < i.val)
  | _ => false

/-- Auxiliary definition `evalRoleDiff3` in `Family3Ladder3`. -/
def evalRoleDiff3 (r : Nat) (rv : Fin r → Fin 10) (adj : Fin r → Bool) (f : (Fin r → Bool) → Int) : Int :=
  sumFinW 10 (fun i => Int.ofNat (w3BaseL i) * f (fun s => baseRole3L i (rv s))) -
  sumFinW 12 (fun j => Int.ofNat (w3BaseR j) * f (fun s => baseRole3R j (rv s))) +
  sumFinW r (fun m =>
    if (rv m).val == 6 then f (stepRole3A rv m false) - f (stepRole3A rv m true)
    else if (rv m).val == 7 then f (stepRole3B rv adj m true) - f (stepRole3B rv adj m false)
    else if (rv m).val == 8 then f (stepRole3C rv adj m false) - f (stepRole3C rv adj m true)
    else 0)

/-- Same-step `(b_t, c_t)` adjacency indicator on a strictly increasing tuple `pts : Fin r → Fin (6 + k + 1)`. -/
def adjBC3 {k r : Nat} (pts : Fin r → Fin (6 + k + 1)) (i : Fin r) : Bool :=
  if h : i.val + 1 < r then
    (partyRole3 k (pts i) == ⟨7, by decide⟩) &&
    (partyRole3 k (pts ⟨i.val + 1, h⟩) == ⟨8, by decide⟩) &&
    decide ((pts ⟨i.val + 1, h⟩).val = (pts i).val + 1)
  else false

theorem sub3BaseL_eq_baseRole3L (k : Nat) (i : Fin 10) (p : Fin (6 + k + 1)) :
    sub3BaseL k i p = baseRole3L i (partyRole3 k p) := by
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hBL := isBLadLt3_base k (nB3 k) p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold sub3BaseL baseRole3L isZRem3 isA3 isB3 isC3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp <;> rfl | m + 10 => omega) | m + 6 => omega
  · unfold sub3BaseL baseRole3L isZRem3 isA3 isB3 isC3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1 : (p.val - 6) % 3 ≠ 1 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 => simp [h0, hmod]
        | 4 | 9 => simp [hne1, hne2, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.2]
        | m + 10 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
        have hdiv : (p.val - 6) / 3 < nB3 k := by unfold nB3; omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with
        | 5 | 6 | 7 | 9 => simp [h0, hmod, hdiv]
        | 0 | 1 | 2 | 3 | 4 | 8 => simp [hne0, hne2, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 10 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne1 : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 1 | 2 | 3 | 4 | 6 | 8 | 9 => simp [h0, hmod]
        | 5 | 7 => simp [hne0, hne1, hpne.1, hpne.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 10 => omega
    · have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
      | m + 10 => omega

theorem sub3BaseR_eq_baseRole3R (k : Nat) (j : Fin 12) (p : Fin (6 + k + 1)) :
    sub3BaseR k j p = baseRole3R j (partyRole3 k p) := by
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hBL := isBLadLt3_base k (nB3 k) p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold sub3BaseR baseRole3R isZRem3 isA3 isB3 isC3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases j with ⟨jv, hjv⟩; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp <;> rfl | m + 12 => omega) | m + 6 => omega
  · unfold sub3BaseR baseRole3R isZRem3 isA3 isB3 isC3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1 : (p.val - 6) % 3 ≠ 1 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 1 | 5 | 7 | 9 | 10 | 11 => simp [h0, hmod]
        | 2 | 3 | 4 | 6 | 8 => simp [hne1, hne2, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 12 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (p.val - 6) % 3 ≠ 2 := by omega
        have hdiv : (p.val - 6) / 3 < nB3 k := by unfold nB3; omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with
        | 2 | 6 | 7 | 9 | 10 | 11 => simp [h0, hmod, hdiv]
        | 0 | 1 | 3 | 4 | 5 | 8 => simp [hne0, hne2, hpne.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 12 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0 : (p.val - 6) % 3 ≠ 0 := (by omega); have hne1 : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 3 | 8 | 9 | 10 => simp [h0, hmod]
        | 1 | 2 | 4 | 5 | 6 | 7 | 11 => simp [hne0, hne1, hpne.1, hpne.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 12 => omega
    · have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp [hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
      | m + 12 => omega

theorem adjBC3_div_eq_iff (k r : Nat) (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin r, a.val < b.val → (pts a).val < (pts b).val)
    (m s : Fin r)
    (hm : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 3 = 1)
    (hs : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 2) :
    ((pts s).val - 6) / 3 = ((pts m).val - 6) / 3 ↔ (s.val = m.val + 1 ∧ adjBC3 pts m = true) := by
  have hs_lt : s.val < r := s.isLt
  constructor
  · intro hdiv
    have hsucc_val : (pts s).val = (pts m).val + 1 := by omega
    have hms_lt : m.val < s.val := by
      apply Decidable.byContradiction; intro hge
      by_cases heq : m.val = s.val
      · have : m = s := Fin.ext heq; subst this; omega
      · have := hinc s m (by omega); omega
    have hs_eq : s.val = m.val + 1 := by
      apply Decidable.byContradiction; intro hne
      have hlt2 : m.val + 1 < s.val := by omega
      have h1 := hinc m ⟨m.val + 1, by omega⟩ (Nat.lt_succ_self m.val)
      have h2 := hinc ⟨m.val + 1, by omega⟩ s hlt2
      omega
    refine ⟨hs_eq, ?_⟩
    unfold adjBC3
    have hlt_r : m.val + 1 < r := by omega
    simp only [hlt_r, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have hsfin : (⟨m.val + 1, hlt_r⟩ : Fin r) = s := Fin.ext hs_eq.symm
    rw [hsfin]
    refine ⟨⟨?_, ?_⟩, hsucc_val⟩
    · unfold partyRole3; have hnot6 : ¬ ((pts m).val < 6) := by omega
      have hb0 : (((pts m).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
      have hb1 : (((pts m).val - 6) % 3 == 1) = true := beq_iff_eq.mpr hm.2.2
      simp [hnot6, hm.2.1, hb0, hb1]
    · unfold partyRole3; have hnot6 : ¬ ((pts s).val < 6) := by omega
      have hb0 : (((pts s).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
      have hb1 : (((pts s).val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
      simp [hnot6, hs.2.1, hb0, hb1]
  · rintro ⟨hs_eq, hadj⟩
    unfold adjBC3 at hadj
    have hlt_r : m.val + 1 < r := by omega
    simp only [hlt_r, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hadj
    have hsfin : (⟨m.val + 1, hlt_r⟩ : Fin r) = s := Fin.ext hs_eq.symm
    rw [hsfin] at hadj
    have hval := hadj.2
    omega

theorem evalPhys_tuple3_A_sum (k r : Nat) (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin r, a.val < b.val → (pts a).val < (pts b).val)
    (f : (Fin r → Bool) → Int) :
    sumFinW (nA3 k) (fun t => f (fun s => sub3StepAL k t (pts s)) - f (fun s => sub3StepAR k t (pts s))) =
    sumFinW r (fun m =>
      if (partyRole3 k (pts m)).val == 6 then
        f (stepRole3A (fun s => partyRole3 k (pts s)) m false) -
        f (stepRole3A (fun s => partyRole3 k (pts s)) m true)
      else 0) := by
  let rv : Fin r → Fin 10 := fun s => partyRole3 k (pts s)
  have hinjPts : ∀ a b : Fin r, pts a = pts b → a = b := inj_of_strictMono hinc
  let phiA : Fin r → Option (Fin (nA3 k)) := fun m =>
    if h : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 3 = 0 then
      some ⟨((pts m).val - 6) / 3, by unfold nA3; omega⟩
    else none
  apply sumFinW_bij_option _ _ phiA
  · intro m1 m2 t h1 h2; dsimp only [phiA] at h1 h2
    split at h1 <;> try contradiction
    split at h2 <;> try contradiction
    have hv1 := congrArg Fin.val (Option.some.inj h1); have hv2 := congrArg Fin.val (Option.some.inj h2)
    dsimp at hv1 hv2; exact hinjPts m1 m2 (Fin.ext (by omega))
  · intro t hmiss
    have heq : (fun s => sub3StepAL k t (pts s)) = (fun s => sub3StepAR k t (pts s)) := by
      funext s; unfold sub3StepAL sub3StepAR isALadGe3
      have hne : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 0 ∧ ((pts s).val - 6) / 3 = t.val) := by
        intro hc; apply hmiss s; dsimp only [phiA]
        have hc3 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 0 := ⟨hc.1, hc.2.1, hc.2.2.1⟩
        rw [dite_eq_left hc3]; congr 1; exact Fin.ext hc.2.2.2
      by_cases hc : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 0 ∧ t.val ≤ ((pts s).val - 6) / 3
      · have hc1 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 0 ∧ t.val + 1 ≤ ((pts s).val - 6) / 3 := by omega
        simp [hc, hc1]
      · have hc1 : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 0 ∧ t.val + 1 ≤ ((pts s).val - 6) / 3) := by omega
        simp [hc, hc1]
    rw [heq]; omega
  · intro m t hhit; dsimp only [phiA] at hhit
    split at hhit <;> try contradiction
    rename_i hm
    have htval : ((pts m).val - 6) / 3 = t.val := congrArg Fin.val (Option.some.inj hhit)
    have hrm6 : (rv m).val = 6 := by
      dsimp only [rv]; unfold partyRole3; have hnot6 : ¬ ((pts m).val < 6) := by omega
      simp [hnot6, hm.2.1, hm.2.2] <;> rfl
    change _ = (if (rv m).val == 6 then f (stepRole3A rv m false) - f (stepRole3A rv m true) else 0)
    simp only [hrm6, beq_self_eq_true, ↓reduceIte]
    have hLR : ∀ (isR : Bool), (fun s => if isR then sub3StepAR k t (pts s) else sub3StepAL k t (pts s)) = stepRole3A rv m isR := by
      intro isR; funext s; unfold sub3StepAL sub3StepAR stepRole3A isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
      by_cases hsm : s = m
      · subst hsm
        have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 2 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 ∧
            ((pts s).val - 6) % 3 ≠ 1 ∧ ((pts s).val - 6) % 3 ≠ 2 := by omega
        cases isR <;> simp [hm, htval, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1] <;> omega
      · simp only [beq_false_of_ne hsm, Bool.false_eq_true, ↓reduceIte]
        dsimp only [rv]; unfold partyRole3
        by_cases h6 : (pts s).val < 6
        · simp only [h6, ↓reduceDIte]
          rcases hps : (pts s).val with _ | _ | _ | _ | _ | _ | n <;> cases isR <;> simp_all <;> omega
        · by_cases hlt : (pts s).val < 6 + k
          · have h0 : 6 ≤ (pts s).val := by omega
            have hpne : ((pts s).val == 1) = false ∧ ((pts s).val == 2) = false ∧ ((pts s).val == 3) = false ∧
                ((pts s).val == 4) = false ∧ ((pts s).val == 5) = false :=
              ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega),
               beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
            simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            rcases hmod : ((pts s).val - 6) % 3 with _ | _ | _ | n
            · have hb0 : (((pts s).val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
              have hne1 : ((pts s).val - 6) % 3 ≠ 1 := (by omega); have hne2 : ((pts s).val - 6) % 3 ≠ 2 := by omega
              simp only
              by_cases hms : m.val < s.val
              · have hpl := hinc m s hms
                have hge : t.val ≤ ((pts s).val - 6) / 3 ∧ t.val + 1 ≤ ((pts s).val - 6) / 3 := by omega
                cases isR <;> simp [hms, h0, hge.1, hge.2] <;> rfl
              · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                have hpl := hinc s m hsl
                have hnge : ¬ (t.val ≤ ((pts s).val - 6) / 3) ∧ ¬ (t.val + 1 ≤ ((pts s).val - 6) / 3) := by omega
                cases isR <;> simp [hms, hnge.1, hnge.2, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2] <;> rfl
            · have hb0 : (((pts s).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (((pts s).val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
              have hne0 : ((pts s).val - 6) % 3 ≠ 0 := (by omega); have hne2 : ((pts s).val - 6) % 3 ≠ 2 := by omega
              simp only
              by_cases hsm_lt : s.val < m.val
              · have hpl := hinc s m hsm_lt; have hdiv : ((pts s).val - 6) / 3 < t.val := by omega
                cases isR <;> simp [hsm_lt, h0, hdiv] <;> rfl
              · have hms : m.val < s.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                have hpl := hinc m s hms; have hndiv : ¬ (((pts s).val - 6) / 3 < t.val) := by omega
                cases isR <;> simp [hsm_lt, hndiv, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2] <;> rfl
            · have hb0 : (((pts s).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (((pts s).val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
              simp only
              cases isR <;> simp [h0] <;> rfl
            · omega
          · have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 2 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
            cases isR <;> simp [h6, hlt, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2] <;> rfl
    have hL := hLR false; have hR := hLR true; simp at hL hR; rw [hL, hR]
  · intro m hnone; dsimp only [phiA] at hnone
    have hne6 : (rv m).val ≠ 6 := by
      dsimp only [rv]; unfold partyRole3
      by_cases h6 : (pts m).val < 6
      · simp [h6]; omega
      · by_cases hlt : (pts m).val < 6 + k
        · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
          by_cases h0 : ((pts m).val - 6) % 3 = 0
          · exfalso; have hc : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 3 = 0 := ⟨by omega, hlt, h0⟩
            simp [hc] at hnone
          · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]; split <;> decide
        · simp [h6, hlt]; decide
    change (if (rv m).val == 6 then _ else 0) = 0
    simp [beq_false_of_ne hne6]

theorem evalPhys_tuple3_B_sum (k r : Nat) (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin r, a.val < b.val → (pts a).val < (pts b).val)
    (f : (Fin r → Bool) → Int) :
    sumFinW (nB3 k) (fun t => f (fun s => sub3StepBL k t (pts s)) - f (fun s => sub3StepBR k t (pts s))) =
    sumFinW r (fun m =>
      if (partyRole3 k (pts m)).val == 7 then
        f (stepRole3B (fun s => partyRole3 k (pts s)) (adjBC3 pts) m true) -
        f (stepRole3B (fun s => partyRole3 k (pts s)) (adjBC3 pts) m false)
      else 0) := by
  let rv : Fin r → Fin 10 := fun s => partyRole3 k (pts s)
  let adj : Fin r → Bool := adjBC3 pts
  have hinjPts : ∀ a b : Fin r, pts a = pts b → a = b := inj_of_strictMono hinc
  let phiB : Fin r → Option (Fin (nB3 k)) := fun m =>
    if h : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 3 = 1 then
      some ⟨((pts m).val - 6) / 3, by unfold nB3; omega⟩
    else none
  apply sumFinW_bij_option _ _ phiB
  · intro m1 m2 t h1 h2; dsimp only [phiB] at h1 h2
    split at h1 <;> try contradiction
    split at h2 <;> try contradiction
    have hv1 := congrArg Fin.val (Option.some.inj h1); have hv2 := congrArg Fin.val (Option.some.inj h2)
    dsimp at hv1 hv2; exact hinjPts m1 m2 (Fin.ext (by omega))
  · intro t hmiss
    have heq : (fun s => sub3StepBL k t (pts s)) = (fun s => sub3StepBR k t (pts s)) := by
      funext s; unfold sub3StepBL sub3StepBR isBPre3 isBLadLt3
      have hne : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 1 ∧ ((pts s).val - 6) / 3 = t.val) := by
        intro hc; apply hmiss s; dsimp only [phiB]
        have hc3 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 1 := ⟨hc.1, hc.2.1, hc.2.2.1⟩
        rw [dite_eq_left hc3]; congr 1; exact Fin.ext hc.2.2.2
      by_cases hc : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 1 ∧ ((pts s).val - 6) / 3 < t.val
      · have hc1 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 1 ∧ ((pts s).val - 6) / 3 < t.val + 1 := by omega
        simp [hc, hc1]
      · have hc1 : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 1 ∧ ((pts s).val - 6) / 3 < t.val + 1) := by omega
        simp [hc, hc1]
    rw [heq]; omega
  · intro m t hhit; dsimp only [phiB] at hhit
    split at hhit <;> try contradiction
    rename_i hm
    have htval : ((pts m).val - 6) / 3 = t.val := congrArg Fin.val (Option.some.inj hhit)
    have hrm7 : (rv m).val = 7 := by
      dsimp only [rv]; unfold partyRole3; have hnot6 : ¬ ((pts m).val < 6) := by omega
      have hb0 : (((pts m).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
      simp [hnot6, hm.2.1, hm.2.2] <;> rfl
    change _ = (if (rv m).val == 7 then f (stepRole3B rv adj m true) - f (stepRole3B rv adj m false) else 0)
    simp only [hrm7, beq_self_eq_true, ↓reduceIte]
    have hLR : ∀ (isL : Bool), (fun s => if isL then sub3StepBL k t (pts s) else sub3StepBR k t (pts s)) = stepRole3B rv adj m isL := by
      intro isL; funext s; unfold sub3StepBL sub3StepBR stepRole3B isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3
      by_cases hsm : s = m
      · subst hsm
        have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 ∧
            ((pts s).val - 6) % 3 ≠ 0 ∧ ((pts s).val - 6) % 3 ≠ 2 := by omega
        cases isL <;> simp [hm, htval, hpne.1, hpne.2.1, hpne.2.2.1] <;> omega
      · simp only [beq_false_of_ne hsm, Bool.false_eq_true, ↓reduceIte]
        dsimp only [rv]; unfold partyRole3
        by_cases h6 : (pts s).val < 6
        · simp only [h6, ↓reduceDIte]
          rcases hps : (pts s).val with _ | _ | _ | _ | _ | _ | n <;> cases isL <;> simp_all <;> omega
        · by_cases hlt : (pts s).val < 6 + k
          · have h0 : 6 ≤ (pts s).val := by omega
            have hpne : ((pts s).val == 1) = false ∧ ((pts s).val == 4) = false ∧ ((pts s).val == 5) = false :=
              ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
            simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            rcases hmod : ((pts s).val - 6) % 3 with _ | _ | _ | n
            · have hb0 : (((pts s).val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
              have hne1 : ((pts s).val - 6) % 3 ≠ 1 := (by omega); have hne2 : ((pts s).val - 6) % 3 ≠ 2 := by omega
              simp only
              by_cases hms : m.val < s.val
              · have hpl := hinc m s hms; have hge : t.val + 1 ≤ ((pts s).val - 6) / 3 := by omega
                cases isL <;> simp [hms, h0, hge] <;> rfl
              · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                have hpl := hinc s m hsl; have hnge : ¬ (t.val + 1 ≤ ((pts s).val - 6) / 3) := by omega
                cases isL <;> simp [hms, hnge, hpne.1, hpne.2.1, hpne.2.2] <;> rfl
            · have hb0 : (((pts s).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (((pts s).val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
              have hne0 : ((pts s).val - 6) % 3 ≠ 0 := (by omega); have hne2 : ((pts s).val - 6) % 3 ≠ 2 := by omega
              simp only
              by_cases hsm_lt : s.val < m.val
              · have hpl := hinc s m hsm_lt
                have hdiv : ((pts s).val - 6) / 3 < t.val ∧ ((pts s).val - 6) / 3 < t.val + 1 := by omega
                cases isL <;> simp [hsm_lt, h0, hdiv.1, hdiv.2] <;> rfl
              · have hms : m.val < s.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                have hpl := hinc m s hms
                have hndiv : ¬ (((pts s).val - 6) / 3 < t.val) ∧ ¬ (((pts s).val - 6) / 3 < t.val + 1) := by omega
                cases isL <;> simp [hsm_lt, hndiv.1, hndiv.2, hpne.1, hpne.2.1, hpne.2.2] <;> rfl
            · have hb0 : (((pts s).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (((pts s).val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
              have hne0 : ((pts s).val - 6) % 3 ≠ 0 := (by omega); have hne1 : ((pts s).val - 6) % 3 ≠ 1 := by omega
              simp only
              have hiff := adjBC3_div_eq_iff k r pts hinc m s hm ⟨h0, hlt, hmod⟩
              by_cases hms : m.val < s.val
              · have hpl := hinc m s hms
                by_cases hsame : ((pts s).val - 6) / 3 = t.val
                · have hpair := hiff.mp (by omega)
                  have hnge : ¬ (t.val + 1 ≤ ((pts s).val - 6) / 3) := by omega
                  cases isL <;> simp [adj, hpair.1, hpair.2, hnge, hpne.1, hpne.2.1, hpne.2.2] <;> rfl
                · have hge : t.val + 1 ≤ ((pts s).val - 6) / 3 := by omega
                  have hnp : ¬ (s.val = m.val + 1 ∧ adj m = true) := fun hp => hsame ((hiff.mpr hp).trans htval)
                  have hbf : (decide (s.val = m.val + 1) && adj m) = false := by
                    cases h1 : decide (s.val = m.val + 1) <;> cases h2 : adj m <;> simp_all
                  cases isL <;> simp [hms, hbf, h0, hge] <;> rfl
              · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                have hpl := hinc s m hsl; have hnge : ¬ (t.val + 1 ≤ ((pts s).val - 6) / 3) := by omega
                cases isL <;> simp [hms, hnge, hpne.1, hpne.2.1, hpne.2.2] <;> rfl
            · omega
          · have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
            cases isL <;> simp [h6, hlt, hpne.1, hpne.2.1, hpne.2.2] <;> rfl
    have hL := hLR true; have hR := hLR false; simp at hL hR; rw [hL, hR]
  · intro m hnone; dsimp only [phiB] at hnone
    have hne7 : (rv m).val ≠ 7 := by
      dsimp only [rv]; unfold partyRole3
      by_cases h6 : (pts m).val < 6
      · simp [h6]; omega
      · by_cases hlt : (pts m).val < 6 + k
        · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
          by_cases h0 : ((pts m).val - 6) % 3 = 0
          · simp [h0]; decide
          · by_cases h1 : ((pts m).val - 6) % 3 = 1
            · exfalso; have hc : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 3 = 1 := ⟨by omega, hlt, h1⟩
              simp [hc] at hnone
            · simp [beq_false_of_ne h0, beq_false_of_ne h1]; decide
        · simp [h6, hlt]; decide
    change (if (rv m).val == 7 then _ else 0) = 0
    simp [beq_false_of_ne hne7]

theorem evalPhys_tuple3_C_sum (k r : Nat) (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin r, a.val < b.val → (pts a).val < (pts b).val)
    (f : (Fin r → Bool) → Int) :
    sumFinW (nC3 k) (fun t => f (fun s => sub3StepCL k t (pts s)) - f (fun s => sub3StepCR k t (pts s))) =
    sumFinW r (fun m =>
      if (partyRole3 k (pts m)).val == 8 then
        f (stepRole3C (fun s => partyRole3 k (pts s)) (adjBC3 pts) m false) -
        f (stepRole3C (fun s => partyRole3 k (pts s)) (adjBC3 pts) m true)
      else 0) := by
  let rv : Fin r → Fin 10 := fun s => partyRole3 k (pts s)
  let adj : Fin r → Bool := adjBC3 pts
  have hinjPts : ∀ a b : Fin r, pts a = pts b → a = b := inj_of_strictMono hinc
  let phiC : Fin r → Option (Fin (nC3 k)) := fun m =>
    if h : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 3 = 2 then
      some ⟨((pts m).val - 6) / 3, by unfold nC3; omega⟩
    else none
  apply sumFinW_bij_option _ _ phiC
  · intro m1 m2 t h1 h2; dsimp only [phiC] at h1 h2
    split at h1 <;> try contradiction
    split at h2 <;> try contradiction
    have hv1 := congrArg Fin.val (Option.some.inj h1); have hv2 := congrArg Fin.val (Option.some.inj h2)
    dsimp at hv1 hv2; exact hinjPts m1 m2 (Fin.ext (by omega))
  · intro t hmiss
    have heq : (fun s => sub3StepCL k t (pts s)) = (fun s => sub3StepCR k t (pts s)) := by
      funext s; unfold sub3StepCL sub3StepCR isCLadGe3
      have hne : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 2 ∧ ((pts s).val - 6) / 3 = t.val) := by
        intro hc; apply hmiss s; dsimp only [phiC]
        have hc3 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 2 := ⟨hc.1, hc.2.1, hc.2.2.1⟩
        rw [dite_eq_left hc3]; congr 1; exact Fin.ext hc.2.2.2
      by_cases hc : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 2 ∧ t.val ≤ ((pts s).val - 6) / 3
      · have hc1 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 2 ∧ t.val + 1 ≤ ((pts s).val - 6) / 3 := by omega
        simp [hc, hc1]
      · have hc1 : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 3 = 2 ∧ t.val + 1 ≤ ((pts s).val - 6) / 3) := by omega
        simp [hc, hc1]
    rw [heq]; omega
  · intro m t hhit; dsimp only [phiC] at hhit
    split at hhit <;> try contradiction
    rename_i hm
    have htval : ((pts m).val - 6) / 3 = t.val := congrArg Fin.val (Option.some.inj hhit)
    have hrm8 : (rv m).val = 8 := by
      dsimp only [rv]; unfold partyRole3; have hnot6 : ¬ ((pts m).val < 6) := by omega
      have hb0 : (((pts m).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
      have hb1 : (((pts m).val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
      simp [hnot6, hm.2.1, hb0, hb1] <;> rfl
    change _ = (if (rv m).val == 8 then f (stepRole3C rv adj m false) - f (stepRole3C rv adj m true) else 0)
    simp only [hrm8, beq_self_eq_true, ↓reduceIte]
    have hLR : ∀ (isR : Bool), (fun s => if isR then sub3StepCR k t (pts s) else sub3StepCL k t (pts s)) = stepRole3C rv adj m isR := by
      intro isR; funext s; unfold sub3StepCL sub3StepCR stepRole3C isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
      by_cases hsm : s = m
      · subst hsm
        have hpne : (pts s).val ≠ 0 ∧ (pts s).val ≠ 1 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 ∧
            ((pts s).val - 6) % 3 ≠ 0 ∧ ((pts s).val - 6) % 3 ≠ 1 := by omega
        cases isR <;> simp [hm, htval, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1] <;> omega
      · simp only [beq_false_of_ne hsm, Bool.false_eq_true, ↓reduceIte]
        dsimp only [rv]; unfold partyRole3
        by_cases h6 : (pts s).val < 6
        · simp only [h6, ↓reduceDIte]
          rcases hps : (pts s).val with _ | _ | _ | _ | _ | _ | n <;> cases isR <;> simp_all <;> omega
        · by_cases hlt : (pts s).val < 6 + k
          · have h0 : 6 ≤ (pts s).val := by omega
            have hpne : ((pts s).val == 0) = false ∧ ((pts s).val == 1) = false ∧ ((pts s).val == 3) = false ∧
                ((pts s).val == 4) = false ∧ ((pts s).val == 5) = false :=
              ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega),
               beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
            simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            rcases hmod : ((pts s).val - 6) % 3 with _ | _ | _ | n
            · have hb0 : (((pts s).val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
              simp only; cases isR <;> simp [h0] <;> rfl
            · have hb0 : (((pts s).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (((pts s).val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
              have hne0 : ((pts s).val - 6) % 3 ≠ 0 := (by omega); have hne2 : ((pts s).val - 6) % 3 ≠ 2 := by omega
              simp only
              have hiff := adjBC3_div_eq_iff k r pts hinc s m ⟨h0, hlt, hmod⟩ hm
              by_cases hsm_lt : s.val < m.val
              · have hpl := hinc s m hsm_lt
                by_cases hsame : ((pts s).val - 6) / 3 = t.val
                · have hpair := hiff.mp (by omega)
                  have hndiv : ¬ (((pts s).val - 6) / 3 < t.val) := by omega
                  cases isR <;> simp [adj, hpair.1, hpair.2, hndiv, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2] <;> rfl
                · have hdiv : ((pts s).val - 6) / 3 < t.val := by omega
                  have hnp : ¬ (m.val = s.val + 1 ∧ adj s = true) := fun hp => hsame (htval.symm.trans (hiff.mpr hp)).symm
                  have hbf : (decide (s.val + 1 = m.val) && adj s) = false := by
                    cases h1 : decide (s.val + 1 = m.val) <;> cases h2 : adj s <;> simp_all <;> omega
                  cases isR <;> simp [hsm_lt, hbf, h0, hdiv] <;> rfl
              · have hms : m.val < s.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                have hpl := hinc m s hms; have hndiv : ¬ (((pts s).val - 6) / 3 < t.val) := by omega
                cases isR <;> simp [hsm_lt, hndiv, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2] <;> rfl
            · have hb0 : (((pts s).val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
              have hb1 : (((pts s).val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
              have hne0 : ((pts s).val - 6) % 3 ≠ 0 := (by omega); have hne1 : ((pts s).val - 6) % 3 ≠ 1 := by omega
              simp only
              by_cases hms : m.val < s.val
              · have hpl := hinc m s hms
                have hge : t.val ≤ ((pts s).val - 6) / 3 ∧ t.val + 1 ≤ ((pts s).val - 6) / 3 := by omega
                cases isR <;> simp [hms, h0, hge.1, hge.2] <;> rfl
              · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                have hpl := hinc s m hsl
                have hnge : ¬ (t.val ≤ ((pts s).val - 6) / 3) ∧ ¬ (t.val + 1 ≤ ((pts s).val - 6) / 3) := by omega
                cases isR <;> simp [hms, hnge.1, hnge.2, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2] <;> rfl
            · omega
          · have hpne : (pts s).val ≠ 0 ∧ (pts s).val ≠ 1 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
            cases isR <;> simp [h6, hlt, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2] <;> rfl
    have hL := hLR false; have hR := hLR true; simp at hL hR; rw [hL, hR]
  · intro m hnone; dsimp only [phiC] at hnone
    have hne8 : (rv m).val ≠ 8 := by
      dsimp only [rv]; unfold partyRole3
      by_cases h6 : (pts m).val < 6
      · simp [h6]; omega
      · by_cases hlt : (pts m).val < 6 + k
        · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
          by_cases h0 : ((pts m).val - 6) % 3 = 0
          · simp [h0]; decide
          · by_cases h1 : ((pts m).val - 6) % 3 = 1
            · simp [h1]; decide
            · exfalso; have hc : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 3 = 2 := ⟨by omega, hlt, by omega⟩
              simp [hc] at hnone
        · simp [h6, hlt]; decide
    change (if (rv m).val == 8 then _ else 0) = 0
    simp [beq_false_of_ne hne8]

/-- Exact role-diff evaluation theorem for ANY strictly increasing `r`-tuple `pts` and ANY functional `f`. -/
theorem evalPhys_tuple3 (k r : Nat) (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin r, a.val < b.val → (pts a).val < (pts b).val)
    (f : (Fin r → Bool) → Int) :
    evalPhys (physNetCoeff3 k) (fun X => f (fun s => X (pts s))) =
      evalRoleDiff3 r (fun s => partyRole3 k (pts s)) (adjBC3 pts) f := by
  have hBaseL_eq : ∀ (i : Fin 10) (p : Fin (6 + k + 1)),
      sub3BaseL k i p = baseRole3L i (partyRole3 k p) := sub3BaseL_eq_baseRole3L k
  have hBaseR_eq : ∀ (j : Fin 12) (p : Fin (6 + k + 1)),
      sub3BaseR k j p = baseRole3R j (partyRole3 k p) := sub3BaseR_eq_baseRole3R k
  have sumFinW_sub : ∀ (m : Nat) (g1 g2 : Fin m → Int),
      sumFinW m g1 - sumFinW m g2 = sumFinW m (fun i => g1 i - g2 i) := by
    intro m g1 g2; induction m with | zero => rfl | succ n ih => simp only [sumFinW]; have := ih (fun i => g1 i.castSucc) (fun i => g2 i.castSucc); omega
  let rv : Fin r → Fin 10 := fun s => partyRole3 k (pts s)
  let adj : Fin r → Bool := adjBC3 pts
  have hA_sum := evalPhys_tuple3_A_sum k r pts hinc f
  have hB_sum := evalPhys_tuple3_B_sum k r pts hinc f
  have hC_sum := evalPhys_tuple3_C_sum k r pts hinc f
  -- Assemble base + A + B + C step sums!
  rw [evalPhys_physNetCoeff3]
  unfold closedFormLHS3 closedFormRHS3 termsL3 termsR3 evalRoleDiff3
  simp only [evalWeightedTerms_append, evalWeightedTerms_listOfFin, nsmulW_int_eq, nsmulW_one]
  have hBaseL_s : sumFinW 10 (fun i => Int.ofNat (w3BaseL i) * f (fun s => sub3BaseL k i (pts s))) =
      sumFinW 10 (fun i => Int.ofNat (w3BaseL i) * f (fun s => baseRole3L i (rv s))) := by
    apply sumFinW_congr; intro i; congr 1; congr 1; funext s; exact hBaseL_eq i (pts s)
  have hBaseR_s : sumFinW 12 (fun j => Int.ofNat (w3BaseR j) * f (fun s => sub3BaseR k j (pts s))) =
      sumFinW 12 (fun j => Int.ofNat (w3BaseR j) * f (fun s => baseRole3R j (rv s))) := by
    apply sumFinW_congr; intro j; congr 1; congr 1; funext s; exact hBaseR_eq j (pts s)
  have hABC_comb :
      (sumFinW r (fun m => if (rv m).val == 6 then f (stepRole3A rv m false) - f (stepRole3A rv m true) else 0) +
       sumFinW r (fun m => if (rv m).val == 7 then f (stepRole3B rv adj m true) - f (stepRole3B rv adj m false) else 0)) +
      sumFinW r (fun m => if (rv m).val == 8 then f (stepRole3C rv adj m false) - f (stepRole3C rv adj m true) else 0) =
      sumFinW r (fun m =>
        if (rv m).val == 6 then f (stepRole3A rv m false) - f (stepRole3A rv m true)
        else if (rv m).val == 7 then f (stepRole3B rv adj m true) - f (stepRole3B rv adj m false)
        else if (rv m).val == 8 then f (stepRole3C rv adj m false) - f (stepRole3C rv adj m true)
        else 0) := by
    rw [← sumFinW_add, ← sumFinW_add]; apply sumFinW_congr; intro m
    by_cases h6 : (rv m).val = 6
    · simp [h6]
    · by_cases h7 : (rv m).val = 7
      · simp [h7]
      · by_cases h8 : (rv m).val = 8
        · simp [h8]
        · simp [beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8]
  rw [hBaseL_s, hBaseR_s]
  have hrearr : ∀ (bL aL blL cL bR aR blR cR : Int),
      (((bL + aL) + blL) + cL) - (((bR + aR) + blR) + cR) =
      (bL - bR) + (((aL - aR) + (blL - blR)) + (cL - cR)) := by intros; omega
  rw [hrearr, sumFinW_sub, sumFinW_sub, sumFinW_sub, hA_sum, hB_sum, hC_sum, hABC_comb]

/-- Auxiliary definition `validPair3` in `Family3Ladder3`. -/
def validPair3 (a b : Fin 10) : Bool :=
  if a.val < 6 then decide (a.val < b.val)
  else if a.val == 6 || a.val == 7 || a.val == 8 then decide (6 ≤ b.val)
  else false

theorem partyRole3_validPair (k : Nat) {p q : Fin (6 + k + 1)} (hlt : p.val < q.val) :
    validPair3 (partyRole3 k p) (partyRole3 k q) = true := by
  unfold validPair3 partyRole3
  by_cases hp6 : p.val < 6
  · simp only [hp6, ↓reduceDIte]
    by_cases hq6 : q.val < 6
    · simp [hq6, hlt]
    · by_cases hqk : q.val < 6 + k
      · simp only [hq6, hqk, ↓reduceDIte, ↓reduceIte]
        cases ((q.val - 6) % 3 == 0) <;> cases ((q.val - 6) % 3 == 1) <;> simp <;> omega
      · simp [hq6, hqk]; omega
  · by_cases hpk : p.val < 6 + k
    · have hq6 : ¬ (q.val < 6) := by omega
      simp only [hp6, hpk, hq6, ↓reduceDIte, ↓reduceIte]
      by_cases hqk : q.val < 6 + k
      · simp only [hqk, ↓reduceIte]
        cases ((p.val - 6) % 3 == 0) <;> cases ((p.val - 6) % 3 == 1) <;>
        cases ((q.val - 6) % 3 == 0) <;> cases ((q.val - 6) % 3 == 1) <;> decide
      · simp only [hqk, ↓reduceIte]
        cases ((p.val - 6) % 3 == 0) <;> cases ((p.val - 6) % 3 == 1) <;> decide
    · exfalso; omega

theorem family3_superbalanced (k : Nat) (u v : Fin (6 + k + 1)) (hne : u ≠ v) :
    evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (boolDist (X u) (X v))) = 0 := by
  have hdec : ∀ (r0 r1 : Fin 10) (a0 : Bool), validPair3 r0 r1 = true →
      (a0 = true → r0.val = 7 ∧ r1.val = 8) →
      evalRoleDiff3 2 (fun i => if i.val == 0 then r0 else r1) (fun i => if i.val == 0 then a0 else false)
        (fun b => Int.ofNat (boolDist (b ⟨0, by decide⟩) (b ⟨1, by decide⟩))) = 0 := by decide
  have hlt_or : u.val < v.val ∨ v.val < u.val := by have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
  rcases hlt_or with hlt | hlt
  · let pts : Fin 2 → Fin (6 + k + 1) := fun i => if i.val == 0 then u else v
    have hinc : ∀ a b : Fin 2, a.val < b.val → (pts a).val < (pts b).val := by
      intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab; dsimp at hab; match av, bv with | 0, 1 => exact hlt | 0, 0 | 1, 0 | 1, 1 => omega | _ + 2, _ | _, _ + 2 => omega
    have hev := evalPhys_tuple3 k 2 pts hinc (fun b => Int.ofNat (boolDist (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)))
    have hrv : (fun s : Fin 2 => partyRole3 k (pts s)) = fun i => if i.val == 0 then partyRole3 k u else partyRole3 k v := by
      funext ⟨iv, hiv⟩; match iv with | 0 | 1 => rfl | m + 2 => omega
    have hadj : adjBC3 pts = fun i => if i.val == 0 then adjBC3 pts ⟨0, by decide⟩ else false := by
      funext ⟨iv, hiv⟩; match iv with | 0 => rfl | 1 => unfold adjBC3; simp | m + 2 => omega
    rw [hrv, hadj] at hev
    exact hev.trans (hdec _ _ _ (partyRole3_validPair k hlt) (fun ha => by
      unfold adjBC3 at ha; simp [pts] at ha; exact ⟨congrArg Fin.val ha.1.1, congrArg Fin.val ha.1.2⟩))
  · have hsym : (fun X : Fin (6 + k + 1) → Bool => Int.ofNat (boolDist (X u) (X v))) =
        (fun X => Int.ofNat (boolDist (X v) (X u))) := by funext X; congr 1; unfold boolDist; cases X u <;> cases X v <;> rfl
    rw [hsym]
    let pts : Fin 2 → Fin (6 + k + 1) := fun i => if i.val == 0 then v else u
    have hinc : ∀ a b : Fin 2, a.val < b.val → (pts a).val < (pts b).val := by
      intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab; dsimp at hab; match av, bv with | 0, 1 => exact hlt | 0, 0 | 1, 0 | 1, 1 => omega | _ + 2, _ | _, _ + 2 => omega
    have hev := evalPhys_tuple3 k 2 pts hinc (fun b => Int.ofNat (boolDist (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)))
    have hrv : (fun s : Fin 2 => partyRole3 k (pts s)) = fun i => if i.val == 0 then partyRole3 k v else partyRole3 k u := by
      funext ⟨iv, hiv⟩; match iv with | 0 | 1 => rfl | m + 2 => omega
    have hadj : adjBC3 pts = fun i => if i.val == 0 then adjBC3 pts ⟨0, by decide⟩ else false := by
      funext ⟨iv, hiv⟩; match iv with | 0 => rfl | 1 => unfold adjBC3; simp | m + 2 => omega
    rw [hrv, hadj] at hev
    exact hev.trans (hdec _ _ _ (partyRole3_validPair k hlt) (fun ha => by
      unfold adjBC3 at ha; simp [pts] at ha; exact ⟨congrArg Fin.val ha.1.1, congrArg Fin.val ha.1.2⟩))

theorem family3_baseG1_sat (k : Nat) (i : Fin 41) :
    evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy (liftBaseWeight k (baseG1StarWeight i)) X)) = 0 := by
  have hconv : (fun X : Fin (6 + k + 1) → Bool => Int.ofNat (starEntropy (liftBaseWeight k (baseG1StarWeight i)) X)) =
      fun X => Int.ofNat (starEntropy (baseG1StarWeight i) (fun q => X (liftBaseParty k q))) := by
    funext X; rw [starEntropy_liftBaseWeight]
  rw [hconv, evalPhys_tuple3 k 7 (liftBaseParty k) (fun _ _ h => liftBaseParty_strictMono k h) (fun b => Int.ofNat (starEntropy (baseG1StarWeight i) b))]
  have hrv : (fun q : Fin 7 => partyRole3 k (liftBaseParty k q)) =
      fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨9, by decide⟩ := by
    funext ⟨qv, hqv⟩; unfold partyRole3 liftBaseParty
    match qv with | 0 | 1 | 2 | 3 | 4 | 5 => simp | 6 => have hnot6 : ¬ (6 + k < 6) := (by omega); simp [hnot6] | m + 7 => omega
  rw [hrv]
  have hmatch : ∀ (w0 : Fin 7 → Nat) (adj0 : Fin 7 → Bool),
      evalRoleDiff3 7 (fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨9, by decide⟩) adj0
        (fun b => Int.ofNat (starEntropy w0 b)) =
      Int.ofNat (baseG1LHS (starEntropy w0)) - Int.ofNat (baseG1RHS (starEntropy w0)) := by
    intro w0 adj0
    have hz : ∀ m : Fin 7,
        ((if m.val < 6 then (⟨m.val, by omega⟩ : Fin 10) else ⟨9, by decide⟩).val == 6) = false ∧
        ((if m.val < 6 then (⟨m.val, by omega⟩ : Fin 10) else ⟨9, by decide⟩).val == 7) = false ∧
        ((if m.val < 6 then (⟨m.val, by omega⟩ : Fin 10) else ⟨9, by decide⟩).val == 8) = false := by
      intro ⟨mv, hmv⟩; match mv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact ⟨rfl, rfl, rfl⟩ | m + 7 => omega
    unfold evalRoleDiff3
    rw [sumFinW_congr 7 _ (fun _ => (0 : Int)) (fun m => by rw [(hz m).1, (hz m).2.1, (hz m).2.2]; rfl),
        sumFinW_zero, Int.add_zero]
    have hL_eq : ∀ j : Fin 10, (fun s : Fin 7 => baseRole3L j (if s.val < 6 then ⟨s.val, by omega⟩ else ⟨9, by decide⟩)) =
        (match j.val with
         | 0 => g1Sub 49 | 1 => g1Sub 50 | 2 => g1Sub 52 | 3 => g1Sub 56 | 4 => g1Sub 12
         | 5 => g1Sub 19 | 6 => g1Sub 39 | 7 => g1Sub 43 | 8 => g1Sub 45 | _ => g1Sub 46) := by
      intro ⟨jv, hjv⟩; funext ⟨sv, hsv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => match sv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [baseRole3L, g1Sub] <;> rfl | _ + 7 => omega
      | _ + 10 => omega
    have hR_eq : ∀ j : Fin 12, (fun s : Fin 7 => baseRole3R j (if s.val < 6 then ⟨s.val, by omega⟩ else ⟨9, by decide⟩)) =
        (match j.val with
         | 0 => g1Sub 48 | 1 => g1Sub 1 | 2 => g1Sub 2 | 3 => g1Sub 4 | 4 => g1Sub 8
         | 5 => g1Sub 17 | 6 => g1Sub 18 | 7 => g1Sub 35 | 8 => g1Sub 44
         | 9 => g1Sub 47 | 10 => g1Sub 55 | _ => g1Sub 59) := by
      intro ⟨jv, hjv⟩; funext ⟨sv, hsv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => match sv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [baseRole3R, g1Sub] <;> rfl | _ + 7 => omega
      | _ + 12 => omega
    have hLsum : ∀ f : Fin 10 → Int, sumFinW 10 (fun i => Int.ofNat (w3BaseL i) * f i) =
        f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
        2 * f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ := fun f => by
      simp only [sumFinW]; change ((((((((((0 + 1 * f ⟨0, by decide⟩) + 1 * f ⟨1, by decide⟩) +
        1 * f ⟨2, by decide⟩) + 1 * f ⟨3, by decide⟩) + 1 * f ⟨4, by decide⟩) + 2 * f ⟨5, by decide⟩) +
        1 * f ⟨6, by decide⟩) + 1 * f ⟨7, by decide⟩) + 1 * f ⟨8, by decide⟩) + 1 * f ⟨9, by decide⟩) = _; omega
    have hRsum : ∀ f : Fin 12 → Int, sumFinW 12 (fun j => Int.ofNat (w3BaseR j) * f j) =
        2 * f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
        f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + 2 * f ⟨8, by decide⟩ + f ⟨9, by decide⟩ +
        f ⟨10, by decide⟩ + f ⟨11, by decide⟩ := fun f => by
      simp only [sumFinW]; change ((((((((((((0 + 2 * f ⟨0, by decide⟩) + 1 * f ⟨1, by decide⟩) +
        1 * f ⟨2, by decide⟩) + 1 * f ⟨3, by decide⟩) + 1 * f ⟨4, by decide⟩) + 1 * f ⟨5, by decide⟩) +
        1 * f ⟨6, by decide⟩) + 1 * f ⟨7, by decide⟩) + 2 * f ⟨8, by decide⟩) + 1 * f ⟨9, by decide⟩) +
        1 * f ⟨10, by decide⟩) + 1 * f ⟨11, by decide⟩) = _; omega
    have hof : ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := fun _ _ => rfl
    have h0 : Int.ofNat 0 = 0 := rfl
    rw [hLsum, hRsum]
    simp only [hL_eq, hR_eq, baseG1LHS, baseG1RHS,
               baseG1TermsL, baseG1TermsR, evalWeightedTerms, nsmulW, hof, h0]
    omega
  rw [hmatch, baseG1Star_saturates_G1 i]; omega

/-- Auxiliary definition `posStar3` in `Family3Ladder3`. -/
def posStar3 (k : Nat) : Fin (6 + k + 1) → Nat :=
  tupleWeight (fun i : Fin 4 =>
    match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨5, by omega⟩ | _ => Fin.last (6 + k))
    (fun _ => 1)

theorem family3_strict_pos_witness (k : Nat) :
    evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy (posStar3 k) X)) = 4 := by
  let pts : Fin 4 → Fin (6 + k + 1) := fun i =>
    match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨5, by omega⟩ | _ => Fin.last (6 + k)
  have hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val := by
    intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab; dsimp at hab; match av, bv with
    | 0, 1 | 0, 2 | 1, 2 => simp [pts]
    | 0, 3 | 1, 3 | 2, 3 => simp [pts, Fin.last]; omega
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
    | _ + 4, _ | _, _ + 4 => omega
  have hconv : (fun X => Int.ofNat (starEntropy (posStar3 k) X)) =
      fun X => Int.ofNat (slotStarEntropy (fun _ => 1) (fun i => X (pts i))) := by
    funext X; unfold posStar3; rw [starEntropy_tupleWeight]
  rw [hconv, evalPhys_tuple3 k 4 pts hinc (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))]
  have hrv : (fun s : Fin 4 => partyRole3 k (pts s)) =
      fun s => match s.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨9, by decide⟩ := by
    funext ⟨sv, hsv⟩; unfold partyRole3 pts; match sv with | 0 | 1 | 2 => simp <;> rfl | 3 => have hnot6 : ¬ (6 + k < 6) := (by omega); simp [Fin.last, hnot6] | m + 4 => omega
  have hadj : adjBC3 pts = fun _ => false := by
    funext ⟨sv, hsv⟩; unfold adjBC3
    match sv with
    | 0 | 1 | 2 => simp [pts, partyRole3]
    | 3 => simp
    | m + 4 => omega
  rw [hrv, hadj]; decide

theorem family3_anchor_val (k : Nat) :
    evalPhys (physNetCoeff3 k) (evenParityInt (liftBasePred k (baseG1Pred42 baseG1AnchorIdx))) = -4 := by
  let pts : Fin 4 → Fin (6 + k + 1) := fun i =>
    match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | _ => ⟨4, by omega⟩
  have hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val := by
    intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab; dsimp at hab; match av, bv with
    | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => simp [pts]
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
    | _ + 4, _ | _, _ + 4 => omega
  have hinj : ∀ a b : Fin 4, pts a = pts b → a = b := inj_of_strictMono hinc
  have hmask : liftBasePred k (baseG1Pred42 baseG1AnchorIdx) = tupleMask pts (fun _ => true) := by
    have hbeq : ∀ a b : Fin (6 + k + 1), (a == b) = decide (a.val = b.val) := fun a b => by
      by_cases h : a.val = b.val
      · have : a = b := Fin.ext h; subst this; simp
      · have : a ≠ b := fun he => h (congrArg Fin.val he); simp [beq_false_of_ne this, h]
    funext p; unfold liftBasePred baseG1Pred42 baseG1Mask42 baseG1AnchorIdx tupleMask
    by_cases h6 : p.val < 6
    · simp only [h6, ↓reduceDIte, sumFin, hbeq, pts, Fin.val_castSucc, Fin.val_last]; rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
      match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
    · simp only [h6, ↓reduceDIte]
      have h0 : sumFin 4 (fun i => if true && (pts i == p) then 1 else 0) = sumFin 4 (fun _ => 0) := by
        apply sumFin_congr; intro ⟨iv, hiv⟩
        have hne : pts ⟨iv, hiv⟩ ≠ p := by
          intro heq; have hv := congrArg Fin.val heq
          match iv with | 0 | 1 | 2 | 3 => simp [pts] at hv; omega | m + 4 => omega
        simp [beq_false_of_ne hne]
      rw [h0, sumFin_zero]; by_cases hO : p.val = 6 + k <;> simp [hO] <;> rfl
  have hconv : evenParityInt (liftBasePred k (baseG1Pred42 baseG1AnchorIdx)) =
      fun X => slotEvenParityInt (fun _ => true) (fun i => X (pts i)) := by
    funext X; rw [hmask]; unfold evenParityInt evenParityNat slotEvenParityInt slotEvenParityNat
    rw [cardBool_tupleMask_and pts hinj (fun _ => true) X]
  rw [hconv, evalPhys_tuple3 k 4 pts hinc (slotEvenParityInt (fun _ => true))]
  have hrv : (fun s : Fin 4 => partyRole3 k (pts s)) =
      fun s => match s.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨4, by decide⟩ := by
    funext ⟨sv, hsv⟩; unfold partyRole3 pts; match sv with | 0 | 1 | 2 | 3 => simp <;> rfl | m + 4 => omega
  have hadj : adjBC3 pts = fun _ => false := by
    funext ⟨sv, hsv⟩; unfold adjBC3; match sv with | 0 | 1 | 2 => simp [pts, partyRole3] | 3 => simp | m + 4 => omega
  rw [hrv, hadj]; decide

/-- Auxiliary definition `validRole4Of3` in `Family3Ladder3`. -/
def validRole4Of3 (r0 r1 r2 r3 : Fin 10) : Bool :=
  validPair3 r0 r1 && validPair3 r1 r2 && validPair3 r2 r3

/-- Auxiliary definition `mkVec4Of3` in `Family3Ladder3`. -/
def mkVec4Of3 {α : Type} (a0 a1 a2 a3 : α) (i : Fin 4) : α :=
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

/-- Auxiliary definition `validAdj4Of3` in `Family3Ladder3`. -/
def validAdj4Of3 (r0 r1 r2 r3 : Fin 10) (a0 a1 a2 : Bool) : Bool :=
  (!a0 || (r0.val == 7 && r1.val == 8)) &&
  (!a1 || (r1.val == 7 && r2.val == 8)) &&
  (!a2 || (r2.val == 7 && r3.val == 8))

/-- Auxiliary definition `checkK4Code3` in `Family3Ladder3`. -/
def checkK4Code3 (code : Nat) : Bool :=
  let r0 : Fin 10 := ⟨code / 1000 % 10, by omega⟩
  let r1 : Fin 10 := ⟨code / 100 % 10, by omega⟩
  let r2 : Fin 10 := ⟨code / 10 % 10, by omega⟩
  let r3 : Fin 10 := ⟨code % 10, by omega⟩
  if validRole4Of3 r0 r1 r2 r3 then
    allFin 8 (fun ab =>
      let a0 := ab.val.testBit 0
      let a1 := ab.val.testBit 1
      let a2 := ab.val.testBit 2
      if validAdj4Of3 r0 r1 r2 r3 a0 a1 a2 then
        let v := evalRoleDiff3 4 (mkVec4Of3 r0 r1 r2 r3) (mkVec4Of3 a0 a1 a2 false)
          (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))
        v == 0 || v == 2 || v == 4
      else true)
  else true

theorem checkK4_3_c0 : allPow2 12 0 (fun c => if c < 2500 then checkK4Code3 c else true) = true := by decide
theorem checkK4_3_c1 : allPow2 12 2500 (fun c => if c < 5000 then checkK4Code3 c else true) = true := by decide
theorem checkK4_3_c2 : allPow2 12 5000 (fun c => if c < 7500 then checkK4Code3 c else true) = true := by decide
theorem checkK4_3_c3 : allPow2 12 7500 (fun c => if c < 10000 then checkK4Code3 c else true) = true := by decide

theorem family3_k4_values (k : Nat) (pts : Fin 4 → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) :
    let v := evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X))
    v = 0 ∨ v = 2 ∨ v = 4 := by
  have hconv : (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) =
      fun X => Int.ofNat (slotStarEntropy (fun _ => 1) (fun i => X (pts i))) := by
    funext X; rw [starEntropy_tupleWeight]
  dsimp only; rw [hconv, evalPhys_tuple3 k 4 pts hinc (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))]
  let r0 := partyRole3 k (pts ⟨0, by decide⟩)
  let r1 := partyRole3 k (pts ⟨1, by decide⟩)
  let r2 := partyRole3 k (pts ⟨2, by decide⟩)
  let r3 := partyRole3 k (pts ⟨3, by decide⟩)
  let a0 := adjBC3 pts ⟨0, by decide⟩
  let a1 := adjBC3 pts ⟨1, by decide⟩
  let a2 := adjBC3 pts ⟨2, by decide⟩
  have hrv : (fun s : Fin 4 => partyRole3 k (pts s)) = mkVec4Of3 r0 r1 r2 r3 := by
    funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 | 3 => rfl | m + 4 => omega
  have hadj : adjBC3 pts = mkVec4Of3 a0 a1 a2 false := by
    funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 => rfl | 3 => unfold adjBC3 mkVec4Of3; simp | m + 4 => omega
  rw [hrv, hadj]
  have hvalR : validRole4Of3 r0 r1 r2 r3 = true := by
    unfold validRole4Of3
    rw [partyRole3_validPair k (hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)),
        partyRole3_validPair k (hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
        partyRole3_validPair k (hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))]
    rfl
  have hvalA : validAdj4Of3 r0 r1 r2 r3 a0 a1 a2 = true := by
    have ha_imp : ∀ i : Fin 3, adjBC3 pts ⟨i.val, by omega⟩ = true →
        (partyRole3 k (pts ⟨i.val, by omega⟩)).val = 7 ∧ (partyRole3 k (pts ⟨i.val + 1, by omega⟩)).val = 8 := by
      intro i hi; unfold adjBC3 at hi
      have hlt : i.val + 1 < 4 := by omega
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      exact ⟨congrArg Fin.val hi.1.1, congrArg Fin.val hi.1.2⟩
    unfold validAdj4Of3
    have h0 : (!a0 || (r0.val == 7 && r1.val == 8)) = true := by
      cases h : a0
      · simp
      · rcases ha_imp ⟨0, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r0, r1]; rw [h7, h8]; decide
    have h1 : (!a1 || (r1.val == 7 && r2.val == 8)) = true := by
      cases h : a1
      · simp
      · rcases ha_imp ⟨1, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r1, r2]; rw [h7, h8]; decide
    have h2 : (!a2 || (r2.val == 7 && r3.val == 8)) = true := by
      cases h : a2
      · simp
      · rcases ha_imp ⟨2, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r2, r3]; rw [h7, h8]; decide
    rw [h0, h1, h2]; rfl
  let code : Nat := r0.val * 1000 + r1.val * 100 + r2.val * 10 + r3.val
  have hcode_lt : code < 10000 := by have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega
  have hchk : checkK4Code3 code = true := by
    by_cases h0 : code < 2500
    · simpa [h0] using (allPow2_eq_true_iff 12 0 _).mp checkK4_3_c0 code (Nat.zero_le _) (by omega)
    · by_cases h1 : code < 5000
      · simpa [h1] using (allPow2_eq_true_iff 12 2500 _).mp checkK4_3_c1 code (by omega) (by omega)
      · by_cases h2 : code < 7500
        · simpa [h2] using (allPow2_eq_true_iff 12 5000 _).mp checkK4_3_c2 code (by omega) (by omega)
        · simpa [hcode_lt] using (allPow2_eq_true_iff 12 7500 _).mp checkK4_3_c3 code (by omega) (by omega)
  unfold checkK4Code3 at hchk; dsimp only at hchk
  have hd0 : (⟨code / 1000 % 10, by omega⟩ : Fin 10) = r0 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  have hd1 : (⟨code / 100 % 10, by omega⟩ : Fin 10) = r1 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  have hd2 : (⟨code / 10 % 10, by omega⟩ : Fin 10) = r2 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  have hd3 : (⟨code % 10, by omega⟩ : Fin 10) = r3 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  rw [hd0, hd1, hd2, hd3, hvalR] at hchk; simp only [↓reduceIte] at hchk
  let abv : Nat := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)
  have hab_lt : abv < 8 := by dsimp [abv]; cases a0 <;> cases a1 <;> cases a2 <;> decide
  have hab_bits : abv.testBit 0 = a0 ∧ abv.testBit 1 = a1 ∧ abv.testBit 2 = a2 := by
    dsimp [abv]; cases a0 <;> cases a1 <;> cases a2 <;> decide
  have h1 := allFin_eq_true_iff.mp hchk ⟨abv, hab_lt⟩
  dsimp only at h1; rw [hab_bits.1, hab_bits.2.1, hab_bits.2.2, hvalA] at h1
  simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with (h0 | h2) | h4
  · exact Or.inl h0
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h4)

theorem family3_k4_le_four (k : Nat) (pts : Fin 4 → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) :
    evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) ≤ 4 := by
  rcases family3_k4_values k pts hinc with h | h | h <;> omega

end HECK24

end

end Papers.hec_ladder_facets
