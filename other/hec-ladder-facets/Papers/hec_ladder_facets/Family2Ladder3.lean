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

public import Papers.hec_ladder_facets.Family2Ladder2

/-!
# Family2Ladder3

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## 3. Exact Role-Diff Formula (`evalRoleDiff2`), Superbalance, `K(4) ≤ 4`, Base-41 & Anchor -/

/-- Auxiliary definition `baseRole2L` in `Family2Ladder3`. -/
def baseRole2L (i : Fin 10) (r : Fin 9) : Bool :=
  match i.val with
  | 0 => r.val == 0 || r.val == 4 || r.val == 5 || r.val == 6
  | 1 => r.val == 1 || r.val == 4 || r.val == 5 || r.val == 6
  | 2 => r.val == 2 || r.val == 4 || r.val == 5 || r.val == 6
  | 3 => r.val == 3 || r.val == 4 || r.val == 5 || r.val == 6
  | 4 => r.val == 2 || r.val == 3
  | 5 => r.val == 0 || r.val == 1 || r.val == 4 || r.val == 6 || r.val == 7
  | 6 => r.val == 0 || r.val == 1 || r.val == 2 || r.val == 5 || r.val == 6 || r.val == 7
  | 7 => r.val == 0 || r.val == 1 || r.val == 3 || r.val == 5 || r.val == 6 || r.val == 7
  | 8 => r.val == 0 || r.val == 2 || r.val == 3 || r.val == 5 || r.val == 6
  | _ => r.val == 1 || r.val == 2 || r.val == 3 || r.val == 5 || r.val == 7

/-- Auxiliary definition `baseRole2R` in `Family2Ladder3`. -/
def baseRole2R (j : Fin 12) (r : Fin 9) : Bool :=
  match j.val with
  | 0 => r.val == 4 || r.val == 5 || r.val == 6
  | 1 => r.val == 0 || r.val == 6
  | 2 => r.val == 1 || r.val == 7
  | 3 => r.val == 2
  | 4 => r.val == 3
  | 5 => r.val == 0 || r.val == 4 || r.val == 6
  | 6 => r.val == 1 || r.val == 4 || r.val == 7
  | 7 => r.val == 0 || r.val == 1 || r.val == 5 || r.val == 6 || r.val == 7
  | 8 => r.val == 2 || r.val == 3 || r.val == 5
  | 9 => r.val == 0 || r.val == 1 || r.val == 2 || r.val == 3 || r.val == 5 || r.val == 6 || r.val == 7
  | 10 => r.val == 0 || r.val == 1 || r.val == 2 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 7
  | _ => r.val == 0 || r.val == 1 || r.val == 3 || r.val == 4 || r.val == 5 || r.val == 6 || r.val == 7

/-- Auxiliary definition `stepRole2A` in `Family2Ladder3`. -/
def stepRole2A {r : Nat} (rv : Fin r → Fin 9) (m : Fin r) (isR : Bool) (i : Fin r) : Bool :=
  if i == m then isR
  else match (rv i).val with
  | 1 | 2 | 3 | 4 | 5 => true
  | 6 => decide (m.val < i.val)
  | 7 => decide (i.val < m.val)
  | _ => false

/-- Auxiliary definition `stepRole2B` in `Family2Ladder3`. -/
def stepRole2B {r : Nat} (rv : Fin r → Fin 9) (m : Fin r) (isL : Bool) (i : Fin r) : Bool :=
  if i == m then isL
  else match (rv i).val with
  | 1 | 4 | 5 => true
  | 6 => decide (m.val < i.val)
  | 7 => decide (i.val < m.val)
  | _ => false

/-- Auxiliary definition `evalRoleDiff2` in `Family2Ladder3`. -/
def evalRoleDiff2 (r : Nat) (rv : Fin r → Fin 9) (f : (Fin r → Bool) → Int) : Int :=
  sumFinW 10 (fun i => Int.ofNat (w2BaseL i) * f (fun s => baseRole2L i (rv s))) -
  sumFinW 12 (fun j => Int.ofNat (w2BaseR j) * f (fun s => baseRole2R j (rv s))) +
  sumFinW r (fun m =>
    if (rv m).val == 6 then f (stepRole2A rv m false) - f (stepRole2A rv m true)
    else if (rv m).val == 7 then f (stepRole2B rv m true) - f (stepRole2B rv m false)
    else 0)

theorem sub2BaseL_eq_baseRole2L (k : Nat) (i : Fin 10) (p : Fin (6 + k + 1)) :
    sub2BaseL k i p = baseRole2L i (partyRole2 k p) := by
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k 0 p h6
    have hBL := isBLadLt2_base k (bCount2 k) p h6
    unfold sub2BaseL baseRole2L isZRem2 isA2 isB2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp <;> rfl | m + 10 => omega) | m + 6 => omega
  · unfold sub2BaseL baseRole2L isZRem2 isA2 isB2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hne1 : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 => simp [h0, hev]
        | 4 | 9 => simp [hne1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.2]
        | m + 10 => omega
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have hodd : (p.val - 6) % 2 = 1 := by omega
        have hdiv : (p.val - 6) / 2 < bCount2 k := by unfold bCount2; omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 5 | 6 | 7 | 9 => simp [h0, hodd, hdiv]
        | 0 | 1 | 2 | 3 | 4 | 8 => simp [hev, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 10 => omega
    · have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          simp [hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
      | m + 10 => omega

theorem sub2BaseR_eq_baseRole2R (k : Nat) (j : Fin 12) (p : Fin (6 + k + 1)) :
    sub2BaseR k j p = baseRole2R j (partyRole2 k p) := by
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k 0 p h6
    have hBL := isBLadLt2_base k (bCount2 k) p h6
    unfold sub2BaseR baseRole2R isZRem2 isA2 isB2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases j with ⟨jv, hjv⟩; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp <;> rfl | m + 12 => omega) | m + 6 => omega
  · unfold sub2BaseR baseRole2R isZRem2 isA2 isB2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hne1 : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 1 | 5 | 7 | 9 | 10 | 11 => simp [h0, hev]
        | 2 | 3 | 4 | 6 | 8 => simp [hne1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 12 => omega
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have hodd : (p.val - 6) % 2 = 1 := by omega
        have hdiv : (p.val - 6) / 2 < bCount2 k := by unfold bCount2; omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 2 | 6 | 7 | 9 | 10 | 11 => simp [h0, hodd, hdiv]
        | 0 | 1 | 3 | 4 | 5 | 8 => simp [hev, hpne.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
        | m + 12 => omega
    · have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
          simp [hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2]
      | m + 12 => omega

/-- Exact role-diff evaluation theorem for ANY strictly increasing `r`-tuple `pts` and ANY functional `f`. -/
theorem evalPhys_tuple2 (k r : Nat) (pts : Fin r → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin r, a.val < b.val → (pts a).val < (pts b).val)
    (f : (Fin r → Bool) → Int) :
    evalPhys (physNetCoeff2 k) (fun X => f (fun s => X (pts s))) =
      evalRoleDiff2 r (fun s => partyRole2 k (pts s)) f := by
  have hBaseL_eq : ∀ (i : Fin 10) (p : Fin (6 + k + 1)),
      sub2BaseL k i p = baseRole2L i (partyRole2 k p) := sub2BaseL_eq_baseRole2L k
  have hBaseR_eq : ∀ (j : Fin 12) (p : Fin (6 + k + 1)),
      sub2BaseR k j p = baseRole2R j (partyRole2 k p) := sub2BaseR_eq_baseRole2R k
  -- Helper: `sumFinW` of differences equals difference of `sumFinW`s:
  have sumFinW_sub : ∀ (m : Nat) (g1 g2 : Fin m → Int),
      sumFinW m g1 - sumFinW m g2 = sumFinW m (fun i => g1 i - g2 i) := by
    intro m g1 g2; induction m with
    | zero => rfl
    | succ n ih => simp only [sumFinW]; have := ih (fun i => g1 i.castSucc) (fun i => g2 i.castSucc); omega
  -- Partial maps `phiA : Fin r → Option (Fin (aCount2 k))` and `phiB : Fin r → Option (Fin (bCount2 k))`:
  let rv : Fin r → Fin 9 := fun s => partyRole2 k (pts s)
  let phiA : Fin r → Option (Fin (aCount2 k)) := fun m =>
    if h : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 2 = 0 then
      some ⟨((pts m).val - 6) / 2, by unfold aCount2; omega⟩
    else none
  let phiB : Fin r → Option (Fin (bCount2 k)) := fun m =>
    if h : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 2 = 1 then
      some ⟨((pts m).val - 6) / 2, by unfold bCount2; omega⟩
    else none
  have hinjPts : ∀ a b : Fin r, pts a = pts b → a = b := inj_of_strictMono hinc
  have hA_sum :
      sumFinW (aCount2 k) (fun t => f (fun s => sub2StepAL k t (pts s)) - f (fun s => sub2StepAR k t (pts s))) =
      sumFinW r (fun m => if (rv m).val == 6 then f (stepRole2A rv m false) - f (stepRole2A rv m true) else 0) := by
    apply sumFinW_bij_option _ _ phiA
    · intro m1 m2 t h1 h2
      dsimp only [phiA] at h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      have hv1 := congrArg Fin.val (Option.some.inj h1)
      have hv2 := congrArg Fin.val (Option.some.inj h2)
      dsimp at hv1 hv2
      exact hinjPts m1 m2 (Fin.ext (by omega))
    · intro t hmiss
      have heq : (fun s => sub2StepAL k t (pts s)) = (fun s => sub2StepAR k t (pts s)) := by
        funext s
        unfold sub2StepAL sub2StepAR isZRem2 isALadGe2
        have hne : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 0 ∧ ((pts s).val - 6) / 2 = t.val) := by
          intro hcond
          have hphi : phiA s = some t := by
            dsimp only [phiA]
            have hc3 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 0 := ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
            rw [dite_eq_left hc3]; congr 1; exact Fin.ext hcond.2.2.2
          exact hmiss s hphi
        by_cases hc : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 0 ∧ t.val ≤ ((pts s).val - 6) / 2
        · have hc1 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 0 ∧ t.val + 1 ≤ ((pts s).val - 6) / 2 := by omega
          simp [hc, hc1]
        · have hc1 : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 0 ∧ t.val + 1 ≤ ((pts s).val - 6) / 2) := by omega
          simp [hc, hc1]
      rw [heq]; omega
    · intro m t hhit
      dsimp only [phiA] at hhit
      split at hhit <;> try contradiction
      rename_i hm_cond
      have htval : ((pts m).val - 6) / 2 = t.val := congrArg Fin.val (Option.some.inj hhit)
      have hrm6 : (rv m).val = 6 := by
        dsimp only [rv]; unfold partyRole2
        have hnot6 : ¬ ((pts m).val < 6) := by omega
        have hb : (((pts m).val - 6) % 2 == 0) = true := beq_iff_eq.mpr hm_cond.2.2
        simp [hnot6, hm_cond.2.1, hb]; rfl
      simp only [hrm6, beq_self_eq_true, ↓reduceIte]
      have hL : (fun s => sub2StepAL k t (pts s)) = stepRole2A rv m false := by
        funext s; unfold sub2StepAL stepRole2A isZRem2 isBPre2 isALadGe2 isBLadLt2
        by_cases hsm : s = m
        · subst hsm; simp [hm_cond, htval]; omega
        · simp only [beq_false_of_ne hsm, Bool.false_eq_true, ↓reduceIte]
          dsimp only [rv]; unfold partyRole2
          by_cases h6 : (pts s).val < 6
          · simp only [h6, ↓reduceDIte]
            rcases hps : (pts s).val with _ | _ | _ | _ | _ | _ | n <;> simp_all <;> omega
          · by_cases hlt : (pts s).val < 6 + k
            · have h0 : 6 ≤ (pts s).val := by omega
              have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 2 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
              by_cases hev : ((pts s).val - 6) % 2 = 0
              · have hb : (((pts s).val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
                have hne1 : ((pts s).val - 6) % 2 ≠ 1 := by omega
                simp only [hb, ↓reduceIte]
                by_cases hms : m.val < s.val
                · have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hge : t.val + 1 ≤ ((pts s).val - 6) / 2 := by omega
                  simp [hms, h0, hev, hge]
                · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts s).val < (pts m).val := hinc s m hsl
                  have hnge : ¬ (t.val + 1 ≤ ((pts s).val - 6) / 2) := by omega
                  simp [hms, hnge, hne1, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2]
              · have hb : (((pts s).val - 6) % 2 == 0) = false := beq_false_of_ne hev
                have hodd : ((pts s).val - 6) % 2 = 1 := by omega
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                by_cases hsm_lt : s.val < m.val
                · have hpl : (pts s).val < (pts m).val := hinc s m hsm_lt
                  have hdiv : ((pts s).val - 6) / 2 < t.val := by omega
                  simp [hsm_lt, h0, hodd, hdiv]
                · have hms : m.val < s.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hndiv : ¬ (((pts s).val - 6) / 2 < t.val) := by omega
                  simp [hsm_lt, hndiv, hev, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2]
            · have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 2 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp [h6, hlt, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2]
      have hR : (fun s => sub2StepAR k t (pts s)) = stepRole2A rv m true := by
        funext s; unfold sub2StepAR stepRole2A isZRem2 isBPre2 isALadGe2 isBLadLt2
        by_cases hsm : s = m
        · subst hsm; simp [hm_cond, htval]
        · simp only [beq_false_of_ne hsm, Bool.false_eq_true, ↓reduceIte]
          dsimp only [rv]; unfold partyRole2
          by_cases h6 : (pts s).val < 6
          · simp only [h6, ↓reduceDIte]
            rcases hps : (pts s).val with _ | _ | _ | _ | _ | _ | n <;> simp_all <;> omega
          · by_cases hlt : (pts s).val < 6 + k
            · have h0 : 6 ≤ (pts s).val := by omega
              have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 2 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
              by_cases hev : ((pts s).val - 6) % 2 = 0
              · have hb : (((pts s).val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
                have hne1 : ((pts s).val - 6) % 2 ≠ 1 := by omega
                simp only [hb, ↓reduceIte]
                by_cases hms : m.val < s.val
                · have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hge : t.val ≤ ((pts s).val - 6) / 2 := by omega
                  simp [hms, h0, hev, hge]
                · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts s).val < (pts m).val := hinc s m hsl
                  have hnge : ¬ (t.val ≤ ((pts s).val - 6) / 2) := by omega
                  simp [hms, hnge, hne1, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2]
              · have hb : (((pts s).val - 6) % 2 == 0) = false := beq_false_of_ne hev
                have hodd : ((pts s).val - 6) % 2 = 1 := by omega
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                by_cases hsm_lt : s.val < m.val
                · have hpl : (pts s).val < (pts m).val := hinc s m hsm_lt
                  have hdiv : ((pts s).val - 6) / 2 < t.val := by omega
                  simp [hsm_lt, h0, hodd, hdiv]
                · have hms : m.val < s.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hndiv : ¬ (((pts s).val - 6) / 2 < t.val) := by omega
                  simp [hsm_lt, hndiv, hev, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2]
            · have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 2 ∧ (pts s).val ≠ 3 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp [h6, hlt, hpne.1, hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2]
      rw [hL, hR]
    · intro m hnone
      dsimp only [phiA] at hnone
      have hne6 : (rv m).val ≠ 6 := by
        dsimp only [rv]; unfold partyRole2
        by_cases h6 : (pts m).val < 6
        · simp [h6]; omega
        · by_cases hlt : (pts m).val < 6 + k
          · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            by_cases hev : ((pts m).val - 6) % 2 = 0
            · exfalso; have hc : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 2 = 0 := ⟨by omega, hlt, hev⟩
              simp [hc] at hnone
            · simp [beq_false_of_ne hev]; decide
          · simp [h6, hlt]; decide
      simp [beq_false_of_ne hne6]
  have hB_sum :
      sumFinW (bCount2 k) (fun t => f (fun s => sub2StepBL k t (pts s)) - f (fun s => sub2StepBR k t (pts s))) =
      sumFinW r (fun m => if (rv m).val == 7 then f (stepRole2B rv m true) - f (stepRole2B rv m false) else 0) := by
    apply sumFinW_bij_option _ _ phiB
    · intro m1 m2 t h1 h2
      dsimp only [phiB] at h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      have hv1 := congrArg Fin.val (Option.some.inj h1)
      have hv2 := congrArg Fin.val (Option.some.inj h2)
      dsimp at hv1 hv2
      exact hinjPts m1 m2 (Fin.ext (by omega))
    · intro t hmiss
      have heq : (fun s => sub2StepBL k t (pts s)) = (fun s => sub2StepBR k t (pts s)) := by
        funext s
        unfold sub2StepBL sub2StepBR isBPre2 isBLadLt2
        have hne : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 1 ∧ ((pts s).val - 6) / 2 = t.val) := by
          intro hcond
          have hphi : phiB s = some t := by
            dsimp only [phiB]
            have hc3 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 1 := ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩
            rw [dite_eq_left hc3]; congr 1; exact Fin.ext hcond.2.2.2
          exact hmiss s hphi
        by_cases hc : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 1 ∧ ((pts s).val - 6) / 2 < t.val
        · have hc1 : 6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 1 ∧ ((pts s).val - 6) / 2 < t.val + 1 := by omega
          simp [hc, hc1]
        · have hc1 : ¬ (6 ≤ (pts s).val ∧ (pts s).val < 6 + k ∧ ((pts s).val - 6) % 2 = 1 ∧ ((pts s).val - 6) / 2 < t.val + 1) := by omega
          simp [hc, hc1]
      rw [heq]; omega
    · intro m t hhit
      dsimp only [phiB] at hhit
      split at hhit <;> try contradiction
      rename_i hm_cond
      have htval : ((pts m).val - 6) / 2 = t.val := congrArg Fin.val (Option.some.inj hhit)
      have hrm7 : (rv m).val = 7 := by
        dsimp only [rv]; unfold partyRole2
        have hnot6 : ¬ ((pts m).val < 6) := by omega
        have hb : (((pts m).val - 6) % 2 == 0) = false := beq_false_of_ne (by omega)
        simp [hnot6, hm_cond.2.1, hb]; rfl
      simp only [hrm7, beq_self_eq_true, ↓reduceIte]
      have hL : (fun s => sub2StepBL k t (pts s)) = stepRole2B rv m true := by
        funext s; unfold sub2StepBL stepRole2B isZRem2 isBPre2 isALadGe2 isBLadLt2
        by_cases hsm : s = m
        · subst hsm; simp [hm_cond, htval]
        · simp only [beq_false_of_ne hsm, Bool.false_eq_true, ↓reduceIte]
          dsimp only [rv]; unfold partyRole2
          by_cases h6 : (pts s).val < 6
          · simp only [h6, ↓reduceDIte]
            rcases hps : (pts s).val with _ | _ | _ | _ | _ | _ | n <;> simp_all <;> omega
          · by_cases hlt : (pts s).val < 6 + k
            · have h0 : 6 ≤ (pts s).val := by omega
              have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
              by_cases hev : ((pts s).val - 6) % 2 = 0
              · have hb : (((pts s).val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
                have hne1 : ((pts s).val - 6) % 2 ≠ 1 := by omega
                simp only [hb, ↓reduceIte]
                by_cases hms : m.val < s.val
                · have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hge : t.val + 1 ≤ ((pts s).val - 6) / 2 := by omega
                  simp [hms, h0, hev, hge]
                · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts s).val < (pts m).val := hinc s m hsl
                  have hnge : ¬ (t.val + 1 ≤ ((pts s).val - 6) / 2) := by omega
                  simp [hms, hnge, hne1, hpne.1, hpne.2.1, hpne.2.2]
              · have hb : (((pts s).val - 6) % 2 == 0) = false := beq_false_of_ne hev
                have hodd : ((pts s).val - 6) % 2 = 1 := by omega
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                by_cases hsm_lt : s.val < m.val
                · have hpl : (pts s).val < (pts m).val := hinc s m hsm_lt
                  have hdiv : ((pts s).val - 6) / 2 < t.val + 1 := by omega
                  simp [hsm_lt, h0, hodd, hdiv]
                · have hms : m.val < s.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hndiv : ¬ (((pts s).val - 6) / 2 < t.val + 1) := by omega
                  simp [hsm_lt, hndiv, hev, hpne.1, hpne.2.1, hpne.2.2]
            · have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp [h6, hlt, hpne.1, hpne.2.1, hpne.2.2]
      have hR : (fun s => sub2StepBR k t (pts s)) = stepRole2B rv m false := by
        funext s; unfold sub2StepBR stepRole2B isZRem2 isBPre2 isALadGe2 isBLadLt2
        by_cases hsm : s = m
        · subst hsm; simp [hm_cond, htval]; omega
        · simp only [beq_false_of_ne hsm, Bool.false_eq_true, ↓reduceIte]
          dsimp only [rv]; unfold partyRole2
          by_cases h6 : (pts s).val < 6
          · simp only [h6, ↓reduceDIte]
            rcases hps : (pts s).val with _ | _ | _ | _ | _ | _ | n <;> simp_all <;> omega
          · by_cases hlt : (pts s).val < 6 + k
            · have h0 : 6 ≤ (pts s).val := by omega
              have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
              by_cases hev : ((pts s).val - 6) % 2 = 0
              · have hb : (((pts s).val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
                have hne1 : ((pts s).val - 6) % 2 ≠ 1 := by omega
                simp only [hb, ↓reduceIte]
                by_cases hms : m.val < s.val
                · have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hge : t.val + 1 ≤ ((pts s).val - 6) / 2 := by omega
                  simp [hms, h0, hev, hge]
                · have hsl : s.val < m.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts s).val < (pts m).val := hinc s m hsl
                  have hnge : ¬ (t.val + 1 ≤ ((pts s).val - 6) / 2) := by omega
                  simp [hms, hnge, hne1, hpne.1, hpne.2.1, hpne.2.2]
              · have hb : (((pts s).val - 6) % 2 == 0) = false := beq_false_of_ne hev
                have hodd : ((pts s).val - 6) % 2 = 1 := by omega
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                by_cases hsm_lt : s.val < m.val
                · have hpl : (pts s).val < (pts m).val := hinc s m hsm_lt
                  have hdiv : ((pts s).val - 6) / 2 < t.val := by omega
                  simp [hsm_lt, h0, hodd, hdiv]
                · have hms : m.val < s.val := by have : s.val ≠ m.val := fun h => hsm (Fin.ext h); omega
                  have hpl : (pts m).val < (pts s).val := hinc m s hms
                  have hndiv : ¬ (((pts s).val - 6) / 2 < t.val) := by omega
                  simp [hsm_lt, hndiv, hev, hpne.1, hpne.2.1, hpne.2.2]
            · have hpne : (pts s).val ≠ 1 ∧ (pts s).val ≠ 4 ∧ (pts s).val ≠ 5 := by omega
              simp [h6, hlt, hpne.1, hpne.2.1, hpne.2.2]
      rw [hL, hR]
    · intro m hnone
      dsimp only [phiB] at hnone
      have hne7 : (rv m).val ≠ 7 := by
        dsimp only [rv]; unfold partyRole2
        by_cases h6 : (pts m).val < 6
        · simp [h6]; omega
        · by_cases hlt : (pts m).val < 6 + k
          · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
            by_cases hev : ((pts m).val - 6) % 2 = 0
            · simp [beq_iff_eq.mpr hev]; decide
            · exfalso; have hc : 6 ≤ (pts m).val ∧ (pts m).val < 6 + k ∧ ((pts m).val - 6) % 2 = 1 := ⟨by omega, hlt, by omega⟩
              simp [hc] at hnone
          · simp [h6, hlt]; decide
      simp [beq_false_of_ne hne7]
  -- Assemble base + A-steps + B-steps!
  rw [evalPhys_physNetCoeff2]
  unfold closedFormLHS2 closedFormRHS2 termsL2 termsR2 evalRoleDiff2
  simp only [evalWeightedTerms_append, evalWeightedTerms_listOfFin, nsmulW_int_eq, nsmulW_one]
  have hBaseL_s : sumFinW 10 (fun i => Int.ofNat (w2BaseL i) * f (fun s => sub2BaseL k i (pts s))) =
      sumFinW 10 (fun i => Int.ofNat (w2BaseL i) * f (fun s => baseRole2L i (rv s))) := by
    apply sumFinW_congr; intro i; congr 1; congr 1; funext s; exact hBaseL_eq i (pts s)
  have hBaseR_s : sumFinW 12 (fun j => Int.ofNat (w2BaseR j) * f (fun s => sub2BaseR k j (pts s))) =
      sumFinW 12 (fun j => Int.ofNat (w2BaseR j) * f (fun s => baseRole2R j (rv s))) := by
    apply sumFinW_congr; intro j; congr 1; congr 1; funext s; exact hBaseR_eq j (pts s)
  have hAB_comb :
      sumFinW r (fun m => if (rv m).val == 6 then f (stepRole2A rv m false) - f (stepRole2A rv m true) else 0) +
      sumFinW r (fun m => if (rv m).val == 7 then f (stepRole2B rv m true) - f (stepRole2B rv m false) else 0) =
      sumFinW r (fun m =>
        if (rv m).val == 6 then f (stepRole2A rv m false) - f (stepRole2A rv m true)
        else if (rv m).val == 7 then f (stepRole2B rv m true) - f (stepRole2B rv m false)
        else 0) := by
    rw [← sumFinW_add]; apply sumFinW_congr; intro m
    by_cases h6 : (rv m).val = 6
    · simp [h6]
    · by_cases h7 : (rv m).val = 7
      · simp [h7]
      · simp [beq_false_of_ne h6, beq_false_of_ne h7]
  rw [hBaseL_s, hBaseR_s]
  have hrearr : ∀ (bL aL bL' bR aR bR' : Int),
      (bL + aL + bL') - (bR + aR + bR') = (bL - bR) + ((aL - aR) + (bL' - bR')) := by intros; omega
  rw [hrearr, sumFinW_sub, sumFinW_sub, hA_sum, hB_sum, hAB_comb]

/-- Adjacency predicate for valid strictly increasing role pairs in 2-ladder. -/
def validPair2 (a b : Fin 9) : Bool :=
  if a.val < 6 then decide (a.val < b.val)
  else if a.val == 6 || a.val == 7 then decide (6 ≤ b.val)
  else false

theorem partyRole2_validPair (k : Nat) {p q : Fin (6 + k + 1)} (hlt : p.val < q.val) :
    validPair2 (partyRole2 k p) (partyRole2 k q) = true := by
  unfold validPair2 partyRole2
  by_cases hp6 : p.val < 6
  · simp only [hp6, ↓reduceDIte]
    by_cases hq6 : q.val < 6
    · simp [hq6, hlt]
    · by_cases hqk : q.val < 6 + k
      · simp only [hq6, hqk, ↓reduceDIte, ↓reduceIte]
        cases ((q.val - 6) % 2 == 0) <;> simp <;> omega
      · simp [hq6, hqk]; omega
  · by_cases hpk : p.val < 6 + k
    · have hq6 : ¬ (q.val < 6) := by omega
      simp only [hp6, hpk, hq6, ↓reduceDIte, ↓reduceIte]
      by_cases hqk : q.val < 6 + k
      · simp only [hqk, ↓reduceIte]
        cases ((p.val - 6) % 2 == 0) <;> cases ((q.val - 6) % 2 == 0) <;> decide
      · simp only [hqk, ↓reduceIte]
        cases ((p.val - 6) % 2 == 0) <;> decide
    · exfalso; omega

/-- Superbalance for ALL `k : Nat`: `physNetCoeff2 k` vanishes on every Bell pair `(u, v)`. -/
theorem family2_superbalanced (k : Nat) (u v : Fin (6 + k + 1)) (hne : u ≠ v) :
    evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (boolDist (X u) (X v))) = 0 := by
  have hdec : ∀ r0 r1 : Fin 9, validPair2 r0 r1 = true →
      evalRoleDiff2 2 (fun i => if i.val == 0 then r0 else r1)
        (fun b => Int.ofNat (boolDist (b ⟨0, by decide⟩) (b ⟨1, by decide⟩))) = 0 := by
    decide
  have hlt_or : u.val < v.val ∨ v.val < u.val := by
    have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
  rcases hlt_or with hlt | hlt
  · let pts : Fin 2 → Fin (6 + k + 1) := fun i => if i.val == 0 then u else v
    have hinc : ∀ a b : Fin 2, a.val < b.val → (pts a).val < (pts b).val := by
      intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab; dsimp only [pts] at hab ⊢
      match av, bv with | 0, 1 => exact hlt | 0, 0 | 1, 0 | 1, 1 => omega | m + 2, _ => omega | _, m + 2 => omega
    have hev := evalPhys_tuple2 k 2 pts hinc (fun b => Int.ofNat (boolDist (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)))
    have hrv : (fun s : Fin 2 => partyRole2 k (pts s)) =
        fun i => if i.val == 0 then partyRole2 k u else partyRole2 k v := by
      funext ⟨iv, hiv⟩; match iv with | 0 | 1 => rfl | m + 2 => omega
    rw [hrv] at hev
    exact hev.trans (hdec _ _ (partyRole2_validPair k hlt))
  · have hsym : (fun X : Fin (6 + k + 1) → Bool => Int.ofNat (boolDist (X u) (X v))) =
        (fun X => Int.ofNat (boolDist (X v) (X u))) := by
      funext X; congr 1; unfold boolDist; cases X u <;> cases X v <;> rfl
    rw [hsym]
    let pts : Fin 2 → Fin (6 + k + 1) := fun i => if i.val == 0 then v else u
    have hinc : ∀ a b : Fin 2, a.val < b.val → (pts a).val < (pts b).val := by
      intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab; dsimp only [pts] at hab ⊢
      match av, bv with | 0, 1 => exact hlt | 0, 0 | 1, 0 | 1, 1 => omega | m + 2, _ => omega | _, m + 2 => omega
    have hev := evalPhys_tuple2 k 2 pts hinc (fun b => Int.ofNat (boolDist (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)))
    have hrv : (fun s : Fin 2 => partyRole2 k (pts s)) =
        fun i => if i.val == 0 then partyRole2 k v else partyRole2 k u := by
      funext ⟨iv, hiv⟩; match iv with | 0 | 1 => rfl | m + 2 => omega
    rw [hrv] at hev
    exact hev.trans (hdec _ _ (partyRole2_validPair k hlt))

/-- All 41 lifted base `G_1` stars saturate `k24_2ladder_G1` for ALL `k : Nat`. -/
theorem family2_baseG1_sat (k : Nat) (i : Fin 41) :
    evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy (liftBaseWeight k (baseG1StarWeight i)) X)) = 0 := by
  have hconv : (fun X : Fin (6 + k + 1) → Bool => Int.ofNat (starEntropy (liftBaseWeight k (baseG1StarWeight i)) X)) =
      fun X => Int.ofNat (starEntropy (baseG1StarWeight i) (fun q => X (liftBaseParty k q))) := by
    funext X; rw [starEntropy_liftBaseWeight]
  rw [hconv, evalPhys_tuple2 k 7 (liftBaseParty k) (fun _ _ h => liftBaseParty_strictMono k h) (fun b => Int.ofNat (starEntropy (baseG1StarWeight i) b))]
  have hrv : (fun q : Fin 7 => partyRole2 k (liftBaseParty k q)) =
      fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨8, by decide⟩ := by
    funext ⟨qv, hqv⟩; unfold partyRole2 liftBaseParty
    match qv with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp
    | 6 => have hnot6 : ¬ (6 + k < 6) := (by omega); simp [hnot6]
    | m + 7 => omega
  rw [hrv]
  have hmatch : ∀ w0 : Fin 7 → Nat,
      evalRoleDiff2 7 (fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨8, by decide⟩)
        (fun b => Int.ofNat (starEntropy w0 b)) =
      Int.ofNat (baseG1LHS (starEntropy w0)) - Int.ofNat (baseG1RHS (starEntropy w0)) := by
    intro w0
    have hstep0 : sumFinW 7 (fun m : Fin 7 =>
        if (if m.val < 6 then (⟨m.val, by omega⟩ : Fin 9) else ⟨8, by decide⟩).val == 6 then
          Int.ofNat (starEntropy w0 (stepRole2A (fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨8, by decide⟩) m false)) -
          Int.ofNat (starEntropy w0 (stepRole2A (fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨8, by decide⟩) m true))
        else if (if m.val < 6 then (⟨m.val, by omega⟩ : Fin 9) else ⟨8, by decide⟩).val == 7 then
          Int.ofNat (starEntropy w0 (stepRole2B (fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨8, by decide⟩) m true)) -
          Int.ofNat (starEntropy w0 (stepRole2B (fun q => if q.val < 6 then ⟨q.val, by omega⟩ else ⟨8, by decide⟩) m false))
        else 0) = 0 := by
      have hz : ∀ m : Fin 7,
          ((if m.val < 6 then (⟨m.val, by omega⟩ : Fin 9) else ⟨8, by decide⟩).val == 6) = false ∧
          ((if m.val < 6 then (⟨m.val, by omega⟩ : Fin 9) else ⟨8, by decide⟩).val == 7) = false := by
        intro ⟨mv, hmv⟩; match mv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact ⟨rfl, rfl⟩ | m + 7 => omega
      rw [sumFinW_congr 7 _ (fun _ => (0 : Int)) (fun m => by rw [(hz m).1, (hz m).2]; rfl), sumFinW_zero]
    unfold evalRoleDiff2; rw [hstep0, Int.add_zero]
    -- Each of the 10 baseL and 12 baseR masks equals the corresponding `g1Sub` mask in `baseG1TermsL`/`baseG1TermsR`!
    have hL_eq : ∀ j : Fin 10, (fun s : Fin 7 => baseRole2L j (if s.val < 6 then ⟨s.val, by omega⟩ else ⟨8, by decide⟩)) =
        (match j.val with
         | 0 => g1Sub 49 | 1 => g1Sub 50 | 2 => g1Sub 52 | 3 => g1Sub 56 | 4 => g1Sub 12
         | 5 => g1Sub 19 | 6 => g1Sub 39 | 7 => g1Sub 43 | 8 => g1Sub 45 | _ => g1Sub 46) := by
      intro ⟨jv, hjv⟩; funext ⟨sv, hsv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => match sv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [baseRole2L, g1Sub] <;> rfl | _ + 7 => omega
      | _ + 10 => omega
    have hR_eq : ∀ j : Fin 12, (fun s : Fin 7 => baseRole2R j (if s.val < 6 then ⟨s.val, by omega⟩ else ⟨8, by decide⟩)) =
        (match j.val with
         | 0 => g1Sub 48 | 1 => g1Sub 1 | 2 => g1Sub 2 | 3 => g1Sub 4 | 4 => g1Sub 8
         | 5 => g1Sub 17 | 6 => g1Sub 18 | 7 => g1Sub 35 | 8 => g1Sub 44
         | 9 => g1Sub 47 | 10 => g1Sub 55 | _ => g1Sub 59) := by
      intro ⟨jv, hjv⟩; funext ⟨sv, hsv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => match sv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [baseRole2R, g1Sub] <;> rfl | _ + 7 => omega
      | _ + 12 => omega
    have hLsum : ∀ f : Fin 10 → Int, sumFinW 10 (fun i => Int.ofNat (w2BaseL i) * f i) =
        f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ +
        2 * f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ := fun f => by
      simp only [sumFinW]; change ((((((((((0 + 1 * f ⟨0, by decide⟩) + 1 * f ⟨1, by decide⟩) +
        1 * f ⟨2, by decide⟩) + 1 * f ⟨3, by decide⟩) + 1 * f ⟨4, by decide⟩) + 2 * f ⟨5, by decide⟩) +
        1 * f ⟨6, by decide⟩) + 1 * f ⟨7, by decide⟩) + 1 * f ⟨8, by decide⟩) + 1 * f ⟨9, by decide⟩) = _; omega
    have hRsum : ∀ f : Fin 12 → Int, sumFinW 12 (fun j => Int.ofNat (w2BaseR j) * f j) =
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
  rw [hmatch, baseG1Star_saturates_G1 i]
  omega

/-- Strict interiority witness: the 4-arm unit star `K_4(0, 1, 5, O)` evaluates to `4 > 0` for ALL `k : Nat`. -/
def posStar2 (k : Nat) : Fin (6 + k + 1) → Nat :=
  tupleWeight (fun i : Fin 4 =>
    match i.val with
    | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨5, by omega⟩ | _ => Fin.last (6 + k))
    (fun _ => 1)

theorem family2_strict_pos_witness (k : Nat) :
    evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy (posStar2 k) X)) = 4 := by
  let pts : Fin 4 → Fin (6 + k + 1) := fun i =>
    match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨5, by omega⟩ | _ => Fin.last (6 + k)
  have hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val := by
    intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab
    dsimp at hab
    match av, bv with
    | 0, 1 | 0, 2 | 1, 2 => simp [pts]
    | 0, 3 | 1, 3 | 2, 3 => simp [pts, Fin.last]; omega
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
    | _ + 4, _ | _, _ + 4 => omega
  have hconv : (fun X => Int.ofNat (starEntropy (posStar2 k) X)) =
      fun X => Int.ofNat (slotStarEntropy (fun _ => 1) (fun i => X (pts i))) := by
    funext X; unfold posStar2; rw [starEntropy_tupleWeight]
  rw [hconv, evalPhys_tuple2 k 4 pts hinc (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))]
  have hrv : (fun s : Fin 4 => partyRole2 k (pts s)) =
      fun s => match s.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨5, by decide⟩ | _ => ⟨8, by decide⟩ := by
    funext ⟨sv, hsv⟩; unfold partyRole2 pts
    match sv with
    | 0 | 1 | 2 => simp <;> rfl
    | 3 => have hnot6 : ¬ (6 + k < 6) := (by omega); simp [Fin.last, hnot6]
    | m + 4 => omega
  rw [hrv]; decide

/-- Exact anchor evaluation: `⟨Q^{(2)}_{6+k}, W_{anchor}⟩ = -4` for ALL `k : Nat`. -/
theorem family2_anchor_val (k : Nat) :
    evalPhys (physNetCoeff2 k) (evenParityInt (liftBasePred k (baseG1Pred42 baseG1AnchorIdx))) = -4 := by
  let pts : Fin 4 → Fin (6 + k + 1) := fun i =>
    match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | _ => ⟨4, by omega⟩
  have hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val := by
    intro ⟨av, hav⟩ ⟨bv, hbv⟩ hab; dsimp at hab
    match av, bv with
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
    · simp only [h6, ↓reduceDIte, sumFin, hbeq, pts, Fin.val_castSucc, Fin.val_last]
      rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
      match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
    · simp only [h6, ↓reduceDIte]
      have h0 : sumFin 4 (fun i => if true && (pts i == p) then 1 else 0) = sumFin 4 (fun _ => 0) := by
        apply sumFin_congr; intro ⟨iv, hiv⟩
        have hne : pts ⟨iv, hiv⟩ ≠ p := by
          intro heq; have hv := congrArg Fin.val heq
          match iv with | 0 | 1 | 2 | 3 => simp [pts] at hv; omega | m + 4 => omega
        simp [beq_false_of_ne hne]
      rw [h0, sumFin_zero]
      by_cases hO : p.val = 6 + k <;> simp [hO] <;> rfl
  have hconv : evenParityInt (liftBasePred k (baseG1Pred42 baseG1AnchorIdx)) =
      fun X => slotEvenParityInt (fun _ => true) (fun i => X (pts i)) := by
    funext X; rw [hmask]; unfold evenParityInt evenParityNat slotEvenParityInt slotEvenParityNat
    rw [cardBool_tupleMask_and pts hinj (fun _ => true) X]
  rw [hconv, evalPhys_tuple2 k 4 pts hinc (slotEvenParityInt (fun _ => true))]
  have hrv : (fun s : Fin 4 => partyRole2 k (pts s)) =
      fun s => match s.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨4, by decide⟩ := by
    funext ⟨sv, hsv⟩; unfold partyRole2 pts
    match sv with | 0 | 1 | 2 | 3 => simp <;> rfl | m + 4 => omega
  rw [hrv]; decide

/-- Exact `K(4)` spectrum bound: on EVERY 4-arm unit star `K_4`, `k24_2ladder_G1` evaluates
    exclusively to `{0, 2, 4}` (in particular `≤ 4`) for ALL `k : Nat`. -/
def validRole4Of2 (r0 r1 r2 r3 : Fin 9) : Bool :=
  validPair2 r0 r1 && validPair2 r1 r2 && validPair2 r2 r3

/-- Auxiliary definition `mkVec4` in `Family2Ladder3`. -/
def mkVec4 {α : Type} (a0 a1 a2 a3 : α) (i : Fin 4) : α :=
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

/-- Auxiliary definition `checkK4Val2` in `Family2Ladder3`. -/
def checkK4Val2 (code : Nat) : Bool :=
  let r0 : Fin 9 := ⟨code / 729 % 9, by omega⟩
  let r1 : Fin 9 := ⟨code / 81 % 9, by omega⟩
  let r2 : Fin 9 := ⟨code / 9 % 9, by omega⟩
  let r3 : Fin 9 := ⟨code % 9, by omega⟩
  if validRole4Of2 r0 r1 r2 r3 then
    let v := evalRoleDiff2 4 (mkVec4 r0 r1 r2 r3) (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))
    v == 0 || v == 2 || v == 4
  else true

theorem checkK4Val2_all : allPow2 13 0 (fun c => if c < 6561 then checkK4Val2 c else true) = true := by
  decide

theorem family2_k4_values (k : Nat) (pts : Fin 4 → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) :
    let v := evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X))
    v = 0 ∨ v = 2 ∨ v = 4 := by
  have hconv : (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) =
      fun X => Int.ofNat (slotStarEntropy (fun _ => 1) (fun i => X (pts i))) := by
    funext X; rw [starEntropy_tupleWeight]
  dsimp only; rw [hconv, evalPhys_tuple2 k 4 pts hinc (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))]
  let r0 := partyRole2 k (pts ⟨0, by decide⟩)
  let r1 := partyRole2 k (pts ⟨1, by decide⟩)
  let r2 := partyRole2 k (pts ⟨2, by decide⟩)
  let r3 := partyRole2 k (pts ⟨3, by decide⟩)
  have hrv : (fun s : Fin 4 => partyRole2 k (pts s)) = mkVec4 r0 r1 r2 r3 := by
    funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 | 3 => rfl | m + 4 => omega
  rw [hrv]
  have hval : validRole4Of2 r0 r1 r2 r3 = true := by
    unfold validRole4Of2
    rw [partyRole2_validPair k (hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)),
        partyRole2_validPair k (hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
        partyRole2_validPair k (hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))]
    rfl
  let code : Nat := r0.val * 729 + r1.val * 81 + r2.val * 9 + r3.val
  have hcode_lt : code < 6561 := by have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega
  have hchk := (allPow2_eq_true_iff 13 0 _).mp checkK4Val2_all code (Nat.zero_le _) (by omega)
  simp only [hcode_lt, ↓reduceIte] at hchk
  unfold checkK4Val2 at hchk; dsimp only at hchk
  have hd0 : (⟨code / 729 % 9, by omega⟩ : Fin 9) = r0 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  have hd1 : (⟨code / 81 % 9, by omega⟩ : Fin 9) = r1 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  have hd2 : (⟨code / 9 % 9, by omega⟩ : Fin 9) = r2 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  have hd3 : (⟨code % 9, by omega⟩ : Fin 9) = r3 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
  rw [hd0, hd1, hd2, hd3, hval] at hchk
  simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hchk
  rcases hchk with (h0 | h2) | h4
  · exact Or.inl h0
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h4)

theorem family2_k4_le_four (k : Nat) (pts : Fin 4 → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) :
    evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) ≤ 4 := by
  rcases family2_k4_values k pts hinc with h | h | h <;> omega

/-! ## 4. All-`k` `r = 4` Even-Parity Vanishing via 3-Round Base-Party Flower5 BFS -/

/-- Auxiliary definition `baseRoleOfFin7Of2` in `Family2Ladder3`. -/
def baseRoleOfFin7Of2 (q : Fin 7) : Fin 9 :=
  if h : q.val < 6 then ⟨q.val, by omega⟩ else ⟨8, by decide⟩

theorem partyRole2_liftBaseParty (k : Nat) (q : Fin 7) :
    partyRole2 k (liftBaseParty k q) = baseRoleOfFin7Of2 q := by
  unfold partyRole2 liftBaseParty baseRoleOfFin7Of2
  by_cases h : q.val < 6
  · simp [h]
  · have hnot6 : ¬ (6 + k < 6) := by omega
    simp [h, hnot6]

/-- Exact 3-round Flower5 BFS rank and `(base party q : Fin 7, heavy slot hIdx : Fin 5)` witness
    for all 44 non-saturating ladder 4-role signatures of `k24_2ladder_G1`. -/
def bfs2Info (r0 r1 r2 r3 : Fin 9) : Nat × Fin 7 × Fin 5 :=
  match r0.val, r1.val, r2.val, r3.val with

  | 0, 1, 2, 6 => (1, ⟨4, by decide⟩, ⟨3, by decide⟩)
  | 0, 1, 3, 6 => (1, ⟨4, by decide⟩, ⟨3, by decide⟩)
  | 0, 2, 3, 6 => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 0, 2, 4, 7 => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 2, 5, 7 => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 2, 7, 6 => (2, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 2, 7, 8 => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 4, 7 => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 5, 7 => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 7, 6 => (2, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 7, 8 => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 5, 7, 8 => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 1, 2, 3, 6 => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 1, 2, 6, 7 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 2, 6, 8 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 3, 6, 7 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 3, 6, 8 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 5, 6, 8 => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 4, 6 => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 2, 3, 4, 7 => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 5, 7 => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 6, 7 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 6, 8 => (1, ⟨5, by decide⟩, ⟨2, by decide⟩)
  | 2, 3, 7, 6 => (2, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 4, 6, 7 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 4, 6, 8 => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 4, 7, 8 => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 5, 6, 7 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 6, 7, 6 => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 6, 7, 8 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 7, 6, 7 => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 7, 6, 8 => (2, ⟨4, by decide⟩, ⟨1, by decide⟩)
  | 3, 4, 6, 7 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 6, 8 => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 7, 8 => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3, 5, 6, 7 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 7, 6 => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 7, 8 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 6, 7 => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 6, 8 => (2, ⟨4, by decide⟩, ⟨1, by decide⟩)
  | 4, 5, 6, 8 => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4, 5, 7, 8 => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 5, 6, 7, 8 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 5, 7, 6, 8 => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | _, _, _, _ => (0, ⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Auxiliary definition `bfs2Rank` in `Family2Ladder3`. -/
def bfs2Rank (rv : Fin 4 → Fin 9) : Nat :=
  (bfs2Info (rv ⟨0, by decide⟩) (rv ⟨1, by decide⟩) (rv ⟨2, by decide⟩) (rv ⟨3, by decide⟩)).1

/-- Auxiliary definition `isBaseRole2` in `Family2Ladder3`. -/
def isBaseRole2 (r : Fin 9) : Bool :=
  r.val < 6 || r.val == 8

/-- Auxiliary definition `insertBasePos2` in `Family2Ladder3`. -/
def insertBasePos2 (rv : Fin 4 → Fin 9) (qr : Fin 9) : Fin 5 :=
  ⟨sumFin 4 (fun i => if (rv i).val < qr.val then 1 else 0), by
    have hle : ∀ (m : Nat) (f : Fin m → Bool), sumFin m (fun i => if f i then 1 else 0) ≤ m := by
      intro m; induction m with
      | zero => intro _; exact Nat.le_refl 0
      | succ n ih => intro f; simp only [sumFin]; have := ih (fun i => f i.castSucc); cases f (Fin.last n) <;> simp <;> omega
    have := hle 4 (fun i => decide ((rv i).val < qr.val))
    have heq : sumFin 4 (fun i => if (rv i).val < qr.val then 1 else 0) =
        sumFin 4 (fun i => if decide ((rv i).val < qr.val) then 1 else 0) := by
      apply sumFin_congr; intro i; by_cases h : (rv i).val < qr.val <;> simp [h]
    omega⟩

/-- Auxiliary definition `checkBfs2Entry` in `Family2Ladder3`. -/
def checkBfs2Entry (code : Nat) : Bool :=
  let r0 : Fin 9 := ⟨code / 729 % 9, by omega⟩
  let r1 : Fin 9 := ⟨code / 81 % 9, by omega⟩
  let r2 : Fin 9 := ⟨code / 9 % 9, by omega⟩
  let r3 : Fin 9 := ⟨code % 9, by omega⟩
  if validRole4Of2 r0 r1 r2 r3 then
    let rv := mkVec4 r0 r1 r2 r3
    let info := bfs2Info r0 r1 r2 r3
    if info.1 == 0 then
      (isBaseRole2 r0 && isBaseRole2 r1 && isBaseRole2 r2 && isBaseRole2 r3) ||
      (evalRoleDiff2 4 rv (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b)) == 0)
    else
      let qr := baseRoleOfFin7Of2 info.2.1
      let disj := (r0 != qr) && (r1 != qr) && (r2 != qr) && (r3 != qr)
      let pos := insertBasePos2 rv qr
      let rv5 := insertSlot rv pos qr
      let fl5ok := evalRoleDiff2 5 rv5 (fun b => Int.ofNat (slotStarEntropy (flower5SlotW info.2.2) b)) == 0
      let decr := allFin 5 (fun j => if j == pos then true else decide (bfs2Rank (dropSlot rv5 j) < info.1))
      disj && fl5ok && decr
  else true

theorem checkBfs2_all : allPow2 13 0 (fun c => if c < 6561 then checkBfs2Entry c else true) = true := by
  decide

theorem family2_bfs_step (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0)
    (n : Nat)
    (ih : ∀ (pts : Fin 4 → Fin (6 + k + 1)),
      (∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) →
      bfs2Rank (fun s => partyRole2 k (pts s)) ≤ n →
      evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0)
    (pts : Fin 4 → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val)
    (hrk : bfs2Rank (fun s => partyRole2 k (pts s)) ≤ n + 1) :
    evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 := by
  let r0 := partyRole2 k (pts ⟨0, by decide⟩)
  let r1 := partyRole2 k (pts ⟨1, by decide⟩)
  let r2 := partyRole2 k (pts ⟨2, by decide⟩)
  let r3 := partyRole2 k (pts ⟨3, by decide⟩)
  let rv := fun s => partyRole2 k (pts s)
  by_cases hle : bfs2Rank rv ≤ n
  · exact ih pts hinc hle
  · have hrk_eq : (bfs2Info r0 r1 r2 r3).1 = n + 1 := by
      unfold bfs2Rank at hrk hle; dsimp only [rv, r0, r1, r2, r3] at hrk hle ⊢; omega
    have hrv_eq : rv = mkVec4 r0 r1 r2 r3 := by
      funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 | 3 => rfl | m + 4 => omega
    have hval : validRole4Of2 r0 r1 r2 r3 = true := by
      unfold validRole4Of2
      rw [partyRole2_validPair k (hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)),
          partyRole2_validPair k (hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
          partyRole2_validPair k (hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))]
      rfl
    let code : Nat := r0.val * 729 + r1.val * 81 + r2.val * 9 + r3.val
    have hcode_lt : code < 6561 := by have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega
    have hchk := (allPow2_eq_true_iff 13 0 _).mp checkBfs2_all code (Nat.zero_le _) (by omega)
    simp only [hcode_lt, ↓reduceIte] at hchk
    unfold checkBfs2Entry at hchk; dsimp only at hchk
    have hd0 : (⟨code / 729 % 9, by omega⟩ : Fin 9) = r0 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    have hd1 : (⟨code / 81 % 9, by omega⟩ : Fin 9) = r1 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    have hd2 : (⟨code / 9 % 9, by omega⟩ : Fin 9) = r2 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    have hd3 : (⟨code % 9, by omega⟩ : Fin 9) = r3 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    have hne0 : ((bfs2Info r0 r1 r2 r3).1 == 0) = false := beq_false_of_ne (by omega)
    rw [hd0, hd1, hd2, hd3, hval] at hchk
    simp only [↓reduceIte, hne0, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hdisj, hfl5⟩, hdecr⟩
    let q := (bfs2Info r0 r1 r2 r3).2.1
    let hIdx := (bfs2Info r0 r1 r2 r3).2.2
    let qr := baseRoleOfFin7Of2 q
    let pos := insertBasePos2 (mkVec4 r0 r1 r2 r3) qr
    let pts5 := insertSlot pts pos (liftBaseParty k q)
    have hdisj_i : ∀ i : Fin 4, rv i ≠ qr := by
      intro ⟨iv, hiv⟩
      simp only [bne_iff_ne] at hdisj
      match iv with
      | 0 => exact hdisj.1.1.1
      | 1 => exact hdisj.1.1.2
      | 2 => exact hdisj.1.2
      | 3 => exact hdisj.2
      | m + 4 => omega
    have hord_iff : ∀ i : Fin 4, (pts i).val < (liftBaseParty k q).val ↔ (rv i).val < qr.val := by
      intro i; dsimp only [rv, qr]; unfold partyRole2 liftBaseParty baseRoleOfFin7Of2
      by_cases hq6 : q.val < 6
      · simp only [hq6, ↓reduceDIte]
        by_cases hp6 : (pts i).val < 6
        · simp [hp6]
        · by_cases hpk : (pts i).val < 6 + k
          · simp only [hp6, hpk, ↓reduceDIte, ↓reduceIte]
            cases (((pts i).val - 6) % 2 == 0) <;> simp <;> omega
          · simp [hp6, hpk]; omega
      · simp only [hq6, ↓reduceDIte]
        by_cases hp6 : (pts i).val < 6
        · simp [hp6]; omega
        · by_cases hpk : (pts i).val < 6 + k
          · simp only [hp6, hpk, ↓reduceDIte, ↓reduceIte]
            cases (((pts i).val - 6) % 2 == 0) <;> simp <;> omega
          · have := (pts i).isLt; simp [hp6, hpk]; omega
    have hord_rev : ∀ i : Fin 4, (liftBaseParty k q).val < (pts i).val ↔ qr.val < (rv i).val := by
      intro i
      have hne_r : (rv i).val ≠ qr.val := fun h => hdisj_i i (Fin.ext h)
      have hne_p : (pts i).val ≠ (liftBaseParty k q).val := fun h =>
        hdisj_i i ((congrArg (partyRole2 k) (Fin.ext h)).trans (partyRole2_liftBaseParty k q))
      have hlt := hord_iff i
      omega
    have hleft : ∀ i : Fin 4, i.val < pos.val → (pts i).val < (liftBaseParty k q).val := by
      intro i hip; rw [hord_iff i]
      have hmono : ∀ a b : Fin 4, a.val < b.val → (rv b).val < qr.val → (rv a).val < qr.val := by
        intro a b hab hrb
        exact (hord_iff a).mp (Nat.lt_trans (hinc a b hab) ((hord_iff b).mpr hrb))
      apply Decidable.byContradiction; intro hnot
      have hge : ∀ j : Fin 4, i.val ≤ j.val → ¬ ((rv j).val < qr.val) := by
        intro j hij hltj
        by_cases heq : i.val = j.val
        · have : i = j := Fin.ext heq; subst this; exact hnot hltj
        · exact hnot (hmono i j (by omega) hltj)
      have hsum_le : pos.val ≤ i.val := by
        dsimp only [pos]; unfold insertBasePos2; rw [← hrv_eq]
        have hbound : ∀ (m : Nat) (f : Fin m → Bool) (k0 : Nat),
            (∀ j : Fin m, k0 ≤ j.val → f j = false) →
            sumFin m (fun j => if f j then 1 else 0) ≤ k0 := by
          intro m; induction m with
          | zero => intro _ _ _; exact Nat.zero_le _
          | succ m' ihm =>
            intro f k0 h0; simp only [sumFin]
            by_cases hkm : k0 ≤ m'
            · rw [h0 (Fin.last m') hkm]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ihm (fun j => f j.castSucc) k0 (fun j hj => h0 j.castSucc hj)
            · have hle : sumFin m' (fun j => if f j.castSucc then 1 else 0) ≤ m' := by
                clear h0 ihm; induction m' with
                | zero => exact Nat.le_refl 0
                | succ m'' ih'' => simp only [sumFin]; have := ih'' (fun j => f j.castSucc); cases f (Fin.last m'').castSucc <;> simp <;> omega
              cases f (Fin.last m') <;> simp <;> omega
        have h1 := hbound 4 (fun j => decide ((rv j).val < qr.val)) i.val (fun j hj => decide_eq_false (hge j hj))
        have h2 : sumFin 4 (fun j => if (rv j).val < qr.val then 1 else 0) =
            sumFin 4 (fun j => if decide ((rv j).val < qr.val) then 1 else 0) := by
          apply sumFin_congr; intro j; by_cases h : (rv j).val < qr.val <;> simp [h]
        dsimp only; rw [h2]; exact h1
      omega
    have hright : ∀ i : Fin 4, pos.val ≤ i.val → (liftBaseParty k q).val < (pts i).val := by
      intro i hip; rw [hord_rev i]
      have hne_r : (rv i).val ≠ qr.val := fun h => hdisj_i i (Fin.ext h)
      apply Decidable.byContradiction; intro hnot
      have hlti : (rv i).val < qr.val := by omega
      have hlt_all : ∀ j : Fin 4, j.val ≤ i.val → (rv j).val < qr.val := by
        intro j hji
        by_cases heq : j.val = i.val
        · have : j = i := Fin.ext heq; subst this; exact hlti
        · exact (hord_iff j).mp (Nat.lt_trans (hinc j i (by omega)) ((hord_iff i).mpr hlti))
      have hsum_ge : i.val + 1 ≤ pos.val := by
        dsimp only [pos]; unfold insertBasePos2; rw [← hrv_eq]
        have hlb : ∀ (m : Nat) (f : Fin m → Bool) (k0 : Nat),
            k0 ≤ m → (∀ j : Fin m, j.val < k0 → f j = true) →
            k0 ≤ sumFin m (fun j => if f j then 1 else 0) := by
          intro m; induction m with
          | zero => intro _ k0 hk _; omega
          | succ m' ihm =>
            intro f k0 hk h1; simp only [sumFin]
            by_cases hkm : k0 ≤ m'
            · have := ihm (fun j => f j.castSucc) k0 hkm (fun j hj => h1 j.castSucc hj)
              cases f (Fin.last m') <;> simp <;> omega
            · have hk_eq : k0 = m' + 1 := by omega
              subst hk_eq
              rw [h1 (Fin.last m') (by simp)]
              have := ihm (fun j => f j.castSucc) m' (Nat.le_refl _) (fun j hj => h1 j.castSucc (by dsimp; omega))
              simp; omega
        have h1 := hlb 4 (fun j => decide ((rv j).val < qr.val)) (i.val + 1) i.isLt
          (fun j hj => decide_eq_true (hlt_all j (by omega)))
        have h2 : sumFin 4 (fun j => if (rv j).val < qr.val then 1 else 0) =
            sumFin 4 (fun j => if decide ((rv j).val < qr.val) then 1 else 0) := by
          apply sumFin_congr; intro j; by_cases h : (rv j).val < qr.val <;> simp [h]
        dsimp only; rw [h2]; exact h1
      omega
    have hinc5 : ∀ a b : Fin 5, a.val < b.val → (pts5 a).val < (pts5 b).val :=
      insertSlot_strictMono pts hinc (liftBaseParty k q) pos hleft hright
    have hrv5 : (fun s : Fin 5 => partyRole2 k (pts5 s)) = insertSlot (mkVec4 r0 r1 r2 r3) pos qr := by
      funext s; dsimp only [pts5]; unfold insertSlot
      split
      · rw [← hrv_eq]
      · split
        · exact partyRole2_liftBaseParty k q
        · rw [← hrv_eq]
    have hdrop_self : dropSlot pts5 pos = pts := dropSlot_insertSlot_self pts pos (liftBaseParty k q)
    rw [← hdrop_self]
    apply evalPhys_evenParity_flower5_step D hbell pts5 hinc5 hIdx pos
    · apply hsat
      have hconv : (fun X => Int.ofNat (starEntropy (tupleWeight pts5 (flower5SlotW hIdx)) X)) =
          fun X => Int.ofNat (slotStarEntropy (flower5SlotW hIdx) (fun i => X (pts5 i))) := by
        funext X; rw [starEntropy_tupleWeight]
      rw [hconv, evalPhys_tuple2 k 5 pts5 hinc5 (fun b => Int.ofNat (slotStarEntropy (flower5SlotW hIdx) b)), hrv5]
      exact hfl5
    · intro j hj
      apply ih (dropSlot pts5 j) (dropSlot_strictMono pts5 hinc5 j)
      have hdrop_rv : (fun s : Fin 4 => partyRole2 k (dropSlot pts5 j s)) =
          dropSlot (insertSlot (mkVec4 r0 r1 r2 r3) pos qr) j := by
        funext s; unfold dropSlot; split <;> rw [← hrv5]
      rw [hdrop_rv]
      have hall := allFin_eq_true_iff.mp hdecr j
      dsimp only [pos, qr, q] at hj ⊢
      simp [hj] at hall
      omega

/-- Any functional `D` vanishing on Bell pairs, on the 41 lifted base `G_1` stars, on all
    saturating `K_4` and `Flower5` stars of `k24_2ladder_G1`, and on the lifted anchor subset
    vanishes on EVERY 4-element parity functional `evenParityInt M` (`|M| = 4`). -/
theorem family2_evenParity_card4 (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0)
    (hanchor : evalPhys D (evenParityInt (liftBasePred k (baseG1Pred42 baseG1AnchorIdx))) = 0) :
    ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 4 → evalPhys D (evenParityInt M) = 0 := by
  have hbase42 := evalPhys_base42_eq_zero_of_G1_sat k D hbell
    (fun i => hsat _ (family2_baseG1_sat k i)) hanchor
  -- Strong induction on `n = bfs2Rank rv`:
  have hInd : ∀ (n : Nat) (pts : Fin 4 → Fin (6 + k + 1))
      (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val),
      bfs2Rank (fun s => partyRole2 k (pts s)) ≤ n →
      evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 := by
    intro n; induction n with
    | zero =>
      intro pts hinc hrk
      let r0 := partyRole2 k (pts ⟨0, by decide⟩)
      let r1 := partyRole2 k (pts ⟨1, by decide⟩)
      let r2 := partyRole2 k (pts ⟨2, by decide⟩)
      let r3 := partyRole2 k (pts ⟨3, by decide⟩)
      let rv := fun s => partyRole2 k (pts s)
      have hrv_eq : rv = mkVec4 r0 r1 r2 r3 := by
        funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 | 3 => rfl | m + 4 => omega
      have hval : validRole4Of2 r0 r1 r2 r3 = true := by
        unfold validRole4Of2
        rw [partyRole2_validPair k (hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)),
            partyRole2_validPair k (hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
            partyRole2_validPair k (hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))]
        rfl
      let code : Nat := r0.val * 729 + r1.val * 81 + r2.val * 9 + r3.val
      have hcode_lt : code < 6561 := by have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega
      have hchk := (allPow2_eq_true_iff 13 0 _).mp checkBfs2_all code (Nat.zero_le _) (by omega)
      simp only [hcode_lt, ↓reduceIte] at hchk
      unfold checkBfs2Entry at hchk; dsimp only at hchk
      have hd0 : (⟨code / 729 % 9, by omega⟩ : Fin 9) = r0 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      have hd1 : (⟨code / 81 % 9, by omega⟩ : Fin 9) = r1 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      have hd2 : (⟨code / 9 % 9, by omega⟩ : Fin 9) = r2 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      have hd3 : (⟨code % 9, by omega⟩ : Fin 9) = r3 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      have hrk0 : (bfs2Info r0 r1 r2 r3).1 = 0 := by
        unfold bfs2Rank at hrk; dsimp only [rv, r0, r1, r2, r3] at hrk ⊢; omega
      rw [hd0, hd1, hd2, hd3, hval] at hchk
      simp only [↓reduceIte, hrk0, beq_self_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ | hk4
      · -- All 4 points are base parties `{0..5, O}`: apply `hbase42`!
        let toBase : Fin 4 → Fin 7 := fun i =>
          if h : (pts i).val < 6 then ⟨(pts i).val, by omega⟩ else ⟨6, by decide⟩
        have hlift_eq : ∀ i : Fin 4, liftBaseParty k (toBase i) = pts i := by
          intro i
          have hbi : isBaseRole2 (rv i) = true := by
            rcases i with ⟨iv, hiv⟩
            match iv with | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3 | m + 4 => omega
          dsimp only [toBase]; unfold liftBaseParty
          by_cases h6 : (pts i).val < 6
          · simp [h6]
          · have hO : (pts i).val = 6 + k := by
              dsimp only [rv] at hbi; unfold isBaseRole2 partyRole2 at hbi
              by_cases hlt : (pts i).val < 6 + k
              · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hbi
                split at hbi <;> simp at hbi
              · have := (pts i).isLt; omega
            simp only [h6, ↓reduceDIte]; exact Fin.ext hO.symm
        have hM_eq : tupleMask pts (fun _ => true) = liftBasePred k (tupleMask toBase (fun _ => true)) := by
          have htm := tupleMask_liftBaseParty_eq_liftBasePred k toBase (fun _ => true)
          have hcomp : (fun i => liftBaseParty k (toBase i)) = pts := funext hlift_eq
          rw [hcomp] at htm; exact htm
        have hcard4 : cardBool (tupleMask toBase (fun _ => true)) = 4 := by
          have hinjB : ∀ a b : Fin 4, toBase a = toBase b → a = b := fun a b h =>
            inj_of_strictMono hinc a b (by rw [← hlift_eq a, ← hlift_eq b, h])
          have h1 := cardBool_tupleMask_and toBase hinjB (fun _ => true) (fun _ => true)
          have hlhs : (fun p : Fin 7 => tupleMask toBase (fun _ => true) p && true) = tupleMask toBase (fun _ => true) := by
            funext p; simp
          rw [hlhs] at h1; rw [h1]; decide
        rw [hM_eq]
        exact hbase42 (tupleMask toBase (fun _ => true)) (Or.inl hcard4)
      · -- Saturating `K_4` star!
        apply evalPhys_evenParity_k4_step D hbell pts hinc
        apply hsat
        have hconv : (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) =
            fun X => Int.ofNat (slotStarEntropy (fun _ => 1) (fun i => X (pts i))) := by
          funext X; rw [starEntropy_tupleWeight]
        rw [hconv, evalPhys_tuple2 k 4 pts hinc (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))]
        change evalRoleDiff2 4 rv (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b)) = 0
        rw [hrv_eq]; exact hk4
    | succ n ih => exact family2_bfs_step k D hbell hsat n ih
  -- Reduce any `M` with `cardBool M = 4` to `sortedTupleOfPred M`:
  intro M hM4
  let pts : Fin 4 → Fin (6 + k + 1) := fun i => sortedTupleOfPred M ⟨i.val, by omega⟩
  have hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val :=
    fun a b hab => sortedTupleOfPred_strictMono M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
  have hmask : tupleMask pts (fun _ => true) = M := by
    have h1 := tupleMask_sortedTupleOfPred M
    funext p; rw [← h1]; unfold tupleMask; congr 1
    have hcast : ∀ (m : Nat) (hm : m = cardBool M),
        sumFin m (fun i => if true && (sortedTupleOfPred M ⟨i.val, by omega⟩ == p) then 1 else 0) =
        sumFin (cardBool M) (fun i => if true && (sortedTupleOfPred M i == p) then 1 else 0) := by
      intro m hm; subst hm; rfl
    exact hcast 4 hM4.symm
  rw [← hmask]
  exact hInd (bfs2Rank (fun s => partyRole2 k (pts s))) pts hinc (Nat.le_refl _)

end HECK24

end

end Papers.hec_ladder_facets
