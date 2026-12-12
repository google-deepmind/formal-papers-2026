module

/-
Source attribution:
Formalizes Lemma 5.9 (Patel–Regts connected-subgraph cumulant algorithm for Taylor coefficients) of
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
by Zejia Chen, Chunyang Wang, and Xinyuan Zhang (arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.EndpointZeroFree
public import Papers.arxiv_2610_40510.BarvinokInterpolation

import PaperLib.Combinatorics.SimpleGraph.PolymerModel.ConnectedSubgraphs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patel–Regts Connected-Subgraph Cumulants for Hardcore and Potts Models

Formalizes Lemma 5.9 (`patel_regts_taylor_coeffs`) of arXiv:2610.40510v2: deterministic
connected-subgraph cumulant algorithms `patelRegtsHardcoreAlg` and `patelRegtsPottsAlg`
computing the exact rational degree-`m` Taylor coefficients of `log((1 - 2z)^(d * n) Z_G(z))`
and `log(q^{-n} Z_{G,q}(1 - z))` at `0` in `≤ C₁ * (n + 1) * exp(C₃ * m)` steps.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2610_40510

section PatelRegts

private lemma exists_erase_connected {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {v : V} (hv : v ∈ S) (hcard : 2 ≤ S.card)
    (hconn : (G.induce (S : Set V)).Connected) :
    ∃ w ∈ S, w ≠ v ∧ (G.induce ((S.erase w : Finset V) : Set V)).Connected ∧
      ∃ u ∈ S.erase w, G.Adj u w := by
  set H := G.induce (S : Set V)
  obtain ⟨w_att, -, hw_max⟩ := Finset.exists_max_image S.attach
    (fun x ↦ H.dist ⟨v, hv⟩ x) ⟨⟨v, hv⟩, Finset.mem_attach _ _⟩
  set w : V := w_att.1
  obtain ⟨z, hzS, hzv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
  have hz_pos : 0 < H.dist ⟨v, hv⟩ ⟨z, hzS⟩ := Nat.pos_of_ne_zero fun h0 ↦
    hzv (congrArg Subtype.val ((hconn.dist_eq_zero_iff).mp h0).symm)
  have hw_pos : 0 < H.dist ⟨v, hv⟩ w_att :=
    hz_pos.trans_le (hw_max ⟨z, hzS⟩ (Finset.mem_attach _ _))
  have hwv : w ≠ v := fun h ↦ by
    have : w_att = ⟨v, hv⟩ := Subtype.ext h
    rw [this, SimpleGraph.dist_self] at hw_pos; omega
  have hadj_ex : ∃ u ∈ S.erase w, G.Adj u w := by
    obtain ⟨q⟩ := hconn w_att ⟨v, hv⟩
    cases q with
    | nil => exact (hwv rfl).elim
    | @cons _ u _ hadj _ =>
      exact ⟨u.1, Finset.mem_erase.mpr ⟨fun h ↦ hadj.ne (Subtype.ext h.symm), u.2⟩, hadj.symm⟩
  set H' := G.induce ((S.erase w : Finset V) : Set V)
  have hlift : ∀ {a b : ↥(S : Set V)} (p : H.Walk a b), w_att ∉ p.support →
      ∀ (ha : a.1 ∈ S.erase w) (hb : b.1 ∈ S.erase w), H'.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro _ ha _; exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj p ih =>
      intro hmem hx hz
      have hy : y.1 ∈ S.erase w := Finset.mem_erase.mpr
        ⟨fun h ↦ hmem (List.mem_cons_of_mem _ (by
          rw [← (Subtype.ext h : y = w_att)]; exact p.start_mem_support)), y.2⟩
      have hstep : H'.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hadj
      exact hstep.reachable.trans (ih (fun hm ↦ hmem (List.mem_cons_of_mem _ hm)) hy hz)
  have hwalk_pos : ∀ {a b : ↥(S : Set V)} (q : H.Walk a b), a ≠ b → 0 < q.length :=
    fun q hne ↦ by cases q with | nil => exact (hne rfl).elim | cons _ _ => simp
  have hv' : v ∈ S.erase w := Finset.mem_erase.mpr ⟨hwv.symm, hv⟩
  have hreach : ∀ x : ↥((S.erase w : Finset V) : Set V), H'.Reachable ⟨v, hv'⟩ x := fun x ↦ by
    have hxS : x.1 ∈ S := Finset.mem_of_mem_erase x.2
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨v, hv⟩ ⟨x.1, hxS⟩
    have hnot : w_att ∉ p.support := fun hmem ↦ by
      have hlen := congrArg SimpleGraph.Walk.length (p.take_spec hmem)
      rw [SimpleGraph.Walk.length_append] at hlen
      have hne : w_att ≠ ⟨x.1, hxS⟩ :=
        fun h ↦ Finset.ne_of_mem_erase x.2 (congrArg Subtype.val h).symm
      have hdrop_pos : 0 < (p.dropUntil w_att hmem).length := hwalk_pos _ hne
      have hdist_le : H.dist ⟨v, hv⟩ w_att ≤ (p.takeUntil w_att hmem).length :=
        SimpleGraph.dist_le _
      have hmax := hw_max ⟨x.1, hxS⟩ (Finset.mem_attach _ _)
      omega
    exact hlift p hnot hv' x.2
  exact ⟨w, w_att.2, hwv,
    { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨⟨v, hv'⟩⟩ },
    hadj_ex⟩

/-- Frontier-expansion enumerator of rooted connected vertex subsets of cardinality `s`
containing `v` in a graph `G` on `Fin n`, with explicit step count. -/
@[expose] def enumRootedConn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (v : Fin n) : ℕ → Costed (Finset (Finset (Fin n)))
  | 0 => ⟨∅, 1⟩
  | 1 => ⟨{{v}}, 1⟩
  | s + 2 =>
      let prev := enumRootedConn G d v (s + 1)
      let next : Finset (Finset (Fin n)) :=
        prev.val.biUnion fun S ↦ S.biUnion fun u ↦
          ((G.neighborFinset u).filter fun w ↦ w ∉ S).image fun w ↦ insert w S
      ⟨next, prev.steps + prev.val.card * (s + 1) * (d + 1) + 1⟩

private lemma enumRootedConn_val {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (v : Fin n) (s : ℕ) :
    (enumRootedConn G d v s).val = PaperLib.SimpleGraph.sizedRootedConnectedSets G v s := by
  induction s with
  | zero => simp [enumRootedConn]
  | succ s ih =>
    cases s with
    | zero => simp [enumRootedConn]
    | succ s =>
      ext T
      simp only [enumRootedConn, ih, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset, PaperLib.SimpleGraph.mem_sizedRootedConnectedSets]
      constructor
      · rintro ⟨S, ⟨hvS, hScard, hSconn⟩, u, huS, w, ⟨huw, hwS⟩, rfl⟩
        refine ⟨Finset.mem_insert_of_mem hvS, by rw [Finset.card_insert_of_notMem hwS, hScard], ?_⟩
        set H' := G.induce ((insert w S : Finset (Fin n)) : Set (Fin n))
        have hreach : ∀ a : ↥((insert w S : Finset (Fin n)) : Set (Fin n)),
            H'.Reachable ⟨u, Finset.mem_insert_of_mem huS⟩ a := fun a ↦ by
          rcases Finset.mem_insert.mp a.2 with ha | ha
          · have hadj : H'.Adj ⟨u, Finset.mem_insert_of_mem huS⟩ a := by
              change G.Adj u a.1; rw [ha]; exact huw
            exact hadj.reachable
          · obtain ⟨p⟩ := hSconn ⟨u, huS⟩ ⟨a.1, ha⟩
            let f : G.induce (S : Set (Fin n)) →g H' :=
              ⟨fun z ↦ ⟨z.1, Finset.mem_insert_of_mem z.2⟩, fun h ↦ h⟩
            exact ⟨p.map f⟩
        exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b),
                nonempty := ⟨⟨u, Finset.mem_insert_of_mem huS⟩⟩ }
      · rintro ⟨hvT, hTcard, hTconn⟩
        obtain ⟨w, hwT, hwv, hconn', u, huE, huw⟩ :=
          exists_erase_connected G hvT (by omega) hTconn
        refine ⟨T.erase w, ⟨Finset.mem_erase.mpr ⟨hwv.symm, hvT⟩,
          by rw [Finset.card_erase_of_mem hwT, hTcard]; omega, hconn'⟩, u, huE, w,
          ⟨huw, Finset.notMem_erase w T⟩, Finset.insert_erase hwT⟩

private lemma enumRootedConn_card_le {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin n, G.degree u ≤ d) (v : Fin n) (s : ℕ) :
    ((enumRootedConn G d v s).val.card : ℝ) ≤
      Real.exp 1 * (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ s := by
  rw [enumRootedConn_val]
  cases s with
  | zero =>
    simp only [PaperLib.SimpleGraph.sizedRootedConnectedSets_zero, Finset.card_empty, Nat.cast_zero]
    positivity
  | succ s =>
    have hΔ : ∀ u : Fin n, (G.neighborSet u).ncard ≤ d := fun u ↦ by
      rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]; exact hdeg u
    have hbd := PaperLib.SimpleGraph.card_sizedRootedConnectedSets_le_exp_mul_pow G hΔ v
      (Nat.succ_pos s)
    have h1 : (1 : ℝ) ≤ Real.exp 1 * ((d + 1 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
        (by exact_mod_cast Nat.succ_pos d)
    have hbase : Real.exp 1 * (d : ℝ) ≤ Real.exp 1 * ((d + 1 : ℕ) : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ d
    refine hbd.trans (by
      calc
        Real.exp 1 * (Real.exp 1 * (d : ℝ)) ^ s
          ≤ Real.exp 1 * (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ s := by gcongr
        _ ≤ Real.exp 1 * (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ (s + 1) := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_right (by positivity) h1) (by positivity))

private lemma enumRootedConn_steps_le {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin n, G.degree u ≤ d) (v : Fin n) (s : ℕ) :
    ((enumRootedConn G d v s).steps : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * Real.exp 1 *
        (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ s + ((s + 1 : ℕ) : ℝ) := by
  induction s with
  | zero =>
    simp only [enumRootedConn, zero_add, Nat.cast_one, one_pow, one_mul, pow_zero, mul_one,
      le_add_iff_nonneg_left]
    positivity
  | succ s ih =>
    cases s with
    | zero =>
      simp only [enumRootedConn, Nat.cast_one]
      have hpos : (0 : ℝ) ≤ ((0 + 1 + 1 : ℕ) : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * Real.exp 1 *
          (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ (0 + 1) := by positivity
      have h2 : (1 : ℝ) ≤ ((0 + 1 + 1 : ℕ) : ℝ) := by norm_num
      linarith
    | succ s =>
      have hc := enumRootedConn_card_le G hdeg v (s + 1)
      have he1 : (1 : ℝ) ≤ Real.exp 1 * ((d + 1 : ℕ) : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
          (by exact_mod_cast Nat.succ_pos d)
      have hpow_le : (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ (s + 1) ≤
          (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ (s + 2) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) he1
      have hterm : ((enumRootedConn G d v (s + 1)).val.card : ℝ) *
            ((s + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ≤
          ((s + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * Real.exp 1 *
            (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ (s + 1) := by
        have hmul := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤
          ((s + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))
        linarith
      have hsum_coef : ((s + 2 : ℕ) : ℝ) ^ 2 + ((s + 1 : ℕ) : ℝ) ≤
          ((s + 3 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      have h1 : (((s + 2 : ℕ) : ℝ) ^ 2 + ((s + 1 : ℕ) : ℝ)) *
          (((d + 1 : ℕ) : ℝ) * Real.exp 1 * (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ (s + 1)) ≤
          ((s + 3 : ℕ) : ℝ) ^ 2 *
          (((d + 1 : ℕ) : ℝ) * Real.exp 1 * (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ (s + 2)) := by
        gcongr
      change (((enumRootedConn G d v (s + 1)).steps +
        (enumRootedConn G d v (s + 1)).val.card * (s + 1) * (d + 1) + 1 : ℕ) : ℝ) ≤ _
      have hcast : (((enumRootedConn G d v (s + 1)).steps +
          (enumRootedConn G d v (s + 1)).val.card * (s + 1) * (d + 1) + 1 : ℕ) : ℝ) =
        ((enumRootedConn G d v (s + 1)).steps : ℝ) +
          ((enumRootedConn G d v (s + 1)).val.card : ℝ) *
            ((s + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hadd : ((s + 2 : ℕ) : ℝ) + 1 = ((s + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; linarith

private lemma nat_succ_le_exp (m : ℕ) : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (m : ℝ) := by
  push_cast; linarith [Real.add_one_le_exp (m : ℝ)]

private lemma sum_enum_steps_le {n d M : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin n, G.degree u ≤ d) {B Cw : ℝ} (hB : 1 ≤ B) (hCw : 1 ≤ Cw)
    (work : ℕ → ℕ)
    (hwork : ∀ s ∈ Finset.Icc 1 M, (work s : ℝ) ≤ Cw * B ^ s * ((M + 1 : ℕ) : ℝ) ^ 2) :
    let base : ℝ := B * Real.exp 1 * ((d + 1 : ℕ) : ℝ)
    ((∑ s ∈ Finset.Icc 1 M, ∑ v : Fin n,
        ((enumRootedConn G d v s).steps + (enumRootedConn G d v s).val.card * work s) : ℕ) : ℝ) ≤
      ((Cw + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1) * ((n + 1 : ℕ) : ℝ) *
        Real.exp ((Real.log base + 3) * (M : ℝ)) := by
  intro base
  have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hd_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hbase_ge1 : (1 : ℝ) ≤ base :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB he_ge1) hd_ge1
  have hbase_pow : ∀ s ≤ M, base ^ s ≤ Real.exp (Real.log base * (M : ℝ)) := fun s hs ↦
    (pow_le_pow_right₀ hbase_ge1 hs).trans_eq (by
      conv_lhs => rw [← Real.exp_log (by linarith : 0 < base)]
      rw [← Real.exp_nat_mul, mul_comm])
  have hterm : ∀ s ∈ Finset.Icc 1 M, ∀ v : Fin n,
      ((enumRootedConn G d v s).steps : ℝ) +
          ((enumRootedConn G d v s).val.card : ℝ) * (work s : ℝ) ≤
        ((Cw + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1) *
          ((M + 1 : ℕ) : ℝ) ^ 2 * Real.exp (Real.log base * (M : ℝ)) := fun s hs v ↦ by
    have hsM : s ≤ M := (Finset.mem_Icc.mp hs).2
    have hst := enumRootedConn_steps_le G hdeg v s
    have hcd := enumRootedConn_card_le G hdeg v s
    have hB_le : (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ s * B ^ s ≤
        Real.exp (Real.log base * (M : ℝ)) := by
      rw [← mul_pow, show Real.exp 1 * ((d + 1 : ℕ) : ℝ) * B = base by dsimp only [base]; ring]
      exact hbase_pow s hsM
    have hed_le : (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ s ≤ Real.exp (Real.log base * (M : ℝ)) :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)).trans hB_le
    have hpart2 : ((enumRootedConn G d v s).val.card : ℝ) * (work s : ℝ) ≤
        Cw * Real.exp 1 * ((M + 1 : ℕ) : ℝ) ^ 2 * Real.exp (Real.log base * (M : ℝ)) :=
      (mul_le_mul hcd (hwork s hs) (by positivity) (by positivity)).trans (by
        have h := mul_le_mul_of_nonneg_left hB_le
          (by positivity : (0 : ℝ) ≤ Cw * Real.exp 1 * ((M + 1 : ℕ) : ℝ) ^ 2)
        linarith)
    have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hsM
    have hM1_ge1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.log base * (M : ℝ)) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg hbase_ge1) (Nat.cast_nonneg M))
    have hpart1 : ((enumRootedConn G d v s).steps : ℝ) ≤
        (((d + 1 : ℕ) : ℝ) * Real.exp 1 + 1) * ((M + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (Real.log base * (M : ℝ)) := by
      have h1 : ((s + 1 : ℕ) : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * Real.exp 1 *
          (Real.exp 1 * ((d + 1 : ℕ) : ℝ)) ^ s ≤
          ((M + 1 : ℕ) : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) * Real.exp 1 *
          Real.exp (Real.log base * (M : ℝ)) := by gcongr
      have h2 : ((s + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 * Real.exp (Real.log base * (M : ℝ)) :=
        (hs1_le.trans (by nlinarith)).trans (le_mul_of_one_le_right (by positivity) hexp_ge1)
      linarith
    linarith
  conv_lhs => simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul]
  have hsum : ∑ s ∈ Finset.Icc 1 M, ∑ v : Fin n,
        (((enumRootedConn G d v s).steps : ℝ) +
          ((enumRootedConn G d v s).val.card : ℝ) * (work s : ℝ)) ≤
      ∑ _s ∈ Finset.Icc 1 M, ∑ _v : Fin n,
        (((Cw + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1) *
          ((M + 1 : ℕ) : ℝ) ^ 2 * Real.exp (Real.log base * (M : ℝ))) :=
    Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun v _ ↦ hterm s hs v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel] at hsum
  have hM_le : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hM3_exp : ((M + 1 : ℕ) : ℝ) ^ 3 * Real.exp (Real.log base * (M : ℝ)) ≤
      Real.exp ((Real.log base + 3) * (M : ℝ)) := by
    have h3 : ((M + 1 : ℕ) : ℝ) ^ 3 ≤ Real.exp (3 * (M : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) (nat_succ_le_exp M) 3).trans_eq
        (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hC_nn : 0 ≤ ((Cw + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1) := by positivity
  calc
    _ ≤ (M : ℝ) * ((n : ℝ) * (((Cw + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1) *
          ((M + 1 : ℕ) : ℝ) ^ 2 * Real.exp (Real.log base * (M : ℝ)))) := hsum
    _ ≤ ((M + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (((Cw + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1) *
          ((M + 1 : ℕ) : ℝ) ^ 2 * Real.exp (Real.log base * (M : ℝ)))) := by gcongr
    _ = ((Cw + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1) * ((n + 1 : ℕ) : ℝ) *
          (((M + 1 : ℕ) : ℝ) ^ 3 * Real.exp (Real.log base * (M : ℝ))) := by ring
    _ ≤ _ := by gcongr

/-- Möbius cumulant `κ_f(S) = ∑_{T ⊆ S} (-1)^{|S| - |T|} f(T)` on finite vertex subsets. -/
@[expose] def mobiusCumulant {V : Type*} (f : Finset V → ℚ) (S : Finset V) : ℚ :=
  ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * f T

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ U ∈ D.powerset, (-1 : ℚ) ^ U.card = if D = ∅ then 1 else 0 := by
  have h := (Finset.prod_one_add (f := fun _ : α ↦ (-1 : ℚ)) D).symm
  simp only [Finset.prod_const, add_neg_cancel] at h
  rw [h]; by_cases hD : D = ∅ <;> simp [hD, Finset.card_eq_zero]

private lemma sum_powerset_neg_one_sub {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ U ∈ D.powerset, (-1 : ℚ) ^ (D.card - U.card) = if D = ∅ then 1 else 0 := by
  rw [← sum_powerset_neg_one_pow D]
  refine Finset.sum_bij (fun U _ ↦ D \ U)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun U₁ hU₁ U₂ hU₂ h ↦ by
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₂), h])
    (fun V hV ↦ ⟨D \ V, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hV)⟩)
    (fun U hU ↦ by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hU)])

private lemma sum_mobiusCumulant {V : Type*} (f : Finset V → ℚ) (W : Finset V) :
    ∑ S ∈ W.powerset, mobiusCumulant f S = f W := by
  classical
  unfold mobiusCumulant
  have hswap : ∑ S ∈ W.powerset, ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * f T =
      ∑ T ∈ W.powerset, f T *
        ∑ S ∈ W.powerset.filter (fun S ↦ T ⊆ S), (-1 : ℚ) ^ (S.card - T.card) := by
    trans ∑ S ∈ W.powerset, ∑ T ∈ W.powerset,
        if T ⊆ S then (-1 : ℚ) ^ (S.card - T.card) * f T else 0
    · refine Finset.sum_congr rfl fun S hS ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr (by
          ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ ↦ by
        rw [← Finset.sum_filter, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hswap]
  have hinner : ∀ T ∈ W.powerset,
      ∑ S ∈ W.powerset.filter (fun S ↦ T ⊆ S), (-1 : ℚ) ^ (S.card - T.card) =
        if T = W then 1 else 0 := fun T hT ↦ by
    have hTW := Finset.mem_powerset.mp hT
    have hbij : ∑ S ∈ W.powerset.filter (fun S ↦ T ⊆ S), (-1 : ℚ) ^ (S.card - T.card) =
        ∑ U ∈ (W \ T).powerset, (-1 : ℚ) ^ U.card :=
      Finset.sum_bij (fun S _ ↦ S \ T)
        (fun S hS ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) le_rfl))
        (fun S₁ hS₁ S₂ hS₂ h ↦ by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, h])
        (fun U hU ↦ ⟨U ∪ T, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset
              ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset) hTW),
              Finset.subset_union_right⟩,
          Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left
            (Finset.mem_powerset.mp hU) Finset.sdiff_disjoint)⟩)
        (fun S hS ↦ by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hS).2])
    rw [hbij, sum_powerset_neg_one_pow]
    have : W \ T = ∅ ↔ T = W := by
      rw [Finset.sdiff_eq_empty_iff_subset]; exact ⟨hTW.antisymm, fun h ↦ h ▸ le_rfl⟩
    simp [this]
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [hinner T hT]]; simp

private lemma mobiusCumulant_eq_zero_of_not_connected {n : ℕ} (G : SimpleGraph (Fin n))
    {f : Finset (Fin n) → ℚ}
    (hf_disj : ∀ A B : Finset (Fin n), Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) →
      f (A ∪ B) = f A + f B)
    {S : Finset (Fin n)} (hSne : S.Nonempty) (hnc : ¬(G.induce (S : Set (Fin n))).Connected) :
    mobiusCumulant f S = 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ := hSne; set H := G.induce (S : Set (Fin n))
  set A : Finset (Fin n) := S.filter fun x ↦
    if hx : x ∈ S then H.Reachable ⟨a₀, ha₀⟩ ⟨x, hx⟩ else False
  set B : Finset (Fin n) := S \ A
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hAne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
    ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, by simp [ha₀]⟩⟩
  have hBne : B ≠ ∅ := fun hB ↦ by
    have hSA : S ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hB
    have hreach : ∀ x : ↥(S : Set (Fin n)), H.Reachable ⟨a₀, ha₀⟩ x := fun x ↦ by
      simpa [x.2] using (Finset.mem_filter.mp (hSA x.2)).2
    exact hnc
      { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨⟨a₀, ha₀⟩⟩ }
  have hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b := fun a ha b hb hadj ↦ by
    have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_sdiff.mp hb
    have hrb : H.Reachable ⟨a₀, ha₀⟩ ⟨b, hb'.1⟩ :=
      (by simpa [ha'.1] using ha'.2 : H.Reachable ⟨a₀, ha₀⟩ ⟨a, ha'.1⟩).trans
        (SimpleGraph.Adj.reachable (show H.Adj ⟨a, ha'.1⟩ ⟨b, hb'.1⟩ from hadj))
    exact hb'.2 (Finset.mem_filter.mpr ⟨hb'.1, by simp [hb'.1, hrb]⟩)
  have hAB : A ∪ B = S := Finset.union_sdiff_of_subset hAS
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hScard : S.card = A.card + B.card := by rw [← hAB, Finset.card_union_of_disjoint hdisj]
  unfold mobiusCumulant
  have hbij : ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * f T =
      ∑ p ∈ A.powerset ×ˢ B.powerset,
        (-1 : ℚ) ^ (A.card - p.1.card) * (-1 : ℚ) ^ (B.card - p.2.card) * (f p.1 + f p.2) :=
    Finset.sum_bij (fun T _ ↦ (T ∩ A, T ∩ B))
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
      (fun T₁ hT₁ T₂ hT₂ h ↦ by
        have h1 : T₁ = (T₁ ∩ A) ∪ (T₁ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, hAB,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT₁)]
        have h2 : T₂ = (T₂ ∩ A) ∪ (T₂ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, hAB,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT₂)]
        rw [h1, h2, (Prod.mk.inj h).1, (Prod.mk.inj h).2])
      (fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have h1 := Finset.mem_powerset.mp hp1; have h2 := Finset.mem_powerset.mp hp2
        refine ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (hAB ▸ Finset.union_subset_union h1 h2), ?_⟩
        ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
        · exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim id fun h' ↦
              (Finset.disjoint_left.mp hdisj hxA (h2 h')).elim, fun hx ↦ ⟨Or.inl hx, h1 hx⟩⟩
        · exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim (fun h' ↦
              (Finset.disjoint_left.mp hdisj (h1 h') hxB).elim) id, fun hx ↦ ⟨Or.inr hx, h2 hx⟩⟩)
      (fun T hT ↦ by
        have h1 : T = (T ∩ A) ∪ (T ∩ B) := by
          rw [← Finset.inter_union_distrib_left, hAB,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)]
        have hdT : Disjoint (T ∩ A) (T ∩ B) :=
          hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hTcard : T.card = (T ∩ A).card + (T ∩ B).card := by
          conv_lhs => rw [h1]; exact Finset.card_union_of_disjoint hdT
        have hleA : (T ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
        have hleB : (T ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
        have hf_eq : f T = f (T ∩ A) + f (T ∩ B) := by
          conv_lhs => rw [h1]
          exact hf_disj _ _ hdT fun a ha b hb ↦
            hno_edge a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
        rw [hf_eq, hScard, hTcard, show A.card + B.card - ((T ∩ A).card + (T ∩ B).card) =
          (A.card - (T ∩ A).card) + (B.card - (T ∩ B).card) by omega, pow_add])
  rw [hbij, Finset.sum_product]; simp only [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ T₁ ∈ A.powerset, ∑ T₂ ∈ B.powerset,
      (-1 : ℚ) ^ (A.card - T₁.card) * (-1 : ℚ) ^ (B.card - T₂.card) * f T₁) = 0 := by
    have : ∀ T₁ ∈ A.powerset, ∑ T₂ ∈ B.powerset,
        (-1 : ℚ) ^ (A.card - T₁.card) * (-1 : ℚ) ^ (B.card - T₂.card) * f T₁ =
        ((-1 : ℚ) ^ (A.card - T₁.card) * f T₁) * ∑ T₂ ∈ B.powerset,
          (-1 : ℚ) ^ (B.card - T₂.card) :=
      fun _ _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl this, sum_powerset_neg_one_sub B]; simp [hBne]
  have h2 : (∑ T₁ ∈ A.powerset, ∑ T₂ ∈ B.powerset,
      (-1 : ℚ) ^ (A.card - T₁.card) * (-1 : ℚ) ^ (B.card - T₂.card) * f T₂) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ T₂ ∈ B.powerset, ∑ T₁ ∈ A.powerset,
        (-1 : ℚ) ^ (A.card - T₁.card) * (-1 : ℚ) ^ (B.card - T₂.card) * f T₂ =
        ((-1 : ℚ) ^ (B.card - T₂.card) * f T₂) * ∑ T₁ ∈ A.powerset,
          (-1 : ℚ) ^ (A.card - T₁.card) :=
      fun _ _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl this, sum_powerset_neg_one_sub A]; simp [hAne]
  rw [h1, h2, add_zero]

private lemma f_univ_eq_sum_rooted_connected {n M : ℕ} (G : SimpleGraph (Fin n))
    {f : Finset (Fin n) → ℚ} (hf0 : f ∅ = 0)
    (hf_disj : ∀ A B : Finset (Fin n), Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) →
      f (A ∪ B) = f A + f B)
    (hf_van : ∀ S : Finset (Fin n), M < S.card → mobiusCumulant f S = 0) :
    f Finset.univ =
      ∑ s ∈ Finset.Icc 1 M, ∑ v : Fin n,
        ∑ S ∈ (PaperLib.SimpleGraph.sizedRootedConnectedSets G v s).filter
          (fun S ↦ ∀ u ∈ S, v ≤ u), mobiusCumulant f S := by
  classical
  rw [← sum_mobiusCumulant f Finset.univ]
  set C : Finset (Finset (Fin n)) := Finset.univ.powerset.filter
    fun S ↦ 1 ≤ S.card ∧ S.card ≤ M ∧ (G.induce (S : Set (Fin n))).Connected
  have hdrop : ∑ S ∈ Finset.univ.powerset, mobiusCumulant f S = ∑ S ∈ C, mobiusCumulant f S := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot ↦ ?_
    simp only [C, Finset.mem_filter, hS, true_and, not_and] at hnot
    by_cases h0 : S.card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp [mobiusCumulant, hf0]
    · by_cases hM : M < S.card
      · exact hf_van S hM
      · exact mobiusCumulant_eq_zero_of_not_connected G hf_disj
          (Finset.card_pos.mp (by omega)) (hnot (by omega) (by omega))
  rw [hdrop]; symm
  trans ∑ x ∈ (Finset.Icc 1 M).sigma (fun s ↦ (Finset.univ : Finset (Fin n)).sigma fun v ↦
      (PaperLib.SimpleGraph.sizedRootedConnectedSets G v s).filter (fun S ↦ ∀ u ∈ S, v ≤ u)),
      mobiusCumulant f x.2.2
  · simp [Finset.sum_sigma]
  · refine Finset.sum_bij (fun x _ ↦ x.2.2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, true_and, Finset.mem_filter,
        PaperLib.SimpleGraph.mem_sizedRootedConnectedSets] at hx
      simp only [C, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ⟨by omega, by omega, hx.2.1.2.2⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, true_and, Finset.mem_filter,
        PaperLib.SimpleGraph.mem_sizedRootedConnectedSets] at hx₁ hx₂
      have hs : x₁.1 = x₂.1 := by rw [← hx₁.2.1.2.1, ← hx₂.2.1.2.1, heq]
      have hv : x₁.2.1 = x₂.2.1 :=
        le_antisymm (hx₁.2.2 _ (heq ▸ hx₂.2.1.1)) (hx₂.2.2 _ (heq.symm ▸ hx₁.2.1.1))
      cases x₁ with | mk s₁ p₁ => cases p₁ with | mk v₁ S₁ =>
        cases x₂ with | mk s₂ p₂ => cases p₂ with | mk v₂ S₂ =>
          simp only at hs hv heq; subst hs hv heq; rfl
    · simp only [C, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨⟨S.card, S.min' hne, S⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_univ, true_and, Finset.mem_filter,
        PaperLib.SimpleGraph.mem_sizedRootedConnectedSets]
      exact ⟨⟨hS.1, hS.2.1⟩, ⟨Finset.min'_mem S hne, hS.2.2⟩,
        fun u hu ↦ Finset.min'_le S u hu⟩

private lemma mobiusCumulant_logSeries_vanish {n m k c : ℕ} {ι : Type*} [Fintype ι]
    (P : Finset (Fin n) → ℚ[X]) (hP0 : ∀ T, (P T).coeff 0 = 1)
    (supp : ι → Finset (Fin n)) (deg : ι → ℕ) (w : ι → ℚ)
    (hcard : ∀ i, (supp i).card ≤ c * deg i)
    (hexp : ∀ T, P T - 1 = ∑ i : ι,
      if supp i ⊆ T then Polynomial.C (w i) * Polynomial.X ^ deg i else 0)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {S : Finset (Fin n)} (hS : c * m < S.card) :
    mobiusCumulant (fun T ↦ logSeriesCoeff (P T) k) S = 0 := by
  classical
  unfold mobiusCumulant
  have hmerc : ∀ T, logSeriesCoeff (P T) k =
      ∑ r ∈ Finset.Icc 1 m, ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * ((P T - 1) ^ r).coeff k := fun T ↦ by
    rw [logSeriesCoeff_eq_mercator (hP0 T) hk1 hkm, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Polynomial.coeff_C_mul]
  simp_rw [hmerc, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hpow : ∀ T : Finset (Fin n), ((P T - 1) ^ r).coeff k =
      ∑ tup : Fin r → ι, if (∀ j, supp (tup j) ⊆ T) ∧ (∑ j, deg (tup j)) = k then
        ∏ j, w (tup j) else 0 := fun T ↦ by
    rw [hexp T, Fintype.sum_pow, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun tup _ ↦ ?_
    by_cases hsub : ∀ j, supp (tup j) ⊆ T
    · have h1 : (∏ j : Fin r,
          if supp (tup j) ⊆ T then Polynomial.C (w (tup j)) * Polynomial.X ^ deg (tup j) else 0) =
          ∏ j : Fin r, (Polynomial.C (w (tup j)) * Polynomial.X ^ deg (tup j)) :=
        Finset.prod_congr rfl fun j _ ↦ by simp [hsub j]
      have hprod : (∏ j : Fin r,
          if supp (tup j) ⊆ T then Polynomial.C (w (tup j)) * Polynomial.X ^ deg (tup j) else 0) =
          Polynomial.C (∏ j, w (tup j)) * Polynomial.X ^ (∑ j, deg (tup j)) := by
        rw [h1, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk_eq : k = ∑ j, deg (tup j) <;> simp [hsub, hk_eq, eq_comm]
    · push Not at hsub; obtain ⟨j₀, hj₀⟩ := hsub
      have h0 : (∏ j : Fin r, if supp (tup j) ⊆ T then
          Polynomial.C (w (tup j)) * Polynomial.X ^ deg (tup j) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [h0, Polynomial.coeff_zero]; simp [show ¬((∀ j, supp (tup j) ⊆ T) ∧ _) from
        fun h ↦ hj₀ (h.1 j₀)]
  have hswap : ∑ T ∈ S.powerset,
      (-1 : ℚ) ^ (S.card - T.card) * (((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * ((P T - 1) ^ r).coeff k) =
      ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * ∑ tup : Fin r → ι,
        (if ∑ j, deg (tup j) = k then ∏ j, w (tup j) else 0) *
          ∑ T ∈ S.powerset.filter (fun T ↦ ∀ j, supp (tup j) ⊆ T),
            (-1 : ℚ) ^ (S.card - T.card) := by
    calc
      _ = ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * ∑ T ∈ S.powerset, ∑ tup : Fin r → ι,
            (-1 : ℚ) ^ (S.card - T.card) *
              (if (∀ j, supp (tup j) ⊆ T) ∧ (∑ j, deg (tup j)) = k then ∏ j, w (tup j) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [hpow T, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * ∑ tup : Fin r → ι, ∑ T ∈ S.powerset,
            (-1 : ℚ) ^ (S.card - T.card) *
              (if (∀ j, supp (tup j) ⊆ T) ∧ (∑ j, deg (tup j)) = k then ∏ j, w (tup j) else 0) := by
          rw [Finset.sum_comm]
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl fun tup _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases hsub : ∀ j, supp (tup j) ⊆ T <;>
            by_cases hk_eq : ∑ j, deg (tup j) = k <;> simp [hsub, hk_eq, mul_comm]
  rw [hswap, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun tup _ ↦ ?_
  by_cases hk_eq : ∑ j, deg (tup j) = k
  · simp only [hk_eq, ↓reduceIte, mul_eq_zero]; right
    set U : Finset (Fin n) := Finset.univ.biUnion fun j : Fin r ↦ supp (tup j)
    have hU_sub : ∀ T : Finset (Fin n), (∀ j, supp (tup j) ⊆ T) ↔ U ⊆ T := fun T ↦ by simp [U]
    by_cases hUS : U ⊆ S
    · have hU_card : U.card ≤ c * k := by
        calc
          U.card ≤ ∑ j : Fin r, (supp (tup j)).card := Finset.card_biUnion_le
          _ ≤ ∑ j : Fin r, c * deg (tup j) := Finset.sum_le_sum fun j _ ↦ hcard (tup j)
          _ = c * k := by rw [← Finset.mul_sum, hk_eq]
      have hSU_ne : S \ U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUS]
        have := (hU_card.trans (Nat.mul_le_mul_left c hkm)).trans_lt hS; omega))
      have hbij : ∑ T ∈ S.powerset.filter (fun T ↦ ∀ j, supp (tup j) ⊆ T),
            (-1 : ℚ) ^ (S.card - T.card) =
          ∑ D ∈ (S \ U).powerset, (-1 : ℚ) ^ ((S \ U).card - D.card) :=
        Finset.sum_bij (fun T _ ↦ T \ U)
          (fun T hT ↦ Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) le_rfl))
          (fun T₁ hT₁ T₂ hT₂ h ↦ by
            rw [← Finset.sdiff_union_of_subset ((hU_sub T₁).mp (Finset.mem_filter.mp hT₁).2),
              ← Finset.sdiff_union_of_subset ((hU_sub T₂).mp (Finset.mem_filter.mp hT₂).2), h])
          (fun D hD ↦ ⟨D ∪ U, Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.union_subset
                ((Finset.mem_powerset.mp hD).trans Finset.sdiff_subset) hUS),
                (hU_sub _).mpr Finset.subset_union_right⟩,
            Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left
              (Finset.mem_powerset.mp hD) Finset.sdiff_disjoint)⟩)
          (fun T hT ↦ by
            have h1 := (hU_sub T).mp (Finset.mem_filter.mp hT).2
            have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUS,
              Finset.card_sdiff, Finset.inter_eq_left.mpr h1]
            have := Finset.card_le_card h1; have := Finset.card_le_card h2
            congr 1; omega)
      rw [hbij, sum_powerset_neg_one_sub]; simp [hSU_ne]
    · have hemp : S.powerset.filter (fun T ↦ ∀ j, supp (tup j) ⊆ T) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun T hT ↦ hUS
          (((hU_sub T).mp (Finset.mem_filter.mp hT).2).trans
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))
      rw [hemp, Finset.sum_empty]
  · simp [hk_eq]


/-- Computable coefficient sequence of `Z_{G[T],fug}(X)` for a vertex subset `T`. -/
@[expose] def hcSubCoeffs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (k : ℕ) : ℚ :=
  ((T.powerset.filter fun I ↦ (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) ∧ I.card = k).card : ℚ)

private noncomputable def hardcoreInducedPoly {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : ℚ[X] := by
  classical
  exact ∑ I ∈ G.indepFinsets.filter (· ⊆ T), Polynomial.X ^ I.card

private lemma hcSubCoeffs_eq_coeff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (k : ℕ) :
    hcSubCoeffs G T k = (hardcoreInducedPoly G T).coeff k := by
  classical
  simp only [hcSubCoeffs, hardcoreInducedPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  refine congrArg (fun s : Finset (Finset (Fin n)) ↦ (s.card : ℚ)) ?_
  ext I
  simp only [Finset.mem_filter, Finset.mem_powerset, SimpleGraph.mem_indepFinsets,
    SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe]
  exact ⟨fun ⟨hIT, hind, hcard⟩ ↦ ⟨⟨fun u hu v hv _ ↦ hind u hu v hv, hIT⟩, hcard.symm⟩,
    fun ⟨⟨hind, hIT⟩, hcard⟩ ↦ ⟨hIT, fun u hu v hv ↦ by
      by_cases huv : u = v
      · subst huv; exact G.loopless.irrefl u
      · exact hind hu hv huv, hcard.symm⟩⟩

private lemma hardcoreInducedPoly_coeff_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : (hardcoreInducedPoly G T).coeff 0 = 1 := by
  classical
  simp only [hardcoreInducedPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have hmem : (∅ : Finset (Fin n)) ∈ G.indepFinsets.filter (· ⊆ T) := by
    simp [SimpleGraph.mem_indepFinsets]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro I _ hIne; simp [show 0 ≠ I.card from Ne.symm (Finset.card_eq_zero.not.mpr hIne)]
  · intro h; exact (h hmem).elim

private lemma hardcoreInducedPoly_union {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    hardcoreInducedPoly G (A ∪ B) = hardcoreInducedPoly G A * hardcoreInducedPoly G B := by
  classical
  simp only [hardcoreInducedPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun I _ ↦ (I ∩ A, I ∩ B)) (fun I hI ↦ ?_)
    (fun I₁ hI₁ I₂ hI₂ h ↦ by
      have h1 : I₁ = (I₁ ∩ A) ∪ (I₁ ∩ B) := by
        rw [← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr (Finset.mem_filter.mp hI₁).2]
      have h2 : I₂ = (I₂ ∩ A) ∪ (I₂ ∩ B) := by
        rw [← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr (Finset.mem_filter.mp hI₂).2]
      rw [h1, h2, (Prod.mk.inj h).1, (Prod.mk.inj h).2])
    (fun p hp ↦ ?_) (fun I hI ↦ by
      have h1 : I = (I ∩ A) ∪ (I ∩ B) := by
        rw [← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr (Finset.mem_filter.mp hI).2]
      have hd : Disjoint (I ∩ A) (I ∩ B) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← pow_add, ← Finset.card_union_of_disjoint hd, ← h1])
  · obtain ⟨hIind, _⟩ := Finset.mem_filter.mp hI
    rw [SimpleGraph.mem_indepFinsets] at hIind
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨by
          rw [SimpleGraph.mem_indepFinsets]
          exact hIind.mono (Finset.coe_subset.mpr Finset.inter_subset_left),
        Finset.inter_subset_right⟩,
       Finset.mem_filter.mpr ⟨by
          rw [SimpleGraph.mem_indepFinsets]
          exact hIind.mono (Finset.coe_subset.mpr Finset.inter_subset_left),
        Finset.inter_subset_right⟩⟩
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1ind, h1A⟩ := Finset.mem_filter.mp hp1
    obtain ⟨h2ind, h2B⟩ := Finset.mem_filter.mp hp2
    rw [SimpleGraph.mem_indepFinsets] at h1ind h2ind
    refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨by
      rw [SimpleGraph.mem_indepFinsets]; intro u hu v hv huv
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
      · exact h1ind hu1 hv1 huv
      · exact hno u (h1A hu1) v (h2B hv2)
      · exact fun hadj ↦ hno v (h1A hv1) u (h2B hu2) hadj.symm
      · exact h2ind hu2 hv2 huv, Finset.union_subset_union h1A h2B⟩, ?_⟩
    ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
    · exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim id fun h2 ↦
          (Finset.disjoint_left.mp hdisj hxA (h2B h2)).elim, fun hx ↦ ⟨Or.inl hx, h1A hx⟩⟩
    · exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim (fun h1 ↦
          (Finset.disjoint_left.mp hdisj (h1A h1) hxB).elim) id, fun hx ↦ ⟨Or.inr hx, h2B hx⟩⟩

/-- Deterministic Patel–Regts connected-subgraph cumulant algorithm computing the degree-`m`
Taylor coefficients of `log Z_{G,fug}(X)` at `0`. -/
@[expose] def patelRegtsHardcoreFugAlg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d m : ℕ) : Costed (ℕ → ℚ) :=
  let val : ℕ → ℚ := fun k ↦
    if k = 0 then 0
    else if k ≤ m then
      ∑ s ∈ Finset.Icc 1 m, ∑ v : Fin n,
        ∑ S ∈ (enumRootedConn G d v s).val.filter (fun S ↦ ∀ u ∈ S, v ≤ u),
          mobiusCumulant (fun T ↦ logSeriesCoeffFrom (hcSubCoeffs G T) k) S
    else 0
  let steps : ℕ :=
    ∑ s ∈ Finset.Icc 1 m, ∑ v : Fin n,
      ((enumRootedConn G d v s).steps +
        (enumRootedConn G d v s).val.card *
          (2 ^ s * (2 ^ s * (s * s + 1) + (m + 1) * (m + 1)) + 1))
  ⟨val, steps⟩

/-- Deterministic Patel–Regts algorithm computing the exact degree-`m` rational Taylor coefficients
of `log((1 - 2X)^(d * n) Z_G(X))` at `0` in `O_d(n * exp(C_d * m))` steps. -/
@[expose] def patelRegtsHardcoreAlg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d m : ℕ) : Costed (ℕ → ℚ) :=
  let fug := patelRegtsHardcoreFugAlg G d m
  let qCoeff : ℕ → ℚ := fun j ↦ (-2 : ℚ) ^ j * (d.choose j : ℚ)
  let qInv := truncSeriesInv m qCoeff
  let rCoeff : ℕ → ℚ := fun j ↦
    if j = 0 then 0 else (-1 : ℚ) ^ (j - 1) * ((d - 1).choose (j - 1) : ℚ)
  let lSer := truncPolyMul m rCoeff qInv.val
  let comp := truncSeriesComp m fug.val lSer.val
  let val : ℕ → ℚ := fun k ↦
    if k = 0 then 0
    else if k ≤ m then -((d * n : ℕ) : ℚ) * (2 : ℚ) ^ k / (k : ℚ) + comp.val k
    else 0
  ⟨val, fug.steps + qInv.steps + lSer.steps + comp.steps + (m + 1) * (d + 1) + 1⟩

private lemma patelRegtsHardcoreFugAlg_exact {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (patelRegtsHardcoreFugAlg G d m).val k = logSeriesCoeff (hardcoreFugacityPoly G) k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [patelRegtsHardcoreFugAlg, logSeriesCoeff, logSeriesCoeffFrom_zero]
  · have hk1 : 1 ≤ k := hk_pos; have hkn : k ≠ 0 := by omega
    simp only [patelRegtsHardcoreFugAlg, hkn, hk, ↓reduceIte]
    have hf_eq : ∀ T : Finset (Fin n),
        logSeriesCoeffFrom (hcSubCoeffs G T) k = logSeriesCoeff (hardcoreInducedPoly G T) k :=
      fun T ↦ logSeriesCoeffFrom_congr (fun j _ ↦ hcSubCoeffs_eq_coeff G T j)
    simp_rw [enumRootedConn_val, mobiusCumulant, hf_eq]
    rw [show hardcoreFugacityPoly G = hardcoreInducedPoly G Finset.univ by
      simp [hardcoreInducedPoly, hardcoreFugacityPoly]]
    symm
    refine f_univ_eq_sum_rooted_connected G (M := m)
      (f := fun T ↦ logSeriesCoeff (hardcoreInducedPoly G T) k) ?_ ?_ ?_
    · have h1 : hardcoreInducedPoly G ∅ = 1 := by
        have hf : G.indepFinsets.filter (· ⊆ (∅ : Finset (Fin n))) = {∅} := by
          ext I; simp only [Finset.mem_filter, Finset.subset_empty, Finset.mem_singleton,
            SimpleGraph.mem_indepFinsets]
          exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
        rw [hardcoreInducedPoly, hf]; simp
      rw [h1, logSeriesCoeff_one hk1]
    · intro A B hdisj hno
      rw [hardcoreInducedPoly_union G hdisj hno,
        logSeriesCoeff_mul (hardcoreInducedPoly_coeff_zero G A)
          (hardcoreInducedPoly_coeff_zero G B) k]
    · intro S hS
      let ι := {I : Finset (Fin n) // I ∈ G.indepFinsets ∧ I.Nonempty}
      refine mobiusCumulant_logSeries_vanish (ι := ι) (c := 1)
        (hardcoreInducedPoly G) (hardcoreInducedPoly_coeff_zero G)
        (fun i ↦ i.1) (fun i ↦ i.1.card) (fun _ ↦ 1) (fun _ ↦ by simp) (fun T ↦ ?_)
        hk1 hk (by simpa using hS)
      have hmem : (∅ : Finset (Fin n)) ∈ G.indepFinsets.filter (· ⊆ T) := by
        simp [SimpleGraph.mem_indepFinsets]
      rw [hardcoreInducedPoly, ← Finset.add_sum_erase _ _ hmem, Finset.card_empty, pow_zero,
        add_sub_cancel_left, ← Finset.sum_filter]
      refine Finset.sum_bij (fun I hI ↦ ⟨I, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hI)).1,
          Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI)⟩)
        (fun I hI ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hI)).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun i hi ↦ ⟨i.1, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp i.2.2,
          Finset.mem_filter.mpr ⟨i.2.1, (Finset.mem_filter.mp hi).2⟩⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ by simp)

private lemma hardcoreNormalizedPoly_coeff_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) : (hardcoreNormalizedPoly G d).coeff 0 = 1 := by
  classical
  rw [Polynomial.coeff_zero_eq_eval_zero, hardcoreNormalizedPoly]
  have hev : Polynomial.eval (0 : ℚ) (∑ I ∈ G.indepFinsets,
      (Polynomial.X * (1 - Polynomial.X) ^ (d - 1)) ^ I.card *
        (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ (d * (Fintype.card V - I.card))) =
      ∑ I ∈ G.indepFinsets, Polynomial.eval (0 : ℚ)
        ((Polynomial.X * (1 - Polynomial.X) ^ (d - 1)) ^ I.card *
          (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ (d * (Fintype.card V - I.card))) :=
    map_sum (Polynomial.evalRingHom (0 : ℚ)) _ _
  rw [hev]
  have hmem : (∅ : Finset V) ∈ G.indepFinsets := by simp [SimpleGraph.mem_indepFinsets]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro I _ hIne
    simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (Finset.card_eq_zero.not.mpr hIne)]
  · intro h; exact (h hmem).elim

private lemma patelRegtsHardcoreAlg_exact {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (patelRegtsHardcoreAlg G d m).val k = logSeriesCoeff (hardcoreNormalizedPoly G d) k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [patelRegtsHardcoreAlg, logSeriesCoeff, logSeriesCoeffFrom_zero]
  · have hk1 : 1 ≤ k := hk_pos; have hkn : k ≠ 0 := by omega
    set Q : ℚ[X] := (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ d
    set R : ℚ[X] := Polynomial.X * (1 - Polynomial.X) ^ (d - 1)
    have hQ_coeff : ∀ j, Q.coeff j = (-2 : ℚ) ^ j * (d.choose j : ℚ) := fun j ↦ by
      rw [show Q = (1 + Polynomial.C (-2 : ℚ) * Polynomial.X) ^ d by simp [Q, sub_eq_add_neg]]
      exact coeff_one_add_C_mul_X_pow (-2) d j
    have hR_coeff : ∀ j, R.coeff j =
        if j = 0 then 0 else (-1 : ℚ) ^ (j - 1) * ((d - 1).choose (j - 1) : ℚ) := fun j ↦ by
      cases j with
      | zero => simp [R]
      | succ j =>
        simp only [R, Polynomial.coeff_X_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [show (1 : ℚ[X]) - Polynomial.X = 1 + Polynomial.C (-1 : ℚ) * Polynomial.X by
          simp [sub_eq_add_neg]]
        exact coeff_one_add_C_mul_X_pow (-1) (d - 1) j
    have hQ0 : Q.coeff 0 = 1 := by rw [hQ_coeff 0]; simp
    set qInv := truncSeriesInv m (fun j ↦ Q.coeff j)
    set Qinv : ℚ[X] := ∑ j ∈ Finset.range (m + 1), Polynomial.C (qInv.val j) * Polynomial.X ^ j
    set lSer := truncPolyMul m (fun j ↦ R.coeff j) qInv.val
    set L : ℚ[X] := ∑ j ∈ Finset.range (m + 1), Polynomial.C (lSer.val j) * Polynomial.X ^ j
    have hL_coeff : ∀ j, L.coeff j = if j ≤ m then lSer.val j else 0 :=
      coeff_sum_range_C_mul_X_pow m lSer.val
    have hL0 : L.coeff 0 = 0 := by rw [hL_coeff 0]; simp [lSer, truncPolyMul, hR_coeff 0]
    have hL_sub : Polynomial.X ^ (m + 1) ∣ R * Qinv - L := by
      rw [Polynomial.X_pow_dvd_iff]; intro j hj
      have hjm : j ≤ m := by omega
      rw [Polynomial.coeff_sub, hL_coeff j, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ R.coeff a * Qinv.coeff b)]
      simp only [lSer, truncPolyMul, hjm, ↓reduceIte]
      have hq : ∀ i ∈ Finset.range (j + 1), Qinv.coeff (j - i) = qInv.val (j - i) := fun i _ ↦ by
        dsimp only [Qinv]; rw [coeff_sum_range_C_mul_X_pow]; simp [show j - i ≤ m by omega]
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hq i hi], sub_self]
    have hQL_sub_R : Polynomial.X ^ (m + 1) ∣ Q * L - R := by
      have hid : Q * L - R = R * (Q * Qinv - 1) - Q * (R * Qinv - L) := by ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right (truncSeriesInv_spec m Q hQ0) R)
        (dvd_mul_of_dvd_right hL_sub Q)
    have hdvd_hc : Polynomial.X ^ (m + 1) ∣
        Q ^ n * (hardcoreFugacityPoly G).comp L - hardcoreNormalizedPoly G d := by
      have hLHS : Q ^ n * (hardcoreFugacityPoly G).comp L =
          ∑ I ∈ G.indepFinsets, Q ^ n * L ^ I.card := by
        rw [hardcoreFugacityPoly, Polynomial.sum_comp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ ↦ by rw [Polynomial.pow_comp, Polynomial.X_comp]
      rw [hLHS, hardcoreNormalizedPoly, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun I _ ↦ ?_
      have hle : I.card ≤ n := by simpa using Finset.card_le_univ I
      have hpow_eq : (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^
          (d * (Fintype.card (Fin n) - I.card)) = Q ^ (n - I.card) := by simp [Q, pow_mul]
      have hQn : Q ^ n = Q ^ (n - I.card) * Q ^ I.card := by rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow_eq, hQn, show Q ^ (n - I.card) * Q ^ I.card * L ^ I.card -
          R ^ I.card * Q ^ (n - I.card) =
          Q ^ (n - I.card) * ((Q * L) ^ I.card - R ^ I.card) by rw [mul_pow]; ring]
      exact dvd_mul_of_dvd_right (hQL_sub_R.trans (sub_dvd_pow_sub_pow (Q * L) R I.card)) _
    have hlog_eq : logSeriesCoeff (hardcoreNormalizedPoly G d) k =
        logSeriesCoeff (Q ^ n * (hardcoreFugacityPoly G).comp L) k :=
      logSeriesCoeffFrom_congr fun j hj ↦ by
        have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd_hc) j (by omega)
        rw [Polynomial.coeff_sub, sub_eq_zero] at h0; exact h0.symm
    have hQn0 : (Q ^ n).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, hQ0, one_pow]
    have hF0 : (hardcoreFugacityPoly G).coeff 0 = 1 := by
      rw [show hardcoreFugacityPoly G = hardcoreInducedPoly G Finset.univ by
        simp [hardcoreInducedPoly, hardcoreFugacityPoly]]
      exact hardcoreInducedPoly_coeff_zero G Finset.univ
    have hFL0 : ((hardcoreFugacityPoly G).comp L).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        ← Polynomial.coeff_zero_eq_eval_zero, hL0, ← Polynomial.coeff_zero_eq_eval_zero, hF0]
    rw [hlog_eq, logSeriesCoeff_mul hQn0 hFL0 k,
      show Q ^ n = (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ (d * n) by simp [Q, pow_mul],
      logSeriesCoeff_one_sub_two_X_pow (d * n) k hk1, logSeriesCoeff_comp hF0 hL0 hk1 hk]
    have hcomp_s := (truncSeriesComp_spec m (patelRegtsHardcoreFugAlg G d m).val L).1 k hk
    have hLc_eq : (fun j ↦ L.coeff j) = (fun j ↦ lSer.val j) := funext fun j ↦ by
      rw [hL_coeff j]; by_cases hjm : j ≤ m <;> simp [lSer, truncPolyMul, hjm]
    rw [hLc_eq] at hcomp_s
    have hval : (patelRegtsHardcoreAlg G d m).val k =
        -((d * n : ℕ) : ℚ) * (2 : ℚ) ^ k / (k : ℚ) +
          (truncSeriesComp m (patelRegtsHardcoreFugAlg G d m).val lSer.val).val k := by
      simp only [patelRegtsHardcoreAlg, hkn, hk, ↓reduceIte]
      have hq : (fun j ↦ (-2 : ℚ) ^ j * (d.choose j : ℚ)) = fun j ↦ Q.coeff j :=
        funext fun j ↦ (hQ_coeff j).symm
      have hr : (fun j ↦ if j = 0 then (0 : ℚ) else
          (-1 : ℚ) ^ (j - 1) * ((d - 1).choose (j - 1) : ℚ)) = fun j ↦ R.coeff j :=
        funext fun j ↦ (hR_coeff j).symm
      simp only [hq, hr, qInv, lSer]
    rw [hval, hcomp_s]; congr 1
    refine congrArg (fun p : ℚ[X] ↦ p.coeff k) ?_
    rw [logSeriesPoly, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j hj ↦ by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        patelRegtsHardcoreFugAlg_exact G d m (Finset.mem_Icc.mp hj).2]


private lemma patelRegtsHardcoreAlg_steps (d : ℕ) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ u : Fin n, G.degree u ≤ d) → ∀ m : ℕ,
        ((patelRegtsHardcoreAlg G d m).steps : ℝ) ≤
          C₁ * ((n + 1 : ℕ) : ℝ) * Real.exp (C₃ * (m : ℝ)) := by
  set base : ℝ := 4 * Real.exp 1 * ((d + 1 : ℕ) : ℝ)
  have hbase_ge1 : (1 : ℝ) ≤ base :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])) (by exact_mod_cast Nat.succ_pos d)
  set C₁ : ℝ := (4 + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + ((d + 1 : ℕ) : ℝ) + 6
  set C₃ : ℝ := Real.log base + 3
  refine ⟨C₁, C₃, by positivity, by
    have := Real.log_nonneg hbase_ge1; linarith, fun n G _ hdeg m ↦ ?_⟩
  have hfug := sum_enum_steps_le G hdeg (M := m) (B := 4) (Cw := 4) (by norm_num) (by norm_num)
    (fun s ↦ 2 ^ s * (2 ^ s * (s * s + 1) + (m + 1) * (m + 1)) + 1) fun s hs ↦ by
      have hsm : (s : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hs).2
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h4eq : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (4 : ℝ) ^ s := by rw [← mul_pow]; norm_num
      have h2le4 : (2 : ℝ) ^ s ≤ (4 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
      have h1le4 : (1 : ℝ) ≤ (4 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      have hs2 : (s : ℝ) * (s : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      have hm2 : ((m : ℝ) + 1) * ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      push_cast; rw [hm2, mul_add, ← mul_assoc, h4eq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) s,
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s, sq_nonneg ((m + 1 : ℕ) : ℝ)]
  set lVal : ℕ → ℚ := (truncPolyMul m (fun j ↦ if j = 0 then (0 : ℚ) else
      (-1 : ℚ) ^ (j - 1) * ((d - 1).choose (j - 1) : ℚ))
      (truncSeriesInv m (fun j ↦ (-2 : ℚ) ^ j * (d.choose j : ℚ))).val).val
  have hcomp_s := truncSeriesComp_steps_le m (patelRegtsHardcoreFugAlg G d m).val lVal
  have hrest_n : (m + 1) * (m + 1) + (m + 1) * (m + 1) +
      (truncSeriesComp m (patelRegtsHardcoreFugAlg G d m).val lVal).steps +
      (m + 1) * (d + 1) + 1 ≤ (d + 6) * (m + 1) ^ 3 := by
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by decide) (m + 1)
    have h2 : (m + 1) * (m + 1) ≤ (m + 1) ^ 3 := by nlinarith
    have h3 : (m + 1) * (d + 1) ≤ (d + 1) * (m + 1) ^ 3 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left (d + 1) h1
    nlinarith
  have hm3 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ Real.exp (C₃ * (m : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) (nat_succ_le_exp m) 3).trans (by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by
        have := Real.log_nonneg hbase_ge1; dsimp only [C₃]; push_cast; nlinarith))
  have hrest : (((m + 1) * (m + 1) + (m + 1) * (m + 1) +
      (truncSeriesComp m (patelRegtsHardcoreFugAlg G d m).val lVal).steps +
      (m + 1) * (d + 1) + 1 : ℕ) : ℝ) ≤
      (((d + 1 : ℕ) : ℝ) + 5) * Real.exp (C₃ * (m : ℝ)) :=
    (by exact_mod_cast hrest_n : _ ≤ (((d + 1 : ℕ) : ℝ) + 5) * ((m + 1 : ℕ) : ℝ) ^ 3).trans
      (by gcongr)
  have hstep_eq : (patelRegtsHardcoreAlg G d m).steps =
      (patelRegtsHardcoreFugAlg G d m).steps + ((m + 1) * (m + 1) + (m + 1) * (m + 1) +
        (truncSeriesComp m (patelRegtsHardcoreFugAlg G d m).val lVal).steps +
        (m + 1) * (d + 1) + 1) := by
    simp only [patelRegtsHardcoreAlg, truncSeriesInv, truncPolyMul, lVal]; omega
  rw [hstep_eq, Nat.cast_add]
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hrest_n1 : (((d + 1 : ℕ) : ℝ) + 5) * Real.exp (C₃ * (m : ℝ)) ≤
      (((d + 1 : ℕ) : ℝ) + 5) * ((n + 1 : ℕ) : ℝ) * Real.exp (C₃ * (m : ℝ)) := by
    nlinarith [Real.exp_pos (C₃ * (m : ℝ))]
  dsimp only [patelRegtsHardcoreFugAlg, C₁, C₃, base] at hfug hrest hrest_n1 ⊢; linarith

/-- Computable coefficient sequence of `q^{-|T|} Z_{G[T],q}(1 - X)` for a vertex subset `T`. -/
@[expose] def pottsSubCoeffs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (T : Finset (Fin n)) (k : ℕ) : ℚ :=
  ((q : ℚ) ^ T.card)⁻¹ *
    ∑ σ : T → Fin q, (-1 : ℚ) ^ k *
      (((G.edgeFinset.filter fun e ↦
        (∀ u ∈ e, u ∈ T) ∧ edgeMonoOnSub σ e = true).card).choose k : ℚ)

private noncomputable def pottsInducedPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (T : Finset (Fin n)) : ℚ[X] :=
  Polynomial.C (((q : ℚ) ^ T.card)⁻¹) *
    ∑ σ : T → Fin q,
      (1 - Polynomial.X) ^
        (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ T) ∧ edgeMonoOnSub σ e = true).card

private def fnUnionEquiv {α β : Type*} [DecidableEq α] {X Y : Finset α} (h : Disjoint X Y) :
    ((X ∪ Y : Finset α) → β) ≃ (X → β) × (Y → β) where
  toFun σ := (fun x ↦ σ ⟨x.1, Finset.mem_union_left Y x.2⟩,
              fun y ↦ σ ⟨y.1, Finset.mem_union_right X y.2⟩)
  invFun p z := if hz : z.1 ∈ X then p.1 ⟨z.1, hz⟩
    else p.2 ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
  left_inv σ := funext fun z ↦ by by_cases hz : z.1 ∈ X <;> simp [hz]
  right_inv p := Prod.ext (funext fun x ↦ by simp [x.2])
    (funext fun y ↦ by simp [Finset.disjoint_right.mp h y.2])

private lemma pottsSubCoeffs_eq_coeff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    pottsSubCoeffs G q T k = (pottsInducedPoly G q T).coeff k := by
  simp only [pottsSubCoeffs, pottsInducedPoly, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show (1 : ℚ[X]) - Polynomial.X = 1 + Polynomial.C (-1 : ℚ) * Polynomial.X by
    simp [sub_eq_add_neg]]
  exact (coeff_one_add_C_mul_X_pow (-1) _ k).symm

private lemma pottsInducedPoly_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) : pottsInducedPoly G q Finset.univ = pottsNormalizedPoly G q := by
  classical
  simp only [pottsInducedPoly, pottsNormalizedPoly, Finset.card_univ]
  refine congrArg (Polynomial.C (((q : ℚ) ^ Fintype.card (Fin n))⁻¹) * ·) ?_
  let eEquiv : ({x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} → Fin q) ≃ (Fin n → Fin q) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl _)
  convert Fintype.sum_equiv eEquiv
    (fun σ ↦ ((1 : ℚ[X]) - Polynomial.X) ^
      (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ (Finset.univ : Finset (Fin n))) ∧
        edgeMonoOnSub σ e = true).card)
    (fun σ ↦ ((1 : ℚ[X]) - Polynomial.X) ^ monoEdgeCountOn G Finset.univ σ) fun σ ↦ ?_
  congr 1; unfold monoEdgeCountOn; congr 1; ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_univ, implies_true,
    true_and, and_true]
  refine and_congr_right fun _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp [edgeMonoOnSub, isMonoEdge, eEquiv]

private lemma pottsInducedPoly_coeff_zero {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T : Finset (Fin n)) : (pottsInducedPoly G q T).coeff 0 = 1 := by
  rw [← pottsSubCoeffs_eq_coeff]
  simp only [pottsSubCoeffs, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))


private lemma pottsInducedPoly_union {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    pottsInducedPoly G q (A ∪ B) = pottsInducedPoly G q A * pottsInducedPoly G q B := by
  classical
  simp only [pottsInducedPoly]
  rw [Finset.card_union_of_disjoint hdisj, pow_add, mul_inv, map_mul]
  have hsum : ∑ σ : (A ∪ B : Finset (Fin n)) → Fin q,
        ((1 : ℚ[X]) - Polynomial.X) ^
          (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ A ∪ B) ∧ edgeMonoOnSub σ e = true).card =
      (∑ σ₁ : A → Fin q, ((1 : ℚ[X]) - Polynomial.X) ^
          (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ A) ∧ edgeMonoOnSub σ₁ e = true).card) *
      (∑ σ₂ : B → Fin q, ((1 : ℚ[X]) - Polynomial.X) ^
          (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ B) ∧ edgeMonoOnSub σ₂ e = true).card) := by
    rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (fnUnionEquiv hdisj) _ _ fun σ ↦ ?_
    rw [← pow_add]; congr 1
    set EA := G.edgeFinset.filter fun e ↦
      (∀ u ∈ e, u ∈ A) ∧ edgeMonoOnSub (fnUnionEquiv hdisj σ).1 e = true
    set EB := G.edgeFinset.filter fun e ↦
      (∀ u ∈ e, u ∈ B) ∧ edgeMonoOnSub (fnUnionEquiv hdisj σ).2 e = true
    have hEd : Disjoint EA EB := Finset.disjoint_left.mpr fun e heA heB ↦ by
      induction e using Sym2.ind with | _ u v =>
        exact Finset.disjoint_left.mp hdisj
          ((Finset.mem_filter.mp heA).2.1 u (Sym2.mem_mk_left u v))
          ((Finset.mem_filter.mp heB).2.1 u (Sym2.mem_mk_left u v))
    rw [← Finset.card_union_of_disjoint hEd]; congr 1; ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨hadj, hsub, hmono⟩
        rcases hsub u (Sym2.mem_mk_left u v) with huA | huB <;>
          rcases hsub v (Sym2.mem_mk_right u v) with hvA | hvB
        · left
          refine ⟨hadj, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption, ?_⟩
          rw [edgeMonoOnSub_mk _ huA hvA]
          rw [edgeMonoOnSub_mk _ (Finset.mem_union_left B huA)
            (Finset.mem_union_left B hvA)] at hmono
          exact hmono
        · exact (hno u huA v hvB hadj).elim
        · exact (hno v hvA u huB hadj.symm).elim
        · right
          refine ⟨hadj, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption, ?_⟩
          rw [edgeMonoOnSub_mk _ huB hvB]
          rw [edgeMonoOnSub_mk _ (Finset.mem_union_right A huB)
            (Finset.mem_union_right A hvB)] at hmono
          exact hmono
      · rintro (⟨hadj, hsub, hmono⟩ | ⟨hadj, hsub, hmono⟩)
        · have huA := hsub u (Sym2.mem_mk_left u v); have hvA := hsub v (Sym2.mem_mk_right u v)
          refine ⟨hadj, fun x hx ↦ Or.inl (hsub x hx), ?_⟩
          rw [edgeMonoOnSub_mk _ (Finset.mem_union_left B huA) (Finset.mem_union_left B hvA)]
          rw [edgeMonoOnSub_mk _ huA hvA] at hmono
          exact hmono
        · have huB := hsub u (Sym2.mem_mk_left u v); have hvB := hsub v (Sym2.mem_mk_right u v)
          refine ⟨hadj, fun x hx ↦ Or.inr (hsub x hx), ?_⟩
          rw [edgeMonoOnSub_mk _ (Finset.mem_union_right A huB) (Finset.mem_union_right A hvB)]
          rw [edgeMonoOnSub_mk _ huB hvB] at hmono
          exact hmono
  rw [hsum]; ring

private noncomputable def edgeVerts {n : ℕ} (A : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  A.biUnion Sym2.toFinset

private lemma card_edgeVerts_le {n : ℕ} (A : Finset (Sym2 (Fin n))) :
    (edgeVerts A).card ≤ 2 * A.card := by
  calc
    (edgeVerts A).card ≤ ∑ e ∈ A, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ A, 2 := Finset.sum_le_sum fun e _ ↦ by
        induction e using Sym2.ind with | _ u v =>
          simpa [Sym2.toFinset_mk_eq] using Finset.card_insert_le u {v}
    _ = 2 * A.card := by simp [mul_comm]

private noncomputable def fkWeight {n : ℕ} (q : ℕ) (A : Finset (Sym2 (Fin n))) : ℚ := by
  classical
  exact (-1 : ℚ) ^ A.card * ((q : ℚ) ^ (edgeVerts A).card)⁻¹ *
    ((Finset.univ.filter fun σ : edgeVerts A → Fin q ↦ ∀ e ∈ A, edgeMonoOnSub σ e = true).card : ℚ)

private lemma pottsInducedPoly_fk_expansion {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T : Finset (Fin n)) :
    pottsInducedPoly G q T - 1 =
      ∑ A : {A : Finset (Sym2 (Fin n)) // A ⊆ G.edgeFinset ∧ A.Nonempty},
        if edgeVerts A.1 ⊆ T then
          Polynomial.C (fkWeight q A.1) * Polynomial.X ^ A.1.card else 0 := by
  classical
  set E_T : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ T
  have hmem_ET : ∀ A : Finset (Sym2 (Fin n)), A ⊆ E_T ↔ A ⊆ G.edgeFinset ∧ edgeVerts A ⊆ T := by
    intro A; simp only [E_T, edgeVerts, Finset.subset_iff, Finset.mem_filter, Finset.mem_biUnion,
      Sym2.mem_toFinset]
    exact ⟨fun h ↦ ⟨fun e he ↦ (h he).1, fun u ⟨e, he, hue⟩ ↦ (h he).2 u hue⟩,
      fun ⟨h1, h2⟩ e he ↦ ⟨h1 he, fun u hue ↦ h2 ⟨e, he, hue⟩⟩⟩
  have hterm : ∀ σ : T → Fin q,
      (1 - Polynomial.X) ^
          (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ T) ∧ edgeMonoOnSub σ e = true).card =
        ∑ A ∈ E_T.powerset,
          if ∀ e ∈ A, edgeMonoOnSub σ e = true then
            Polynomial.C ((-1 : ℚ) ^ A.card) * Polynomial.X ^ A.card else 0 := fun σ ↦ by
    have hfilt : (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ T) ∧ edgeMonoOnSub σ e = true) =
        E_T.filter fun e ↦ edgeMonoOnSub σ e = true := by ext e; simp [E_T, and_assoc]
    rw [hfilt]
    have hprod : (1 - Polynomial.X) ^ (E_T.filter fun e ↦ edgeMonoOnSub σ e = true).card =
        ∏ e ∈ E_T, (1 + if edgeMonoOnSub σ e = true then -Polynomial.X else (0 : ℚ[X])) := by
      rw [← Finset.prod_filter_mul_prod_filter_not E_T (fun e ↦ edgeMonoOnSub σ e = true)]
      have h1 : ∏ e ∈ E_T.filter (fun e ↦ edgeMonoOnSub σ e = true),
          (1 + if edgeMonoOnSub σ e = true then -Polynomial.X else (0 : ℚ[X])) =
          (1 - Polynomial.X) ^ (E_T.filter fun e ↦ edgeMonoOnSub σ e = true).card :=
        Finset.prod_eq_pow_card fun e he ↦ by
          simp [(Finset.mem_filter.mp he).2, sub_eq_add_neg]
      have h2 : ∏ e ∈ E_T.filter (fun e ↦ ¬edgeMonoOnSub σ e = true),
          (1 + if edgeMonoOnSub σ e = true then -Polynomial.X else (0 : ℚ[X])) = 1 :=
        Finset.prod_eq_one fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      rw [h1, h2, mul_one]
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : ∀ e ∈ A, edgeMonoOnSub σ e = true
    · have hAp : ∏ e ∈ A, (if edgeMonoOnSub σ e = true then -(Polynomial.X : ℚ[X]) else 0) =
          (-Polynomial.X) ^ A.card := Finset.prod_eq_pow_card fun e he ↦ by simp [hA e he]
      rw [hAp, neg_eq_neg_one_mul, mul_pow]
      split_ifs; simp
    · push Not at hA; obtain ⟨e₀, he₀, hne₀⟩ := hA
      rw [Finset.prod_eq_zero he₀ (by simp [hne₀])]
      simp [show ¬∀ e ∈ A, edgeMonoOnSub σ e = true from fun h ↦ hne₀ (h e₀ he₀)]
  have hfull : pottsInducedPoly G q T =
      ∑ A ∈ G.edgeFinset.powerset,
        if edgeVerts A ⊆ T then Polynomial.C (fkWeight q A) * Polynomial.X ^ A.card else 0 := by
    rw [pottsInducedPoly]; simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
    have hcoeff_A : ∀ A ∈ E_T.powerset,
        Polynomial.C (((q : ℚ) ^ T.card)⁻¹) *
          (∑ σ : T → Fin q, if ∀ e ∈ A, edgeMonoOnSub σ e = true then
              Polynomial.C ((-1 : ℚ) ^ A.card) * Polynomial.X ^ A.card else 0) =
        Polynomial.C (fkWeight q A) * Polynomial.X ^ A.card := fun A hA ↦ by
      have hVsub : edgeVerts A ⊆ T := ((hmem_ET A).mp (Finset.mem_powerset.mp hA)).2
      have hcard_eq :
          (Finset.univ.filter fun σ : T → Fin q ↦ ∀ e ∈ A, edgeMonoOnSub σ e = true).card =
          (Finset.univ.filter fun σ₁ : edgeVerts A → Fin q ↦
            ∀ e ∈ A, edgeMonoOnSub σ₁ e = true).card * q ^ (T \ edgeVerts A).card := by
        have hbij :
            (Finset.univ.filter fun σ : T → Fin q ↦ ∀ e ∈ A, edgeMonoOnSub σ e = true).card =
            ((Finset.univ.filter fun σ₁ : edgeVerts A → Fin q ↦
                ∀ e ∈ A, edgeMonoOnSub σ₁ e = true) ×ˢ
              (Finset.univ : Finset ((T \ edgeVerts A : Finset (Fin n)) → Fin q))).card := by
          refine Finset.card_bij
            (fun σ _ ↦ (fun x ↦ σ ⟨x.1, hVsub x.2⟩, fun y ↦ σ ⟨y.1, Finset.sdiff_subset y.2⟩))
            (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_) (fun p hp ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
              and_true] at hσ ⊢
            intro e he; have hm := hσ e he
            induction e using Sym2.ind with | _ u v =>
              have hu : u ∈ edgeVerts A := Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr
                (Sym2.mem_mk_left u v)⟩
              have hv : v ∈ edgeVerts A := Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr
                (Sym2.mem_mk_right u v)⟩
              simpa [edgeMonoOnSub, hu, hv, hVsub hu, hVsub hv] using hm
          · funext z
            by_cases hz : z.1 ∈ edgeVerts A
            · exact congrFun (Prod.mk.inj h).1 ⟨z.1, hz⟩
            · exact congrFun (Prod.mk.inj h).2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
              and_true] at hp
            refine ⟨fun z ↦ if hz : z.1 ∈ edgeVerts A then p.1 ⟨z.1, hz⟩
                else p.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro e he; have hm := hp e he
              induction e using Sym2.ind with | _ u v =>
                have hu : u ∈ edgeVerts A := Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr
                  (Sym2.mem_mk_left u v)⟩
                have hv : v ∈ edgeVerts A := Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr
                  (Sym2.mem_mk_right u v)⟩
                simpa [edgeMonoOnSub, hu, hv, hVsub hu, hVsub hv] using hm
            · exact Prod.ext (funext fun x ↦ by simp [x.2])
                (funext fun y ↦ by simp [(Finset.mem_sdiff.mp y.2).2])
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast,
        ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hcard_eq]
      congr 2; unfold fkWeight
      have hcardT : T.card = (edgeVerts A).card + (T \ edgeVerts A).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hVsub]
        have := Finset.card_le_card hVsub; omega
      have hq_ne : ((q : ℚ) ^ (T \ edgeVerts A).card) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      rw [hcardT, pow_add, mul_inv]; push_cast; field_simp [hq_ne]
    rw [Finset.sum_congr rfl hcoeff_A, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext A; simp only [Finset.mem_powerset, Finset.mem_filter, hmem_ET])
      fun _ _ ↦ rfl
  rw [hfull, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset G.edgeFinset)]
  have hEV : edgeVerts (∅ : Finset (Sym2 (Fin n))) = ∅ := by simp [edgeVerts]
  have hfk0 : fkWeight q (∅ : Finset (Sym2 (Fin n))) = 1 := by simp [fkWeight, hEV]
  rw [Finset.card_empty]; simp only [hEV, Finset.empty_subset, ↓reduceIte, hfk0, map_one, pow_zero,
    mul_one, add_sub_cancel_left]
  refine Finset.sum_bij (fun A hA ↦ ⟨A, Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA),
      Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun A _ ↦ ⟨A.1, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp A.2.2,
      Finset.mem_powerset.mpr A.2.1⟩, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)

/-- Deterministic Patel–Regts connected-subgraph cumulant algorithm computing the exact degree-`m`
rational Taylor coefficients of `log(q^{-n} Z_{G,q}(1 - X))` at `0` in `O_{d,q}(n * exp(C m))`
steps. -/
@[expose] def patelRegtsPottsAlg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d q m : ℕ) : Costed (ℕ → ℚ) :=
  let val : ℕ → ℚ := fun k ↦
    if k = 0 then 0
    else if k ≤ m then
      ∑ s ∈ Finset.Icc 1 (2 * m), ∑ v : Fin n,
        ∑ S ∈ (enumRootedConn G d v s).val.filter (fun S ↦ ∀ u ∈ S, v ≤ u),
          mobiusCumulant (fun T ↦ logSeriesCoeffFrom (pottsSubCoeffs G q T) k) S
    else 0
  let steps : ℕ :=
    ∑ s ∈ Finset.Icc 1 (2 * m), ∑ v : Fin n,
      ((enumRootedConn G d v s).steps +
        (enumRootedConn G d v s).val.card *
          (2 ^ s * (q ^ s * (s * s + m + 1) + (m + 1) * (m + 1)) + 1))
  ⟨val, steps⟩

private lemma patelRegtsPottsAlg_exact {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (patelRegtsPottsAlg G d q m).val k = logSeriesCoeff (pottsNormalizedPoly G q) k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [patelRegtsPottsAlg, logSeriesCoeff, logSeriesCoeffFrom_zero]
  · have hk1 : 1 ≤ k := hk_pos; have hkn : k ≠ 0 := by omega
    simp only [patelRegtsPottsAlg, hkn, hk, ↓reduceIte]
    have hf_eq : ∀ T : Finset (Fin n),
        logSeriesCoeffFrom (pottsSubCoeffs G q T) k = logSeriesCoeff (pottsInducedPoly G q T) k :=
      fun T ↦ logSeriesCoeffFrom_congr (fun j _ ↦ pottsSubCoeffs_eq_coeff G q T j)
    simp_rw [enumRootedConn_val, mobiusCumulant, hf_eq]
    rw [← pottsInducedPoly_univ G q]; symm
    refine f_univ_eq_sum_rooted_connected G (M := 2 * m)
      (f := fun T ↦ logSeriesCoeff (pottsInducedPoly G q T) k) ?_ ?_ ?_
    · have h1 : pottsInducedPoly G q ∅ = 1 := by
        have hf : ∀ σ : (∅ : Finset (Fin n)) → Fin q,
            (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ (∅ : Finset (Fin n))) ∧
              edgeMonoOnSub σ e = true) = ∅ := fun σ ↦
          Finset.eq_empty_of_forall_notMem fun e he ↦ by
            induction e using Sym2.ind with | _ u v =>
              exact Finset.notMem_empty u ((Finset.mem_filter.mp he).2.1 u (Sym2.mem_mk_left u v))
        rw [pottsInducedPoly, Fintype.sum_unique, hf]; simp
      rw [h1, logSeriesCoeff_one hk1]
    · intro A B hdisj hno
      rw [pottsInducedPoly_union G q hdisj hno,
        logSeriesCoeff_mul (pottsInducedPoly_coeff_zero hq G A)
          (pottsInducedPoly_coeff_zero hq G B) k]
    · intro S hS
      let ι := {A : Finset (Sym2 (Fin n)) // A ⊆ G.edgeFinset ∧ A.Nonempty}
      exact mobiusCumulant_logSeries_vanish (ι := ι) (c := 2)
        (pottsInducedPoly G q) (pottsInducedPoly_coeff_zero hq G)
        (fun i ↦ edgeVerts i.1) (fun i ↦ i.1.card) (fun i ↦ fkWeight q i.1)
        (fun i ↦ card_edgeVerts_le i.1) (pottsInducedPoly_fk_expansion hq G) hk1 hk hS

private lemma patelRegtsPottsAlg_steps (d q : ℕ) (hq : 1 ≤ q) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ u : Fin n, G.degree u ≤ d) → ∀ m : ℕ,
        ((patelRegtsPottsAlg G d q m).steps : ℝ) ≤
          C₁ * ((n + 1 : ℕ) : ℝ) * Real.exp (C₃ * (m : ℝ)) := by
  set base : ℝ := 2 * (q : ℝ) * Real.exp 1 * ((d + 1 : ℕ) : ℝ)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hbase_ge1 : (1 : ℝ) ≤ base :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])) (by exact_mod_cast Nat.succ_pos d)
  set C₁ : ℝ := (4 + ((d + 1 : ℕ) : ℝ)) * Real.exp 1 + 1
  set C₃ : ℝ := 2 * (Real.log base + 3)
  refine ⟨C₁, C₃, by positivity, by
    have := Real.log_nonneg hbase_ge1; linarith, fun n G _ hdeg m ↦ ?_⟩
  have hbd := sum_enum_steps_le G hdeg (M := 2 * m) (B := 2 * (q : ℝ)) (Cw := 4)
    (by linarith) (by norm_num)
    (fun s ↦ 2 ^ s * (q ^ s * (s * s + m + 1) + (m + 1) * (m + 1)) + 1) fun s hs ↦ by
      have hs2m : (s : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).2
      have h2m1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
      have hs2 : (s : ℝ) * (s : ℝ) + (m : ℝ) + 1 ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hm2 : ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hmul : (2 : ℝ) ^ s * (q : ℝ) ^ s = (2 * (q : ℝ)) ^ s := (mul_pow _ _ _).symm
      have h2le : (2 : ℝ) ^ s ≤ (2 * (q : ℝ)) ^ s := by
        rw [← hmul]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq_ge1)
      have h1le : (1 : ℝ) ≤ (2 * (q : ℝ)) ^ s := one_le_pow₀ (by linarith)
      have hA : (2 * (q : ℝ)) ^ s * ((s : ℝ) * (s : ℝ) + (m : ℝ) + 1) ≤
          2 * (2 * (q : ℝ)) ^ s * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ (2 * (q : ℝ)) ^ s)
        linarith
      have hB : (2 : ℝ) ^ s * (((m : ℝ) + 1) * ((m : ℝ) + 1)) ≤
          (2 * (q : ℝ)) ^ s * ((2 * m + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul h2le hm2 (by positivity) (by positivity)
      have hC : (1 : ℝ) ≤ (2 * (q : ℝ)) ^ s * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      push_cast at hA hB hC ⊢; rw [mul_add, ← mul_assoc, hmul]; linarith
  have hexp_eq : (Real.log base + 3) * ((2 * m : ℕ) : ℝ) = C₃ * (m : ℝ) := by
    dsimp only [C₃]; push_cast; ring
  exact hbd.trans_eq (by dsimp only [C₁, base]; rw [hexp_eq])


/-- **Lemma 5.9 (`lem:patel-regts`)**: for any fixed `d ≥ 1` and `q ≥ 2`, the deterministic
connected-subgraph cumulant algorithms `patelRegtsHardcoreAlg` and `patelRegtsPottsAlg` compute
the exact rational degree-`m` Taylor coefficients of `log((1 - 2z)^(d * n) Z_G(z))` and
`log(q^{-n} Z_{G,q}(1 - z))` at `0` (matching both `logSeriesCoeff` and any analytic branch
`iteratedDeriv k f 0 / k!`), each in `≤ C₁ * (n + 1) * exp(C₃ * m)` steps. -/
theorem patel_regts_taylor_coeffs {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) :
    (∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ u : Fin n, G.degree u ≤ d) → ∀ m : ℕ,
        (∀ k ≤ m, (patelRegtsHardcoreAlg G d m).val k =
          logSeriesCoeff (hardcoreNormalizedPoly G d) k) ∧
        (∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → (0 : ℂ) ∈ U → DifferentiableOn ℂ f U →
          Set.EqOn (Complex.exp ∘ f) ((hardcoreNormalizedPoly G d).map (algebraMap ℚ ℂ)).eval U →
          f 0 = 0 → ∀ k ≤ m,
            (((patelRegtsHardcoreAlg G d m).val k : ℚ) : ℂ) =
              iteratedDeriv k f 0 / (k.factorial : ℂ)) ∧
        ((patelRegtsHardcoreAlg G d m).steps : ℝ) ≤
          C₁ * ((n + 1 : ℕ) : ℝ) * Real.exp (C₃ * (m : ℝ))) ∧
    (∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ u : Fin n, G.degree u ≤ d) → ∀ m : ℕ,
        (∀ k ≤ m, (patelRegtsPottsAlg G d q m).val k =
          logSeriesCoeff (pottsNormalizedPoly G q) k) ∧
        (∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → (0 : ℂ) ∈ U → DifferentiableOn ℂ f U →
          Set.EqOn (Complex.exp ∘ f) ((pottsNormalizedPoly G q).map (algebraMap ℚ ℂ)).eval U →
          f 0 = 0 → ∀ k ≤ m,
            (((patelRegtsPottsAlg G d q m).val k : ℚ) : ℂ) =
              iteratedDeriv k f 0 / (k.factorial : ℂ)) ∧
        ((patelRegtsPottsAlg G d q m).steps : ℝ) ≤
          C₁ * ((n + 1 : ℕ) : ℝ) * Real.exp (C₃ * (m : ℝ))) := by
  have _ := hd; have hq1 : 1 ≤ q := by omega
  constructor
  · obtain ⟨C₁, C₃, hC₁, hC₃, hsteps⟩ := patelRegtsHardcoreAlg_steps d
    refine ⟨C₁, C₃, hC₁, hC₃, fun n G _ hdeg m ↦
      ⟨fun k hk ↦ patelRegtsHardcoreAlg_exact G d m hk,
       fun U f hU h0 hf hfg hf0 k hk ↦ by
         rw [patelRegtsHardcoreAlg_exact G d m hk]
         exact logSeriesCoeff_rat_eq_iteratedDeriv (hardcoreNormalizedPoly_coeff_zero G d)
           hU h0 hf hfg hf0 k,
       hsteps n G hdeg m⟩⟩
  · obtain ⟨C₁, C₃, hC₁, hC₃, hsteps⟩ := patelRegtsPottsAlg_steps d q hq1
    refine ⟨C₁, C₃, hC₁, hC₃, fun n G _ hdeg m ↦
      ⟨fun k hk ↦ patelRegtsPottsAlg_exact hq1 G d m hk,
       fun U f hU h0 hf hfg hf0 k hk ↦ by
         rw [patelRegtsPottsAlg_exact hq1 G d m hk]
         have hP0 : (pottsNormalizedPoly G q).coeff 0 = 1 := by
           rw [← pottsInducedPoly_univ G q]; exact pottsInducedPoly_coeff_zero hq1 G Finset.univ
         exact logSeriesCoeff_rat_eq_iteratedDeriv hP0 hU h0 hf hfg hf0 k,
       hsteps n G hdeg m⟩⟩

end PatelRegts

end Papers.arxiv_2610_40510
