module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0, provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2612_09406.Laps
public import Papers.arxiv_2612_09406.Local

/-!
# Intervals on the spare cycles (Section 7)

Section 7 of `arXiv:2612.09406v1`: Lemma 6.1 applied on `U` gives `A ∩ Y = ∅`, the missing arcs
`eq:miss`, the charge bound `eq:charge` for the intervals `B_v`, and with the lap count on each
spare cycle meeting `S` the bound `|A| - |S| ≥ D - 1`, contradicting `eq:surplus`.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

private theorem same_cycle_of_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsOriented) {d a b : ℕ} {U A Y : Finset V} {σ : Equiv.Perm V}
    (h : Spares G d a b U A Y σ) {x α : V} (hxY : σ x ∈ Y)
    (hαA : α ∈ A) (hadj : G.Adj x α) : σ.SameCycle (σ x) α := by
  have hU : Finset.card U + a + 1 ≤ 2 * d := by
    have hc := h.card_U
    have hb := h.one_le_b
    omega
  have hxm : σ x ≠ x := by
    have hxU : x ∈ σ.support := by
      apply Equiv.Perm.apply_mem_support.mp
      rw [h.supp]
      exact h.Y_sub hxY
    exact Equiv.Perm.mem_support.mp hxU
  have hβm : σ (σ x) ≠ σ x := by
    have hβU : σ x ∈ σ.support := by
      rw [h.supp]
      exact h.Y_sub hxY
    exact Equiv.Perm.mem_support.mp hβU
  have hαm : σ α ≠ α := by
    have hαU : α ∈ σ.support := by
      rw [h.supp]
      exact h.A_sub hαA
    exact Equiv.Perm.mem_support.mp hαU
  by_contra hnot
  let β : V := σ x
  let s : Sys V := Sys.ofCycle σ β
  have hβm' : σ β ≠ β := by simpa [β] using hβm
  have hsV : s.Valid G := by
    apply Sys.ofCycle_valid h.arc
    exact hβm'
  have hsL : LongCycles a s.cyc := by
    simpa [s] using Sys.ofCycle_longCycles h.long
  have hsU : s.supp = U := by
    rw [Sys.ofCycle_supp hβm', h.supp]
  have hsLast : s.path.getLast? = some x := by
    simpa [s, β] using (Sys.ofCycle_getLast (τ := σ) (y := β) hβm')
  have hsαm : s.cyc α ≠ α := by
    rw [Sys.ofCycle_cyc_apply]
    simp [hnot, hαm, β]
  let t : Sys V := s.appendCycle α
  have htV : t.Valid G := by
    apply Sys.appendCycle_valid hsV hsLast hsαm
    exact hadj
  have htL : LongCycles a t.cyc := by
    simpa [t] using Sys.appendCycle_longCycles hsL
  have htU : t.supp = U := by
    rw [Sys.appendCycle_supp hsV hsαm, hsU]
  let K : List V := s.path
  let H : List V := s.cyc.toList α
  have hK : G.IsDirectedPath K := by simpa [K] using hsV.isPath
  have hH : G.IsDirectedPath H := by
    change G.IsDirectedPath (Sys.ofCycle s.cyc α).path
    exact (Sys.ofCycle_valid (G := G) hsV.arc hsαm).isPath
  have hKH : (K ++ H).Nodup := by
    simpa [K, H, t, Sys.appendCycle] using htV.isPath.nodup
  have hfix : ∀ z ∈ K ++ H, t.cyc z = z := by
    simpa [K, H, t, Sys.appendCycle] using htV.fix
  have hcov : (K ++ H).toFinset ∪ t.cyc.support = U := by
    simpa [K, H, t, Sys.appendCycle, Sys.supp] using htU
  have hKhead : K.head? = some β := by
    simpa [K] using (Sys.ofCycle_head (τ := σ) (y := β) hβm')
  have hHhead : H.head? = some α := by
    change (Sys.ofCycle s.cyc α).path.head? = some α
    exact Sys.ofCycle_head hsαm
  have hKlast : K.getLast? = some x := by simpa [K] using hsLast
  have hxβ : G.Adj x β := by
    simpa [β] using h.arc x hxm
  have := local_b (G := G) hG h.three_le h.A_sub h.Y_sub hU h.common
      (K := K) (H := H) (τ := t.cyc) hK hH hKH htV.arc htL hfix hcov
      hαA hxY (Or.inr ⟨hKhead, hHhead⟩) hKlast hadj hxβ (Or.inl (by
        have hlong := h.long β hβm'
        have hlenK : K.length = Finset.card (σ.cycleOf β).support := by
          simpa [K] using (Sys.ofCycle_length (τ := σ) (y := β))
        omega))
  exact this

private theorem cycle_index_le_a
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsOriented) {d a b : ℕ} {U A Y : Finset V} {σ : Equiv.Perm V}
    (h : Spares G d a b U A Y σ) (hAY : Disjoint A Y)
    {x α : V} (hxY : σ x ∈ Y) (hαA : α ∈ A) (hadj : G.Adj x α)
    {n : ℕ} (hn : n < (σ.toList α).length) (hpow : (σ ^ n) α = x) :
    n + 1 ≤ a := by
  have hU : Finset.card U + a + 1 ≤ 2 * d := by
    have hc := h.card_U
    have hb := h.one_le_b
    omega
  have hαm : σ α ≠ α := by
    apply Equiv.Perm.mem_support.mp
    rw [h.supp]
    exact h.A_sub hαA
  have hβm : σ (σ x) ≠ σ x := by
    apply Equiv.Perm.mem_support.mp
    rw [h.supp]
    exact h.Y_sub hxY
  let β : V := σ x
  let s : Sys V := Sys.ofCycle σ α
  have hsV : s.Valid G := by
    apply Sys.ofCycle_valid h.arc hαm
  have hsL : LongCycles a s.cyc := by
    change LongCycles a (Sys.ofCycle σ α).cyc
    exact Sys.ofCycle_longCycles h.long
  have hsU : s.supp = U := by
    rw [Sys.ofCycle_supp hαm, h.supp]
  have hαβ : α ≠ β := by
    intro heq
    apply (Finset.disjoint_left.mp hAY) hαA
    rw [heq]
    exact hxY
  have hP_len : (σ.toList α).length = Finset.card (σ.cycleOf α).support := by
    change (Sys.ofCycle σ α).path.length = Finset.card (σ.cycleOf α).support
    exact Sys.ofCycle_length (τ := σ) (y := α)
  have hnext : n + 1 < (σ.toList α).length := by
    by_contra hnext'
    have heq : n + 1 = (σ.toList α).length := by omega
    have hret : (σ ^ (σ.toList α).length) α = α := by
      rw [hP_len]
      rw [← Equiv.Perm.pow_mod_card_support_cycleOf_self_apply σ
        (Finset.card (σ.cycleOf α).support) α]
      simp
    have hpow_next : (σ ^ (n + 1)) α = β := by
      rw [pow_succ']
      simp [hpow, β]
    have : β = α := by
      calc
        β = (σ ^ (n + 1)) α := hpow_next.symm
        _ = (σ ^ (σ.toList α).length) α := by rw [heq]
        _ = α := hret
    exact hαβ this.symm
  let K : List V := (σ.toList α).take (n + 1)
  let H : List V := (σ.toList α).drop (n + 1)
  have hsPath : G.IsDirectedPath (σ.toList α) := by
    change G.IsDirectedPath (Sys.ofCycle σ α).path
    exact hsV.isPath
  have hK : G.IsDirectedPath K := by
    have hk0 : 1 ≤ n + 1 := by omega
    simpa [K] using (hsPath.take (k := n + 1) hk0)
  have hH : G.IsDirectedPath H := by
    simpa [H] using (hsPath.drop (k := n + 1) hnext)
  have hKH : (K ++ H).Nodup := by
    rw [show K ++ H = σ.toList α by
      simp [K, H, List.take_append_drop]]
    exact hsPath.nodup
  have hfix : ∀ z ∈ K ++ H, s.cyc z = z := by
    rw [show K ++ H = σ.toList α by
      simp [K, H, List.take_append_drop]]
    change ∀ z ∈ (Sys.ofCycle σ α).path, (Sys.ofCycle σ α).cyc z = z
    exact hsV.fix
  have hcov : (K ++ H).toFinset ∪ s.cyc.support = U := by
    rw [show K ++ H = σ.toList α by
      simp [K, H, List.take_append_drop]]
    change (Sys.ofCycle σ α).path.toFinset ∪ (Sys.ofCycle σ α).cyc.support = U
    exact hsU
  have hKhead : K.head? = some α := by
    have hphead := Sys.ofCycle_head (τ := σ) (y := α) hαm
    have hphead' : (σ.toList α).head? = some α := by
      change (Sys.ofCycle σ α).path.head? = some α
      exact hphead
    simpa [K, List.head?_eq_getElem?, List.getElem?_take, show 0 < n + 1 by omega]
      using hphead'
  have hnextval : (σ.toList α)[n + 1] = β := by
    rw [Equiv.Perm.getElem_toList]
    rw [pow_succ']
    simp [hpow, β]
  have hHhead : H.head? = some β := by
    rw [show H = (σ.toList α).drop (n + 1) by rfl]
    rw [List.drop_eq_getElem_cons hnext]
    simp [hnextval]
  have hKlast : K.getLast? = some x := by
    rw [show K = (σ.toList α).take (n + 1) by rfl]
    rw [List.getLast?_take]
    simp only [show n + 1 ≠ 0 by omega, ↓reduceIte]
    rw [show n + 1 - 1 = n by omega]
    rw [List.getElem?_eq_getElem hn]
    rw [Equiv.Perm.getElem_toList]
    simp [hpow]
  have hxm : σ x ≠ x := by
    apply Equiv.Perm.mem_support.mp
    apply (Equiv.Perm.apply_mem_support (f := σ)).mp
    rw [h.supp]
    exact h.Y_sub hxY
  have hxβ : G.Adj x β := by
    simpa [β] using h.arc x hxm
  by_contra hna
  have hncycle : n < Finset.card (σ.cycleOf α).support := by
    rwa [← hP_len]
  have hlenK : K.length = n + 1 := by
    rw [show K = (σ.toList α).take (n + 1) by rfl]
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hnext)]
  exact local_b (G := G) hG h.three_le h.A_sub h.Y_sub hU h.common
      (K := K) (H := H) (τ := s.cyc) hK hH hKH hsV.arc hsL hfix hcov
      hαA hxY (Or.inl ⟨hKhead, hHhead⟩) hKlast hadj hxβ
      (Or.inl (by omega))

private theorem pair_in_take_toList {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {α v x : V} {n m : ℕ}
    (hn : n < Finset.card (σ.cycleOf α).support) (hv : (σ ^ n) α = v)
    (hm : 0 < m) (hmn : m ≤ n) (hx : (σ⁻¹ ^ m) v = x) :
    [x, σ x] <:+: (σ.toList α).take (n + 1) := by
  have hL : (σ.toList α).length = Finset.card (σ.cycleOf α).support := by
    simp
  have hk : n - m + 1 < (σ.toList α).length := by
    rw [hL]
    omega
  have hpow : (σ ^ (n - m)) α = x := by
    calc
      (σ ^ (n - m)) α = ((σ⁻¹ ^ m) * σ ^ n) α := by
        have hp : (σ⁻¹ ^ m) * σ ^ n = σ ^ (n - m) := by
          have hcomm : (σ ^ m)⁻¹ * σ ^ n = σ ^ n * (σ ^ m)⁻¹ := by
            exact (Commute.pow_pow (Commute.refl σ) m n).inv_left.eq
          calc
            (σ⁻¹ ^ m) * σ ^ n = (σ ^ m)⁻¹ * σ ^ n := by rw [inv_pow]
            _ = σ ^ n * (σ ^ m)⁻¹ := hcomm
            _ = σ ^ (n - m) := (pow_sub σ hmn).symm
        rw [hp]
      _ = (σ⁻¹ ^ m) ((σ ^ n) α) := rfl
      _ = x := by rw [hv, hx]
  apply List.infix_iff_getElem?.2
  refine ⟨n - m, ?_, ?_⟩
  · simp [List.length_take]
    omega
  · intro i hi
    simp at hi
    have hi0 : i = 0 ∨ i = 1 := by omega
    rcases hi0 with rfl | rfl
    · rw [List.getElem?_take]
      split
      · next hidx =>
          rw [List.getElem?_eq_getElem (by omega), Equiv.Perm.getElem_toList]
          simpa using hpow
      · next hidx => omega
    · rw [List.getElem?_take]
      split
      · next hidx =>
          rw [List.getElem?_eq_getElem (by omega), Equiv.Perm.getElem_toList]
          rw [show 1 + (n - m) = (n - m) + 1 by omega]
          rw [pow_succ']
          simp [hpow]
      · next hidx => omega

private theorem exists_cycle_index {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {α x : V} (hx : x ∈ σ.toList α) :
    ∃ n, n < (σ.toList α).length ∧ (σ ^ n) α = x := by
  obtain ⟨n, hn, hnx⟩ := List.getElem_of_mem hx
  refine ⟨n, hn, ?_⟩
  rw [Equiv.Perm.getElem_toList] at hnx
  exact hnx

private theorem inv_pow_apply_of_pow_apply_eq {V : Type*}
    {σ : Equiv.Perm V} {α x : V} {n : ℕ} (h : (σ ^ n) α = x) :
    (σ⁻¹ ^ n) x = α := by
  have h' := congrArg (fun z => (σ⁻¹ ^ n) z) h
  simpa [inv_pow, ← mul_pow] using h'.symm

private theorem mem_blk_of_A_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsOriented) {d a b : ℕ} {U A Y : Finset V} {σ : Equiv.Perm V}
    (h : Spares G d a b U A Y σ) (hAY : Disjoint A Y)
    {S : Finset V} {T : V → Finset ℕ} {len : V → ℕ}
    (hS : ∀ x, x ∈ S ↔ σ x ∈ Y)
    (hT : ∀ x, T x = (Finset.range a).filter (fun i =>
      ∃ α ∈ A, G.Adj x α ∧ (σ ^ i) α = x))
    (hlen_eq : ∀ x, len x = 1 + (T x).sup id)
    (hlen : ∀ x ∈ S, 1 ≤ len x ∧ len x ≤ a)
    {x α : V} (hx : x ∈ S) (hαA : α ∈ A) (hadj : G.Adj x α) :
    α ∈ blk σ len x := by
  have hxY : σ x ∈ Y := (hS x).mp hx
  have hsame : σ.SameCycle (σ x) α :=
    same_cycle_of_adj hG h hxY hαA hadj
  have hsame' : σ.SameCycle α x := by
    have hxa : σ.SameCycle x α := (Equiv.Perm.sameCycle_apply_left).mp hsame
    exact hxa.symm
  have hαsupp : α ∈ σ.support := by
    rw [h.supp]
    exact h.A_sub hαA
  have hmem : x ∈ σ.toList α := by
    apply (Equiv.Perm.mem_toList_iff).2
    exact ⟨hsame', hαsupp⟩
  obtain ⟨n, hn, hpow⟩ := exists_cycle_index hmem
  have hnle : n + 1 ≤ a :=
    cycle_index_le_a hG h hAY hxY hαA hadj hn hpow
  have hna : n < a := by omega
  have hnT : n ∈ T x := by
    rw [hT]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hna, ⟨α, hαA, hadj, hpow⟩⟩
  have hnsup : n ≤ (T x).sup id := by
    simpa using (Finset.le_sup (s := T x) (f := id) hnT)
  have hnlen : n < len x := by
    have := (hlen x hx).1
    rw [hlen_eq]
    omega
  change α ∈ (Finset.range (len x)).image (fun i => (σ⁻¹ ^ i) x)
  apply Finset.mem_image.mpr
  refine ⟨n, Finset.mem_range.mpr hnlen, ?_⟩
  exact inv_pow_apply_of_pow_apply_eq hpow

private theorem missing_arc_of_mem_blk
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsOriented) {d a b : ℕ} {U A Y : Finset V} {σ : Equiv.Perm V}
    (h : Spares G d a b U A Y σ) (hAY : Disjoint A Y)
    {S : Finset V} {T : V → Finset ℕ} {len : V → ℕ}
    (hS : ∀ z, z ∈ S ↔ σ z ∈ Y)
    (hT : ∀ z, T z = (Finset.range a).filter (fun i =>
      ∃ α ∈ A, G.Adj z α ∧ (σ ^ i) α = z))
    (hlen_eq : ∀ z, len z = 1 + (T z).sup id)
    {x v : V} (hx : x ∈ S) (hv : v ∈ S)
    (hxblk : x ∈ blk σ len v) (hxv : x ≠ v)
    (hhead : ∃ α, α ∈ A ∧ G.Adj v α) :
    ¬ G.Adj x (σ v) := by
  have hβY : σ v ∈ Y := (hS v).mp hv
  obtain ⟨α₀, hα₀A, hvα₀⟩ := hhead
  have hsame : σ.SameCycle (σ v) α₀ :=
    same_cycle_of_adj hG h hβY hα₀A hvα₀
  have hsame' : σ.SameCycle α₀ v := by
    have h₁ : σ.SameCycle v α₀ :=
      (Equiv.Perm.sameCycle_apply_left).mp hsame
    exact h₁.symm
  have hα₀supp : α₀ ∈ σ.support := by
    rw [h.supp]
    exact h.A_sub hα₀A
  have hvlist : v ∈ σ.toList α₀ := by
    apply (Equiv.Perm.mem_toList_iff).2
    exact ⟨hsame', hα₀supp⟩
  obtain ⟨n, hn, hnpow⟩ := exists_cycle_index hvlist
  have hnle : n + 1 ≤ a :=
    cycle_index_le_a hG h hAY hβY hα₀A hvα₀ hn hnpow
  have hnT : n ∈ T v := by
    rw [hT]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨α₀, hα₀A, hvα₀, hnpow⟩⟩
  have hTne : (T v).Nonempty := ⟨n, hnT⟩
  let m : ℕ := (T v).sup id
  have hmT : m ∈ T v := by
    have hm := Finset.sup_mem_of_nonempty (s := T v) (f := id) hTne
    simpa [m] using hm
  rw [hT] at hmT
  obtain ⟨hmrange, hmdata⟩ := Finset.mem_filter.mp hmT
  have hma : m < a := Finset.mem_range.mp hmrange
  obtain ⟨α, hαA, hvα, hmpow⟩ := hmdata
  have hlenv : len v = m + 1 := by
    rw [hlen_eq v]
    simp [m, Nat.add_comm]
  obtain ⟨i, hiv, hix⟩ := Finset.mem_image.mp hxblk
  have hiv' : i < m + 1 := by
    rw [← hlenv]
    exact Finset.mem_range.mp hiv
  have hi_le : i ≤ m := by omega
  have hi_pos : 0 < i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    subst i
    simp at hix
    exact hxv hix.symm
  have hαm : σ α ≠ α := by
    apply Equiv.Perm.mem_support.mp
    rw [h.supp]
    exact h.A_sub hαA
  let s : Sys V := Sys.ofCycle σ α
  have hsV : s.Valid G := by
    apply Sys.ofCycle_valid h.arc hαm
  have hsL : LongCycles a s.cyc := by
    change LongCycles a (Sys.ofCycle σ α).cyc
    exact Sys.ofCycle_longCycles h.long
  have hsU : s.supp = U := by
    rw [Sys.ofCycle_supp hαm, h.supp]
  have hP_len : (σ.toList α).length =
      Finset.card (σ.cycleOf α).support := by
    change (Sys.ofCycle σ α).path.length = Finset.card (σ.cycleOf α).support
    exact Sys.ofCycle_length (τ := σ) (y := α)
  have hnext : m + 1 < (σ.toList α).length := by
    rw [hP_len]
    have hlong := h.long α hαm
    omega
  let K : List V := (σ.toList α).take (m + 1)
  let H : List V := (σ.toList α).drop (m + 1)
  have hsPath : G.IsDirectedPath (σ.toList α) := by
    change G.IsDirectedPath (Sys.ofCycle σ α).path
    exact hsV.isPath
  have hK : G.IsDirectedPath K := by
    have hk0 : 1 ≤ m + 1 := by omega
    simpa [K] using (hsPath.take (k := m + 1) hk0)
  have hH : G.IsDirectedPath H := by
    simpa [H] using (hsPath.drop (k := m + 1) hnext)
  have hKH : (K ++ H).Nodup := by
    rw [show K ++ H = σ.toList α by
      simp [K, H, List.take_append_drop]]
    exact hsPath.nodup
  have hfix : ∀ z ∈ K ++ H, s.cyc z = z := by
    rw [show K ++ H = σ.toList α by
      simp [K, H, List.take_append_drop]]
    change ∀ z ∈ (Sys.ofCycle σ α).path, (Sys.ofCycle σ α).cyc z = z
    exact hsV.fix
  have hcov : (K ++ H).toFinset ∪ s.cyc.support = U := by
    rw [show K ++ H = σ.toList α by
      simp [K, H, List.take_append_drop]]
    change (Sys.ofCycle σ α).path.toFinset ∪ (Sys.ofCycle σ α).cyc.support = U
    exact hsU
  have hKhead : K.head? = some α := by
    have hphead := Sys.ofCycle_head (τ := σ) (y := α) hαm
    have hphead' : (σ.toList α).head? = some α := by
      change (Sys.ofCycle σ α).path.head? = some α
      exact hphead
    simpa [K, List.head?_eq_getElem?, List.getElem?_take,
      show 0 < m + 1 by omega] using hphead'
  have hnextval : (σ.toList α)[m + 1] = σ v := by
    rw [Equiv.Perm.getElem_toList]
    rw [pow_succ']
    simp [hmpow]
  have hHhead : H.head? = some (σ v) := by
    rw [show H = (σ.toList α).drop (m + 1) by rfl]
    rw [List.drop_eq_getElem_cons hnext]
    simp [hnextval]
  have hKlast : K.getLast? = some v := by
    rw [show K = (σ.toList α).take (m + 1) by rfl]
    rw [List.getLast?_take]
    simp only [show m + 1 ≠ 0 by omega, ↓reduceIte]
    rw [show m + 1 - 1 = m by omega]
    rw [List.getElem?_eq_getElem (by omega)]
    rw [Equiv.Perm.getElem_toList]
    simp [hmpow]
  have hncycle : m < Finset.card (σ.cycleOf α).support := by
    rw [← hP_len]
    exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt hnext)
  have hpair : [x, σ x] <:+: K := by
    simpa [K] using
      (pair_in_take_toList (σ := σ) hncycle hmpow hi_pos hi_le hix)
  have hvU : v ∈ σ.support := by
    apply (Equiv.Perm.apply_mem_support (f := σ)).mp
    rw [h.supp]
    exact h.Y_sub hβY
  have hvfix : σ v ≠ v := Equiv.Perm.mem_support.mp hvU
  have hvβ : G.Adj v (σ v) := h.arc v hvfix
  have hxY : σ x ∈ Y := (hS x).mp hx
  intro hxbeta
  exact local_b (G := G) hG h.three_le h.A_sub h.Y_sub
      (by
        have hc := h.card_U
        have hb := h.one_le_b
        omega) h.common
      (K := K) (H := H) (τ := s.cyc) hK hH hKH hsV.arc hsL hfix hcov
      hαA hβY (Or.inl ⟨hKhead, hHhead⟩) hKlast hvα hvβ
      (Or.inr ⟨hKhead, ⟨x, σ x, hpair, hxY, hxbeta⟩⟩)

private theorem degree_split
    {V : Type*} [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    {U A : Finset V} (hA : A ⊆ U) (x : V) :
    (U.filter (G.Adj x)).card +
        ((U \ A).filter (fun y => ¬ G.Adj x y)).card =
      (A.filter (G.Adj x)).card + (U.card - A.card) := by
  have hUA : A ∪ (U \ A) = U := by
    exact Finset.union_sdiff_of_subset hA
  have hdisj : Disjoint A (U \ A) := by
    rw [Finset.disjoint_left]
    intro z hzA hzUA
    exact (Finset.mem_sdiff.mp hzUA).2 hzA
  have hUcard : U.card = A.card + (U \ A).card := by
    calc
      U.card = (A ∪ (U \ A)).card := congrArg Finset.card hUA.symm
      _ = A.card + (U \ A).card := Finset.card_union_of_disjoint hdisj
  have hfilter : U.filter (G.Adj x) =
      A.filter (G.Adj x) ∪ (U \ A).filter (G.Adj x) := by
    calc
      U.filter (G.Adj x) = (A ∪ (U \ A)).filter (G.Adj x) :=
        congrArg (Finset.filter (G.Adj x)) hUA.symm
      _ = A.filter (G.Adj x) ∪ (U \ A).filter (G.Adj x) :=
        Finset.filter_union (G.Adj x) A (U \ A)
  have hfilter_disj : Disjoint (A.filter (G.Adj x))
      ((U \ A).filter (G.Adj x)) := by
    rw [Finset.disjoint_left]
    intro z hzA hzUA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzUA).1).2
      ((Finset.mem_filter.mp hzA).1)
  have hfilter_card : (U.filter (G.Adj x)).card =
      (A.filter (G.Adj x)).card + ((U \ A).filter (G.Adj x)).card := by
    rw [hfilter, Finset.card_union_of_disjoint hfilter_disj]
  have hnot := Finset.card_filter_add_card_filter_not
    (s := U \ A) (G.Adj x)
  simpa only [Finset.filter_filter] using
    (show (U.filter (G.Adj x)).card +
        ((U \ A).filter (fun y => ¬ G.Adj x y)).card =
        (A.filter (G.Adj x)).card + (U.card - A.card) by
      rw [hfilter_card]
      omega)

private theorem blk_subset_of_isCycleOn
    {V : Type*} [DecidableEq V]
    {σ : Equiv.Perm V} {C : Finset V}
    (hσ : σ.IsCycleOn (C : Set V)) {len : V → ℕ} {v : V} (hv : v ∈ C) :
    blk σ len v ⊆ C := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact hσ.1.perm_inv.1.perm_pow i hv

private theorem blk_owner_of_isCycleOn
    {V : Type*} [DecidableEq V]
    {σ : Equiv.Perm V} {C : Finset V}
    (hσ : σ.IsCycleOn (C : Set V)) {len : V → ℕ} {x v : V}
    (hx : x ∈ C) (hblk : x ∈ blk σ len v) : v ∈ C := by
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hblk
  have hp : v = (σ ^ i) x := by
    have hp' := congrArg (fun z => (σ ^ i) z) hix
    simpa [inv_pow, ← mul_pow] using hp'
  rw [hp]
  exact hσ.1.mapsTo.perm_pow i hx

private theorem cycle_lap_bound
    {V : Type*} [DecidableEq V]
    {σ : Equiv.Perm V} {C S A : Finset V} {a D : ℕ}
    (hσ : σ.IsCycleOn (C : Set V)) (ha : a < C.card)
    (hSne : (S ∩ C).Nonempty) (len : V → ℕ)
    (hlen : ∀ v ∈ S, 1 ≤ len v ∧ len v ≤ a) (hD : 1 ≤ D)
    (hcharge : ∀ x ∈ S,
      D + (S.filter (fun v => x ∈ blk σ len v)).card ≤
        (A ∩ blk σ len x).card + 1) :
    (S ∩ C).card + D ≤ (A ∩ C).card + 1 := by
  have hlenC : ∀ v ∈ S ∩ C, 1 ≤ len v ∧ len v ≤ a := by
    intro v hv
    exact hlen v (Finset.mem_inter.mp hv).1
  have hchargeC : ∀ x ∈ S ∩ C,
      D + ((S ∩ C).filter (fun v => x ∈ blk σ len v)).card ≤
        ((A ∩ C) ∩ blk σ len x).card + 1 := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
    have hfilter :
        (S ∩ C).filter (fun v => x ∈ blk σ len v) =
          S.filter (fun v => x ∈ blk σ len v) := by
      ext v
      constructor
      · intro hv
        have hv' := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp hv'.1).1, hv'.2⟩
      · intro hv
        have hv' := Finset.mem_filter.mp hv
        have hvC := blk_owner_of_isCycleOn hσ hxC hv'.2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hv'.1, hvC⟩, hv'.2⟩
    have hblkC : blk σ len x ⊆ C :=
      blk_subset_of_isCycleOn hσ hxC
    have hAinter :
        (A ∩ C) ∩ blk σ len x = A ∩ blk σ len x := by
      ext y
      constructor
      · intro hy
        have hy' := Finset.mem_inter.mp hy
        have hyAC := Finset.mem_inter.mp hy'.1
        exact Finset.mem_inter.mpr
          ⟨hyAC.1, hy'.2⟩
      · intro hy
        have hy' := Finset.mem_inter.mp hy
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr
            ⟨hy'.1, hblkC hy'.2⟩, hy'.2⟩
    calc
      D + ((S ∩ C).filter (fun v => x ∈ blk σ len v)).card =
          D + (S.filter (fun v => x ∈ blk σ len v)).card := by
            rw [hfilter]
      _ ≤ (A ∩ blk σ len x).card + 1 := hcharge x hxS
      _ = ((A ∩ C) ∩ blk σ len x).card + 1 := by rw [hAinter]
  exact laps hσ ha Finset.inter_subset_right Finset.inter_subset_right
    hSne len hlenC hD hchargeC

private theorem factor_card_inter_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {X : Finset V} (hX : X ⊆ σ.support) :
    X.card = ∑ c ∈ σ.cycleFactorsFinset, (X ∩ c.support).card := by
  let F : Finset (Equiv.Perm V) := σ.cycleFactorsFinset
  have hpair : (F : Set (Equiv.Perm V)).PairwiseDisjoint
      (fun c => c.support) := by
    intro c hc q hq hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc hq hne).disjoint_support
  have hXunion : X = F.biUnion (fun c => X ∩ c.support) := by
    ext x
    constructor
    · intro hx
      have hxσ : x ∈ σ.support := hX hx
      obtain ⟨c, hc, hxc⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hxσ
      exact Finset.mem_biUnion.mpr
        ⟨c, hc, Finset.mem_inter.mpr ⟨hx, hxc⟩⟩
    · intro hx
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxc).1
  have hpairX : (F : Set (Equiv.Perm V)).PairwiseDisjoint
      (fun c => X ∩ c.support) := by
    intro c hc q hq hne
    change Disjoint (X ∩ c.support) (X ∩ q.support)
    rw [Finset.disjoint_left]
    intro x hxc hxq
    exact (Finset.disjoint_left.mp (hpair hc hq hne))
      (Finset.mem_inter.mp hxc).2 (Finset.mem_inter.mp hxq).2
  calc
    X.card = (F.biUnion (fun c => X ∩ c.support)).card := congrArg Finset.card hXunion
    _ = ∑ c ∈ F, (X ∩ c.support).card := by
      simpa using Finset.card_biUnion hpairX
    _ = ∑ c ∈ σ.cycleFactorsFinset, (X ∩ c.support).card := by
      rfl

theorem spares_false (hG : G.IsOriented) {d a b : ℕ} {U A Y : Finset V} {σ : Perm V}
  (h : Spares G d a b U A Y σ) : False := by
  have hU : Finset.card U + a + 1 ≤ 2 * d := by
    have hc := h.card_U
    have hb := h.one_le_b
    omega
  have hAY : Disjoint A Y := by
    rw [Finset.disjoint_left]
    intro z hzA hzY
    have hzU : z ∈ σ.support := by
      rw [h.supp]
      exact h.A_sub hzA
    have hzm : σ z ≠ z := Equiv.Perm.mem_support.mp hzU
    let s : Sys V := Sys.ofCycle σ z
    have hsV : s.Valid G := by simpa [s] using Sys.ofCycle_valid h.arc hzm
    have hsL : LongCycles a s.cyc := by
      simpa [s] using Sys.ofCycle_longCycles h.long
    have hsU : s.supp = U := by
      rw [Sys.ofCycle_supp hzm, h.supp]
    exact local_a (G := G) hG h.three_le h.A_sub h.Y_sub hU h.common
      hsV hsL hsU (by simpa [s] using Sys.ofCycle_head hzm) hzA hzY
  have hApos : 0 < A.card := by
    have hsA := h.sizeA
    omega
  have hAnon : A.Nonempty := Finset.card_pos.mp hApos
  obtain ⟨z, hzA⟩ := hAnon
  have hzm : σ z ≠ z := by
    apply Equiv.Perm.mem_support.mp
    rw [h.supp]
    exact h.A_sub hzA
  have hcycle_le : a + 1 ≤ Finset.card (σ.cycleOf z).support := by
    have hzlong := h.long z hzm
    omega
  have hUbig : a + 1 ≤ U.card := by
    have hsupp_le := Finset.card_le_card (Equiv.Perm.support_cycleOf_le σ z)
    rw [h.supp] at hsupp_le
    omega
  have had : a + 1 ≤ d := by
    have hc := h.card_U
    have hb := h.one_le_b
    omega
  let S : Finset V := Y.image (fun y => σ⁻¹ y)
  have hScard : S.card = Y.card := by
    dsimp [S]
    apply Finset.card_image_of_injective Y
    intro x y hxy
    apply σ.injective
    simpa using congrArg σ hxy
  have hSsub : S ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp (show x ∈ Y.image (fun y => σ⁻¹ y) by simpa [S] using hx) with
      ⟨y, hy, rfl⟩
    rw [← h.supp]
    apply Equiv.Perm.apply_mem_support.mp
    rw [h.supp]
    simpa using h.Y_sub hy
  have hS_iff : ∀ x, x ∈ S ↔ σ x ∈ Y := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp (show x ∈ Y.image (fun y => σ⁻¹ y) by
        simpa [S] using hx) with ⟨y, hy, hxy⟩
      have hxy' : σ x = y := by
        rw [← hxy]
        simp
      simpa [hxy'] using hy
    · intro hx
      apply Finset.mem_image.mpr
      refine ⟨σ x, hx, ?_⟩
      simp
  have hYpos : 0 < Y.card := by
    have hsy := h.sizeY
    omega
  have hSpos : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hScard]
    exact hYpos
  let D : ℕ := A.card + a - d
  have hD2 : 2 ≤ D := by
    dsimp [D]
    have hsa := h.sizeA
    have hc := h.card_U
    have hba := h.b_add_two_le
    omega
  have hsurplus : A.card - S.card ≤ D - 2 := by
    dsimp [D]
    have hsy := h.sizeY
    rw [hScard]
    omega
  let T : V → Finset ℕ := fun x =>
    (Finset.range a).filter (fun i =>
      ∃ α ∈ A, G.Adj x α ∧ (σ ^ i) α = x)
  let len : V → ℕ := fun x => 1 + (T x).sup id
  have hlen : ∀ x ∈ S, 1 ≤ len x ∧ len x ≤ a := by
    intro x hx
    constructor
    · dsimp [len]
      omega
    · have hsup : (T x).sup id ≤ a - 1 := by
        apply Finset.sup_le
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).1
        have hil : i < a := Finset.mem_range.mp hi'
        dsimp
        omega
      change 1 + (T x).sup id ≤ a
      have ha := h.three_le
      omega
  have hT_eq : ∀ z, T z = (Finset.range a).filter (fun i =>
      ∃ α ∈ A, G.Adj z α ∧ (σ ^ i) α = z) := by
    intro z
    rfl
  have hlen_eq : ∀ z, len z = 1 + (T z).sup id := by
    intro z
    rfl
  let e : V → ℕ := fun x => (A.filter (G.Adj x)).card
  let μ : V → ℕ := fun x =>
    ((U \ A).filter (fun y => ¬ G.Adj x y)).card
  have hdegree : ∀ x ∈ S, D + μ x ≤ e x := by
    intro x hx
    have hdeg := h.degS x ((hS_iff x).mp hx)
    have hsplit := degree_split (G := G) (U := U) (A := A) h.A_sub x
    have hcardA := Finset.card_le_card h.A_sub
    have hsplit' :
        (U.filter (G.Adj x)).card + μ x + A.card =
          e x + U.card := by
      have hsub := Nat.sub_add_cancel hcardA
      dsimp [e, μ] at hsplit ⊢
      omega
    have hsplit_final :
        (U.filter (G.Adj x)).card +
            ((U \ A).filter (fun y => ¬ G.Adj x y)).card + A.card =
          (A.filter (G.Adj x)).card + U.card := by
      simpa [e, μ] using hsplit'
    have hcardU := h.card_U
    have hDle : d ≤ A.card + a := by
      by_contra hnot
      have hDzero : D = 0 := by
        dsimp [D]
        omega
      omega
    have hDeq : D + d = A.card + a := by
      dsimp [D]
      omega
    dsimp [e, μ, D]
    omega
  have hhead : ∀ v ∈ S, ∃ α, α ∈ A ∧ G.Adj v α := by
    intro v hv
    have hev := hdegree v hv
    have hpos : 0 < (A.filter (G.Adj v)).card := by
      dsimp [e] at hev
      omega
    obtain ⟨α, hα⟩ := Finset.card_pos.mp hpos
    exact ⟨α, (Finset.mem_filter.mp hα).1, (Finset.mem_filter.mp hα).2⟩
  have hcharge : ∀ x ∈ S,
      D + (S.filter (fun v => x ∈ blk σ len v)).card ≤
        (A ∩ blk σ len x).card + 1 := by
    intro x hx
    let C : Finset V := S.filter (fun v => x ∈ blk σ len v)
    let C₀ : Finset V := C.erase x
    let M : Finset V := (U \ A).filter (fun y => ¬ G.Adj x y)
    have hxblk : x ∈ blk σ len x := by
      apply Finset.mem_image.mpr
      refine ⟨0, Finset.mem_range.mpr ((hlen x hx).1), ?_⟩
      simp
    have hxC : x ∈ C := by
      exact Finset.mem_filter.mpr ⟨hx, hxblk⟩
    have hC₀sub : C₀ ⊆ C := Finset.erase_subset _ _
    have hC₀image : C₀.image σ ⊆ M := by
      intro y hy
      obtain ⟨v, hv₀, rfl⟩ := Finset.mem_image.mp hy
      have hvC : v ∈ C := hC₀sub hv₀
      have hvS : v ∈ S := (Finset.mem_filter.mp hvC).1
      have hvblk : x ∈ blk σ len v := (Finset.mem_filter.mp hvC).2
      have hvx : v ≠ x := (Finset.mem_erase.mp hv₀).1
      have hmiss := missing_arc_of_mem_blk hG h hAY hS_iff hT_eq hlen_eq
        hx hvS hvblk hvx.symm (hhead v hvS)
      have hσvY : σ v ∈ Y := (hS_iff v).mp hvS
      have hσvU : σ v ∈ U := h.Y_sub hσvY
      have hσvA : σ v ∉ A := by
        intro hσvA
        exact (Finset.disjoint_left.mp hAY) hσvA hσvY
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hσvU, hσvA⟩, hmiss⟩
    have hC₀card : C₀.card ≤ M.card := by
      calc
        C₀.card = (C₀.image σ).card := by
          rw [Finset.card_image_of_injective C₀ σ.injective]
        _ ≤ M.card := Finset.card_le_card hC₀image
    have hCcard : C.card = C₀.card + 1 := by
      have hcard := Finset.card_erase_of_mem hxC
      have hcard' : C₀.card = C.card - 1 := by
        simpa [C₀] using hcard
      have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨x, hxC⟩
      have hsub : C.card - 1 + 1 = C.card := Nat.sub_add_cancel (by omega)
      omega
    have hEA : A.filter (G.Adj x) ⊆ A ∩ blk σ len x := by
      intro α hα
      have hαA := (Finset.mem_filter.mp hα).1
      have hαadj := (Finset.mem_filter.mp hα).2
      have hαblk := mem_blk_of_A_adj hG h hAY hS_iff hT_eq hlen_eq hlen hx
        hαA hαadj
      exact Finset.mem_inter.mpr ⟨hαA, hαblk⟩
    have hEAcard : e x ≤ (A ∩ blk σ len x).card := by
      dsimp [e]
      exact Finset.card_le_card hEA
    have hdegx := hdegree x hx
    have hμ : μ x = M.card := by rfl
    rw [hμ] at hdegx
    change D + C.card ≤ (A ∩ blk σ len x).card + 1
    omega
  let F : Finset (Equiv.Perm V) := σ.cycleFactorsFinset
  let Q : Finset (Equiv.Perm V) :=
    F.filter (fun c => (S ∩ c.support).Nonempty)
  have hfactor :
      ∀ c ∈ Q, (S ∩ c.support).card + D ≤ (A ∩ c.support).card + 1 := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    have hcF : c ∈ F := hc'.1
    have hcSne : (S ∩ c.support).Nonempty := hc'.2
    have hcF' : c ∈ σ.cycleFactorsFinset := by
      simpa [F] using hcF
    obtain ⟨x, hx⟩ := hcSne
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxC : x ∈ c.support := (Finset.mem_inter.mp hx).2
    have hxσ : x ∈ σ.support :=
      Equiv.Perm.mem_cycleFactorsFinset_support_le hcF' hxC
    have hxm : σ x ≠ x := Equiv.Perm.mem_support.mp hxσ
    have hlongx := h.long x hxm
    have hcycle_eq : c = σ.cycleOf x :=
      Equiv.Perm.cycle_is_cycleOf hxC hcF'
    have ha : a < c.support.card := by
      simpa [hcycle_eq] using hlongx
    have hσc : σ.IsCycleOn (c.support : Set V) :=
      Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hcF'
    have hD1 : 1 ≤ D := by omega
    exact cycle_lap_bound hσc ha ⟨x, hx⟩ len hlen hD1 hcharge
  have hSsupport : S ⊆ σ.support := by
    intro x hx
    rw [h.supp]
    exact hSsub hx
  have hAsupport : A ⊆ σ.support := by
    rw [h.supp]
    exact h.A_sub
  have hSfull :
      (∑ c ∈ F, (S ∩ c.support).card) = S.card := by
    simpa [F] using (factor_card_inter_sum (σ := σ) hSsupport).symm
  have hAfull :
      (∑ c ∈ F, (A ∩ c.support).card) = A.card := by
    simpa [F] using (factor_card_inter_sum (σ := σ) hAsupport).symm
  have hSsum :
      (∑ c ∈ Q, (S ∩ c.support).card) = S.card := by
    calc
      (∑ c ∈ Q, (S ∩ c.support).card) =
          ∑ c ∈ F, (S ∩ c.support).card := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro c hcF hcQ
        have hnot : ¬ (S ∩ c.support).Nonempty := by
          intro hne
          apply hcQ
          exact Finset.mem_filter.mpr ⟨hcF, hne⟩
        have hempty : S ∩ c.support = ∅ := by
          exact Finset.not_nonempty_iff_eq_empty.mp hnot
        simp [hempty]
      _ = S.card := hSfull
  have hAsum :
      (∑ c ∈ Q, (A ∩ c.support).card) ≤ A.card := by
    calc
      (∑ c ∈ Q, (A ∩ c.support).card) ≤
          ∑ c ∈ F, (A ∩ c.support).card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro c hcF hcQ
        exact Nat.zero_le _
      _ = A.card := hAfull
  have hsum :
      (∑ c ∈ Q, ((S ∩ c.support).card + D)) ≤
        ∑ c ∈ Q, ((A ∩ c.support).card + 1) :=
    Finset.sum_le_sum fun c hc => hfactor c hc
  have hsum' :
      (∑ c ∈ Q, (S ∩ c.support).card) + Q.card * D ≤
        (∑ c ∈ Q, (A ∩ c.support).card) + Q.card := by
    simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsum
  have hglobal : S.card + Q.card * D ≤ A.card + Q.card := by
    calc
      S.card + Q.card * D =
          (∑ c ∈ Q, (S ∩ c.support).card) + Q.card * D := by
            rw [hSsum]
      _ ≤ (∑ c ∈ Q, (A ∩ c.support).card) + Q.card := hsum'
      _ ≤ A.card + Q.card := Nat.add_le_add_right hAsum _
  have hQpos : 1 ≤ Q.card := by
    obtain ⟨x, hxS⟩ := hSpos
    have hxσ : x ∈ σ.support := by
      rw [h.supp]
      exact hSsub hxS
    obtain ⟨c, hcF, hxc⟩ :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hxσ
    have hSne : (S ∩ c.support).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨hxS, hxc⟩⟩
    have hcQ : c ∈ Q := by
      apply Finset.mem_filter.mpr
      exact ⟨by simpa [F] using hcF, hSne⟩
    have hQpos' : 0 < Q.card := Finset.card_pos.mpr ⟨c, hcQ⟩
    omega
  have hEprod : D - 1 ≤ Q.card * (D - 1) := by
    simpa using Nat.mul_le_mul_right (D - 1) hQpos
  have hglobal' :
      S.card + Q.card * (D - 1) + Q.card ≤ A.card + Q.card := by
    calc
      S.card + Q.card * (D - 1) + Q.card = S.card + Q.card * D := by
        have hDdecomp : D = (D - 1) + 1 := by omega
        rw [hDdecomp, Nat.mul_add]
        simp [Nat.add_assoc]
      _ ≤ A.card + Q.card := hglobal
  have hAS : S.card + (D - 1) ≤ A.card := by
    omega
  omega

end Papers.arxiv_2612_09406

