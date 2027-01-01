/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ReceiverCoupledFree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining the three correlated errors of a panel
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `Minimum` is given by `allowance r.floor ≤ p.a.length w ∧ allowance r.floor ≤ p.b.length w ∧
allowance r.floor ≤ p.c.length w`. -/
def Minimum (w : Fit) (r : Row) (p : Panel) :=
  allowance r.floor ≤ p.a.length w ∧ allowance r.floor ≤ p.b.length w ∧
    allowance r.floor ≤ p.c.length w

/-- Fields of `Envelope` for combining the three correlated errors of a panel: `len`, `small`,
`large`, `floor`. -/
structure Envelope (w : Fit) (r : Row) (bs : List Panel) : Prop where
  /-- `Envelope.len` has type `bs.length = r.n`. -/
  len : bs.length = r.n
  /-- `Envelope.small` has type `r.lower*reference ≤ blockSpeed w bs`. -/
  small : r.lower*reference ≤ blockSpeed w bs
  /-- `Envelope.large` has type `blockSpeed w bs ≤ r.upper*reference`. -/
  large : blockSpeed w bs ≤ r.upper*reference
  /-- `Envelope.floor` has type `∀ p ∈ bs, Minimum w r p`. -/
  floor : ∀ p ∈ bs, Minimum w r p

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}

theorem charge_panel (hd : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hl : r.left ≤ a)
    (hu : a ≤ r.right) (ht : Tag r δ c k) {p : Sample}
    (hp : Minimum w r p.old) (he : admissible (allowance δ) p) :
    c*speed w p ≤ c*panelSpeed w p.old + a*delta (directions w p.old) p +
      6*k*allowance δ := by
  have h (z : Point) (e : Fit) (hz : allowance r.floor ≤ z.length w)
      (hε : within (allowance δ) e) :=
    change_bound hd hc ha hl hu hz ht (distance_error w z hε).1 (distance_error w z hε).2
  have hx := h _ _ hp.1 he.1
  have hy := h _ _ hp.2.1 he.2.1
  have hz := h _ _ hp.2.2 he.2.2.1
  simp only [speed,panelSpeed,delta,directions]
  linarith only [hx,hy,hz]

theorem charge_block (hd : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hl : r.left ≤ a)
    (hu : a ≤ r.right) (ht : Tag r δ c k)
    (hp : ∀ p ∈ old ps, Minimum w r p) (he : permitted (allowance δ) ps) :
    c*free w ps ≤ c*blockSpeed w (old ps) + a*drift w ps +
      (ps.length:ℝ)*6*k*allowance δ := by
  induction ps with
  | nil => simp [free,old,blockSpeed,drift]
  | cons p ps ih =>
    have hh := charge_panel hd hc ha hl hu ht (hp _ List.mem_cons_self) (he p List.mem_cons_self)
    have hv := ih (fun _ hh => hp _ (List.mem_cons_of_mem p.old hh)) (permitted_tail he)
    have hf : free w (p::ps) = speed w p + free w ps := rfl
    have hb : blockSpeed w (old (p::ps)) = panelSpeed w p.old + blockSpeed w (old ps) := rfl
    have hx : drift w (p::ps) = delta (directions w p.old) p + drift w ps := rfl
    rw [hf,hb,hx,List.length_cons,Nat.cast_add_one]
    linarith only [hh,hv]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
