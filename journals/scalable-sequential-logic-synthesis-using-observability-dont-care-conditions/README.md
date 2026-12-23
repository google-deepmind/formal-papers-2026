# Scalable Sequential Logic Synthesis Using Observability Don’t Care Conditions

This Lean 4 package formalizes the sequential synthesis correctness argument in Section III.
The main result, `synthesis_equiv`, proves that the input circuit and the optimized circuit
produce the same primary outputs on every clock edge after reset. It includes the candidate
loop, rejected candidates, and the final deletion of dangling registers.

## Source & Attribution

Dewmini Sudara Marakkalage, Eleonora Testa, Giulia Meuli, Walter Lau Neto, Alan Mishchenko,
Giovanni De Micheli and Luca Amarù. “Scalable Sequential Logic Synthesis Using Observability
Don’t Care Conditions.” *IEEE Transactions on Computer-Aided Design of Integrated Circuits and
Systems* 45(2), February 2026, pp. 732–745. The source is licensed under CC BY 4.0.
This adaptation translates the definitions into Lean, provides proofs, and adds the
counterexamples described below. The Lean code is released under Apache-2.0.
[Published article](https://doi.org/10.1109/TCAD.2025.3583206) ·
[Authors’ accepted manuscript](https://infoscience.epfl.ch/bitstreams/24f2df21-df74-4ffa-98a0-de24ed02d4e9/download) ·
[Source license](https://creativecommons.org/licenses/by/4.0/)

## Main Results

| Source | Lean declaration | What is checked |
| --- | --- | --- |
| Definition 1 | `stateAt`, `baseView`, `LastCheck` | Time-frame wiring, reset in the base case, arbitrary initial state in the inductive case |
| Definition 2 | `Netlist.Live`, `Netlist.prune_equiv` | Paths to primary outputs through zero or more register boundaries, and correctness of deleting dangling cones |
| Definition 3 and Lemma 1 | `SeqEquiv`, `StrongEquiv`, `strongEquiv_of_reachable` | Equality of outputs and next states on reachable states implies strong equivalence |
| Lemma 2 | `seqEquiv_of_unroll` | Joint base equivalence and a final-frame check following an original prefix imply sequential equivalence |
| Algorithm 1, line 6 | `baseCheck_of_frame_checks`, `IsolatedExample.independent_trials_fail` | Sufficient within-frame checks and a counterexample for independent whole-unrolling trials |
| Algorithm 2, lines 6–16 | `baseCheck_of_staged`, `seqEquiv_of_assumed_unroll` | Earlier trial edits stay in place during successive checks |
| Theorem 1 | `synthesis_equiv` | Every accepted edit, the full sweep and final pruning preserve primary outputs |
| Section III-G.1 | `state_forgets`, `feedforward_accepts` | After the register depth, the state of a feedforward cone is independent of its initial register values |
| Section III-G.2, Figure 5 | `Feedback.missed_at_every_depth` | A valid stuck-at-zero output can fail the inductive check at every depth |

A frame computes the PO and RI vectors from the current PI and RO vectors. A stream represents
all finite input prefixes, and `stateAt` reads exactly the inputs before the requested edge.
Each netlist root is a Boolean gate expression. Unfolding a shared gate into its fanout cones
preserves its Boolean function and the register-to-root paths used by pruning. Register, input
and output indices can be instantiated with `Fin` for a fixed-width hardware interface.

The candidate order and proposed edits are parameters of the theorem. The miter test quantifies
over its input assignments and compares its output ports directly. The formalization covers
the semantics of these checks. SAT encoding, solver heuristics, window selection, gate-sharing
costs, and the performance measurements in Section IV are outside its scope.
The feedforward result uses register levels on the retained logic and local validity on its
reachable PO/RI interface.

## Formalization Notes

### Which signals does the base miter expose?

Definition 1 exposes every frame’s POs and the final frame’s RIs. The proof of Lemma 2 also
uses equality of intermediate RIs. The stated sequential-equivalence result still follows.
The base miter establishes early output equality and a common state at the boundary. From
that boundary onward the last-frame check propagates equality one clock at a time.

`Pulse.accepted_transient` checks the difference at depth two. Write the phase marker as
`p` and the pulse register as `u`. Initially `(p,u) = (1,0)`. Both circuits clear `p`
on each edge. The original loads `u' = p`, and the edit ties this wire low. The PO is
`x XOR (u AND p)`. The circuits both emit `x` and agree at the second edge. Their pulse
registers differ after the first edge. The example passes both base/inductive check modes
and contains a third, dangling feedback register. The theorem `Pulse.edited_and_pruned`
checks that the sweep installs the edit and that pruning removes this register. `strongEquiv_iff_internal_states`
proves that strong equivalence under Lemma 2’s premises holds exactly when
the internal base-frame register states agree for every input.

### Interpreting the base checks in Algorithm 1

Theorem 1 names Algorithm 1. Its surrounding text names Algorithm 2 and points to the cleanup
at line 17, which is line 13 in Algorithm 1. The Lean theorem covers both prefix choices and makes the base observation ports explicit.

- For the original-prefix case, it uses the all-frames base miter stated in Lemma 2.
  Checking POs and RIs at each edited frame of the original base network is also sufficient,
  as shown by `baseCheck_of_frame_checks`. The sweep implements this guard as `Mode.withinFrame`.
- For the modified-prefix case, it uses the successive base-frame checks and inductive
  prefix of Algorithm 2. A failed trial leaves the original candidate-loop state intact.

The observation ports matter if “valid in all frames” in Algorithm 1 line 6 is implemented
by testing each edit in isolation at the external ports of the entire base unrolling.
`IsolatedExample.independent_trials_fail` verifies a two-frame, three-register counterexample
to that interpretation. A single shared enable gate feeds an RI and a PO cone. Editing only
frame 0 hides a changed register behind the original enable in frame 1. Editing only frame 1
hides the changed enable behind the original register. Both isolated miters and the inductive
miter pass. Applying both edits flips the frame-1 PO even on the all-zero input.
Checking the joint base miter detects the change. This example concerns the specified
observation ports. The paper’s implementation may use a narrower fanout window.

## Verification

From this package directory, run `lake build` and `lake exe axioms --root Papers`.
