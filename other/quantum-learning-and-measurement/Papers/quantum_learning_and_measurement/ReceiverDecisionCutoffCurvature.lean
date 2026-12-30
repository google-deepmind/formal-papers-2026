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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffVerify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform error needed to absorb the signal in the curvature model
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `fitCurvature` has type `FitData` in uniform error needed to absorb the signal in the
curvature model. -/
def fitCurvature : FitData := ⟨curvature,
    ⟨⟨-(0x1b207de5d4e791bb08bbf4d5c3e7bbbac57431abcfb6a56d4249955cd7e9712e6c6
    * 2 ^ 288 + 0xe430656c66ec2bca8886e1c9da3f6c1426554227fe71b4fcf513994d23ca9a240331d080),
    (0x42bde5dcc47999a440236fae44d5d8c92af416a54075e8b587b1f98fef3c0a42c3
    * 2 ^ 288 + 0xc73be293501977905de81cf6f6b1fa18c915cf4f442713f00d17b128637c12bb80a0cb80)⟩,
    ⟨(0x60f1bd7b7beb9dfadd11746e73b2f8ea2852f1df7e3aace5b6d44dd9211c8b3
    * 2 ^ 288 + 0x3266beede355ebec1b96e6e2e7a9390411ec6a80a31c265a5ed4f24fe7c4552794e98920),
    (0x202fe2667c82b5249b0a945fe316e08641b6bbd1e3e30803a63a8482ce4e288
    * 2 ^ 288 + 0x1bea6158394a872e5e3bcc73c8f6fa1a043285c5dc7db53a725a760603fd24f8b7e7f220)⟩,
    ⟨(0x2c8f3f991d5f997787fff680aa334e7a44dfe872fcc1b938114212ba8a4d
    * 2 ^ 288 + 0x71a2b127f00b9446028dfa14f8a472f53fe0ba8d5248daa121fb201ab1e2182059c1b420),
    -(0x47560e7a7c4bc49c3231619a8663f737c4b24ab8876ad6ef0c035097d56
    * 2 ^ 288 + 0xe7fbaadd3a54bd1f2cad1bd264f923c389f54dd8dd6131b8385e74737b3c0239a3a623e0)⟩,
    ⟨-(0x115dd4b99835c62c2555711d44a80d32f36238
    * 2 ^ 288 + 0xb0809e3353d53c54a058044d481654274f995525c4e2f35ea1a62aab2397536eb0d3c8d3),
    (0xdf2d6252782e9c5a846d5b32f2da08ed8a901
    * 2 ^ 288 + 0x52d1eedf4e076c94b4283daf9cddb05ec6d8861737ba3f8e5939c732e3fb2f30b307d07d)⟩⟩,
    (0x1f697091e057df05578da266e9b4d543612980f87fc7a
    * 2 ^ 288 + 0xf9bfc272002c6e4194717b4c48edb3b31339c1ca1e60231d4810a0097fefa2aeb977fb2a),
    (0x509cc9fedb17cd7bfdbb4095eeaecaf06e325f40222c4d7dfd4ede0231079
    * 2 ^ 288 + 0x523b417236b6afb71b7257ac98f5233b227076348a06fb944102dc29b0bcb8289d1c6db2)⟩

/-- `idsCurvature` is given by
`[(0,2402821603809721057280),(43,3875001264290195215692),(142,1780204312917928060944),(255,
    490276241729549779701),(354,828172960297330346811),(400,623523892986588557804)]`.
-/
def idsCurvature : List (ℕ × ℕ) := [(0,2402821603809721057280),(43,3875001264290195215692),(142,
    1780204312917928060944),(255,490276241729549779701),(354,828172960297330346811),(400,
    623523892986588557804)]

theorem boundCurvature : Thresholds curvature 17508144507487 17508144507488 := by
  exact verified fitCurvature idsCurvature (by decide +kernel)

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
