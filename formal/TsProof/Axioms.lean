/-
The build fails here if the main theorems come to rest on anything but Lean's
three standard axioms. A `sorry` anywhere below them would show as `sorryAx`.
-/
import TsProof.CheckOk

/-- info: 'TsProof.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TsProof.soundness

/-- info: 'TsProof.soundness_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TsProof.soundness_pure
