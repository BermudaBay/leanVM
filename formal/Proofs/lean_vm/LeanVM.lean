module

public import LeanVM.Protocol.LeanVM
public import LeanVM.Protocol.LeanVMRpm
public import LeanVM.Guest.Batch.Children
public import LeanVM.Guest.Batch.Rpm
public import LeanVM.Guest.Batch.Transcript
public import LeanVM.Guest.Batch.End
public import LeanVM.Protocol.ExperimentRpm
public import LeanVM.Prover.EndChild
public import LeanVM.Protocol.Verifier.Defers
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteComplete
public import LeanVM.Prover.ExecuteCompleteX
public import LeanVM.Guest.HonestChildren
public import LeanVM.Guest.EndExecHonest
public import LeanVM.Guest.EndExecFinal
public import Security.Theorems
public import Security.Corollaries
public import LeanVM.Corollaries
public import LeanVM.Protocol.WithHash
public import LeanVM.Guest.WithHash
public import LeanVM.Ram.End.ExtractorFacts
public import LeanVM.Ram.End.DecoderFacts
public import LeanVM.Ram.End.DecoderObligations
public import LeanVM.Ram.End.Theorems
public import LeanVM.Guest.CoreMode.HeapLocSound
public import LeanVM.Guest.CoreMode.HeapLocLoop
public import LeanVM.Guest.B1.Whir.CHonNamed
public import LeanVM.Pcs.Sound.Main
public import LeanVM.Pcs.Complete.Theorem
public import LeanVM.Pcs.Zk.Main
public import LeanVM.Pcs.Zk.Env
public import LeanVM.ZkMode.Hybrid
public import LeanVM.ZkMode.Accept
public import LeanVM.ZkMode.Multi
public import LeanVM.ZkMode.Stream
public import LeanVM.ZkMode.Adaptive
public import LeanVM.ZkMode.Rec
public import LeanVM.ZkMode.Extracted.Rec
public import LeanVM.ZkMode.Extracted.Spartan
public import LeanVM.ZkMode.Extracted.EqKernel
public import LeanVM.ZkMode.Extracted.Outer
public import LeanVM.ZkMode.Extracted.Verify
public import LeanVM.ZkMode.Extracted.Masks
public import LeanVM.ZkMode.Extracted.Hide
public import LeanVM.ZkMode.Extracted.MaskWeights
public import LeanVM.ZkMode.Terms
public import LeanVM.ZkMode.Extracted.Prepare
public import LeanVM.ZkMode.Extracted.Products
public import LeanVM.ZkMode.Extracted.Pad
public import LeanVM.ZkMode.Extracted.Walk

public section

/-! # The end theorems of leanVM and of leanPCS

`LeanVM.theorems_hold` proves `Security.Theorems` (`Security/Theorems.lean`) at
the compiled extractor and decoder programs, and `LeanVM.corollaries_hold` proves
`Security.Corollaries` from it (`LeanVM.corollaries_of_theorems`, `LeanVM/Corollaries.lean`);
`LeanVM.theorems_iff_vcv` and `LeanVM.corollaries_iff_vcv` state both equivalent to their
forms in VCVio's model. `LeanPcs.theorems_hold` proves `Security.LeanPcsTheorems` at leanPCS's
commitment extractor and simulator (`LeanVM/Pcs/`). The build pins their axioms (here, and
`theorems_iff_vcv`'s in `Ram/End/Theorems.lean`); CI's axiom check (`tools/axiom-footprint.sh`,
`check-all.sh`) also checks the `lean_vm` theorems `axiom-pins.txt` lists. -/

/-- **Every end theorem**, `Security/Theorems.lean`, at the compiled extractor
`LeanVM.CostMachine.knowledgeExtractorProgram` and decoder `LeanVM.CostMachine.guestWitnessDecoderProgram`,
programs of the statement's machine (`Ram.compile`): from their facts
(`Ram/End/ExtractorFacts.lean`, `Ram/End/DecoderFacts.lean`, the decoder's obligations
`Ram/End/DecoderObligations.lean`) by `Ram.End.theorems_hold_of`. -/
theorem LeanVM.theorems_hold :
    Security.Theorems (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  LeanVM.Ram.End.theorems_hold_of LeanVM.Ram.End.extractorFacts LeanVM.Ram.End.stackFacts
    (LeanVM.Ram.End.decoderFacts LeanVM.Ram.End.decoderObligations_hold)

/-- info: 'LeanVM.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.theorems_hold

/-- **Every corollary**, `Security/Corollaries.lean`, for the compiled extractor and decoder
programs. -/
theorem LeanVM.corollaries_hold :
    Security.Corollaries (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  LeanVM.corollaries_of_theorems LeanVM.theorems_hold

/-- info: 'LeanVM.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.corollaries_hold

/--
info: 'LeanVM.corollaries_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.corollaries_iff_vcv

/-- **Every end theorem of leanPCS**, `Security/Theorems.lean`, at the commitment extractor
`LeanPcs.pcsExtractor` (`Pcs/Sound/Extractor.lean`) and the simulator `LeanPcs.Zk.zkSimulator`
(`Pcs/Zk/Simulator.lean`), two Lean functions: extraction (`Pcs/Sound/Main.lean`), completeness
(`Pcs/Complete/Theorem.lean`) and zero knowledge (`Pcs/Zk/Main.lean`). -/
theorem LeanPcs.theorems_hold :
    Security.LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator where
  extraction := LeanPcs.extraction_holds
  completeness := LeanPcs.Complete.completeness_holds
  zeroKnowledge := LeanPcs.Zk.zeroKnowledge_holds

/-- info: 'LeanPcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.theorems_hold

/-- info: 'ZkMode.Rec.run_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZkMode.Rec.run_shape

/-- info: 'ZkMode.Rec.srun_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZkMode.Rec.srun_counts

/--
info: 'ZkMode.Extracted.pull_back_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.pull_back_refines

/--
info: 'ZkMode.Extracted.push_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.push_refines

/--
info: 'ZkMode.Extracted.aux_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.aux_refines

/--
info: 'ZkMode.Extracted.read_hidden_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.read_hidden_refines

/--
info: 'ZkMode.Extracted.add_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.add_refines

/--
info: 'ZkMode.Extracted.scale_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.scale_refines

/--
info: 'ZkMode.Extracted.mul_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.mul_refines

/--
info: 'ZkMode.Extracted.require_eq_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.require_eq_refines

/--
info: 'ZkMode.Extracted.require_nonzero_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.require_nonzero_refines

/--
info: 'ZkMode.Extracted.eq_row_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.eq_row_refines

/--
info: 'ZkMode.Extracted.challenges_hide_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.challenges_hide_refines

/--
info: 'ZkMode.Extracted.mask_weight_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.mask_weight_refines

/--
info: 'ZkMode.Extracted.log_rows_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.log_rows_refines

/--
info: 'ZkMode.Extracted.rounds_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.rounds_ok

/--
info: 'ZkMode.Extracted.verify_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.verify_refines

/--
info: 'ZkMode.Extracted.verify_maskValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.verify_maskValue

/--
info: 'ZkMode.Extracted.keys_at_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.keys_at_refines

/--
info: 'ZkMode.Extracted.entries_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.entries_refines

/--
info: 'ZkMode.Extracted.of_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.of_refines

/--
info: 'ZkMode.Extracted.row_claim_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.row_claim_refines

/--
info: 'ZkMode.Extracted.mask_weights_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.mask_weights_refines

/--
info: 'ZkMode.Extracted.pull_back_len' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.Extracted.pull_back_len

/--
info: 'ZkMode.zeroKnowledge_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.zeroKnowledge_holds

/--
info: 'ZkMode.record_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.record_holds

/--
info: 'ZkMode.FsSecret.valid_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZkMode.FsSecret.valid_of_accepts

end
