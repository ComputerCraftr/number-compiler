theory Comma_P5_Competing_Evidence
  imports Comma_P5_Competing_Transport.Comma_P5_Competing_Transport
    Comma_P5_Genuine_Trace_Packet.Comma_P5_Genuine_Trace_Packet
    Comma_P5_Competing_Trace_00.Comma_P5_Competing_Trace_00
    Comma_P5_Competing_Trace_01.Comma_P5_Competing_Trace_01
    Comma_P5_Competing_Trace_02.Comma_P5_Competing_Trace_02
    Comma_P5_Competing_Trace_03.Comma_P5_Competing_Trace_03
    Comma_P5_Competing_Trace_04.Comma_P5_Competing_Trace_04
    Comma_P5_Competing_Trace_05.Comma_P5_Competing_Trace_05
    Comma_P5_Competing_Trace_06.Comma_P5_Competing_Trace_06
    Comma_P5_Competing_Trace_07.Comma_P5_Competing_Trace_07
    Comma_P5_Competing_Trace_08.Comma_P5_Competing_Trace_08
    Comma_P5_Competing_Trace_09.Comma_P5_Competing_Trace_09
    Comma_P5_Competing_Trace_10.Comma_P5_Competing_Trace_10
    Comma_P5_Competing_Trace_11.Comma_P5_Competing_Trace_11
    Comma_P5_Competing_Trace_12.Comma_P5_Competing_Trace_12
    Comma_P5_Competing_Trace_13.Comma_P5_Competing_Trace_13
    Comma_P5_Competing_Trace_14.Comma_P5_Competing_Trace_14
    Comma_P5_Competing_Trace_15.Comma_P5_Competing_Trace_15
    Comma_P5_Competing_Trace_16.Comma_P5_Competing_Trace_16
    Comma_P5_Competing_Trace_17.Comma_P5_Competing_Trace_17
begin

text \<open>The first-stop receipts below are kernel-checked source actions.
This assembly checks their closed theorem shape, exact cardinality, and distinct
source keys; it makes no assertion about walk closure or rejected children.\<close>

local_setup \<open>fn lthy =>
let
  val traces = @{thms comma_p5_competing_trace_00 comma_p5_competing_trace_01 comma_p5_competing_trace_02 comma_p5_competing_trace_03 comma_p5_competing_trace_04 comma_p5_competing_trace_05 comma_p5_competing_trace_06 comma_p5_competing_trace_07 comma_p5_competing_trace_08 comma_p5_competing_trace_09 comma_p5_competing_trace_10 comma_p5_competing_trace_11 comma_p5_competing_trace_12 comma_p5_competing_trace_13 comma_p5_competing_trace_14 comma_p5_competing_trace_15 comma_p5_competing_trace_16 comma_p5_competing_trace_17};
  val entries = @{thms comma_p5_genuine_trace_00 comma_p5_genuine_trace_01 comma_p5_genuine_trace_02 comma_p5_genuine_trace_03 comma_p5_genuine_trace_04 comma_p5_genuine_trace_05 comma_p5_genuine_trace_06 comma_p5_genuine_trace_07 comma_p5_genuine_trace_08 comma_p5_genuine_trace_09};
  fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th=0 andalso
    null (Thm.tpairs_of th) andalso null (Thm_Deps.all_oracles [th]) andalso
    not (Thm_Deps.has_skip_proof [th]);
  fun source_key th = (case strip_comb (HOLogic.dest_Trueprop (Thm.prop_of th)) of
      (head,[phase,position,_,_]) =>
        if head aconv @{term comma_source_point_trace} then HOLogic.mk_prod (phase,position)
        else error "P5 evidence has a different theorem head"
    | _ => error "P5 evidence has a different theorem shape");
  fun distinct_sources facts = length (Termtab.dest
    (fold (fn th => Termtab.update (source_key th, ())) facts Termtab.empty)) = length facts;
  val _ = if length traces=209 andalso length entries=46 andalso
      distinct_sources traces andalso distinct_sources entries andalso forall closed (traces @ entries)
    then () else error "P5 source receipt assembly is incomplete, duplicate, or not closed";
  val (_,next) = Local_Theory.note ((Binding.name "comma_p5_competing_source_evidence",[]),traces) lthy;
  val (_,last) = Local_Theory.note ((Binding.name "comma_p5_genuine_source_evidence",[]),entries) next;
in last end
\<close>

ML \<open>
  val checked = @{thms comma_p5_competing_source_evidence comma_p5_genuine_source_evidence};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 source receipt evidence" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 source receipt evidence"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
