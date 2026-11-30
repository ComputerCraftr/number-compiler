theory Comma_P5_Genuine_Trace_Packet
  imports Comma_P5_Genuine_Trace_09.Comma_P5_Genuine_Trace_09
begin

text \<open>This packet records exact first-stop traces for every genuine
phase-five crossing. It does not assert decimal roots or liveness.\<close>

definition comma_p5_genuine_offsets :: "nat list" where
  "comma_p5_genuine_offsets = [0,2,3,4,5,6,7,8,9,10,13,14,15,16,17,18,19,20,
    24,25,26,27,28,29,30,35,36,37,38,39,40,46,47,48,49,50,57,58,59,60,68,69,70,79,80,90]"

lemma comma_p5_genuine_offsets_exact:
  "filter (\<lambda>x. x < 10*((x+9) mod 10)+1) [0..<91] = comma_p5_genuine_offsets"
  by (simp only: comma_p5_genuine_offsets_def; code_simp)

lemma comma_p5_genuine_offsets_member:
  "x \<in> set comma_p5_genuine_offsets \<longleftrightarrow>
    x < 91 \<and> x < 10*((x+9) mod 10)+1"
  by (simp add: comma_p5_genuine_offsets_exact[symmetric])

local_setup \<open>fn lthy =>
let
  val facts = @{thms comma_p5_genuine_trace_00 comma_p5_genuine_trace_01
    comma_p5_genuine_trace_02 comma_p5_genuine_trace_03 comma_p5_genuine_trace_04
    comma_p5_genuine_trace_05 comma_p5_genuine_trace_06 comma_p5_genuine_trace_07
    comma_p5_genuine_trace_08 comma_p5_genuine_trace_09};
  val definition = Thm.prop_of @{thm comma_p5_genuine_offsets_def};
  val expected_rhs = (case try Logic.dest_equals definition of
      SOME (_,rhs) => rhs
    | NONE => snd (HOLogic.dest_eq (HOLogic.dest_Trueprop definition)));
  val expected_terms = HOLogic.dest_list expected_rhs;
  val expected = map (IntInf.toInt o snd o HOLogic.dest_number) expected_terms;
  val nat = HOLogic.mk_number @{typ nat} o IntInf.fromInt;
  val trace = @{term comma_source_point_trace};
  val entry = @{term "Comma_Entry 1 0"};
  fun matches (offset, fact) =
    (case strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact)) of
      (head,[phase,position,_,_]) =>
        head aconv trace andalso phase aconv nat 5 andalso position aconv (entry $ nat offset)
    | _ => false);
  fun select offset =
    (case filter (fn fact => matches (offset,fact)) facts of
      [fact] => fact | _ => error "P5 trace packet has a missing or duplicate source");
  val _ = if length facts = length expected then () else error "P5 trace packet has the wrong size";
  val ordered = map select expected;
  val packet = fold_rev (fn fact => fn rest => @{thm conjI} OF [fact,rest]) ordered @{thm TrueI};
  val (_,next) = Local_Theory.note ((Binding.name "comma_p5_genuine_candidate_trace_packet",[]),[packet]) lthy;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_p5_genuine_offsets_exact comma_p5_genuine_offsets_member
    comma_p5_genuine_candidate_trace_packet};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 genuine trace packet" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 genuine trace packet"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
