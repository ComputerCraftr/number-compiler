theory Comma_M204_Rankfree_Candidate
  imports Comma_Symbolic_Future_Graph.Comma_Symbolic_Future_Elimination
    Comma_Entry_Arithmetic.Comma_Entry_Arithmetic Comma_CRT_MDD.Comma_CRT_MDD
begin

text \<open>These concrete rows and the proposed live/dead partition are
untrusted inputs. This theory defines them; it does not assert source
correspondence or liveness.\<close>

ML_file "m204_rankfree_graph_proposal.ML"
ML_file "../comma_crt_mdd/crt_mdd_proof_utils.ML"
ML_file "../comma_crt_mdd/crt_balanced_table.ML"

ML \<open>
  structure Comma_M204_Graph_Lookup =
  struct
    val state = Unsynchronized.ref (NONE: (term * thm * (int -> thm)) option)
  end
\<close>

local_setup \<open>fn lthy =>
  let
    val nat = HOLogic.mk_number @{typ nat}
    val nat_listT = HOLogic.listT @{typ nat}
    fun nat_list xs = HOLogic.mk_list @{typ nat} (map nat xs)
    val rows = Comma_M204_Rankfree_Graph_Proposal.children
    val order = Comma_M204_Rankfree_Graph_Proposal.dead_elimination
    val live = Comma_M204_Rankfree_Graph_Proposal.live
    val _ = if length rows = 4716 andalso length order = 4402 andalso length live = 314
      then () else error "Unexpected rank-free graph proposal extent"
    fun define name rhs lthy0 = #2 (Local_Theory.define
      ((Binding.name name, NoSyn), ((Binding.name (name ^ "_def"), []), rhs)) lthy0)
    val (table, lthy1) = Comma_CRT_Balanced_Table.make
      "comma_m204_graph_rows" nat_listT (map nat_list rows) lthy
    val _ = Comma_M204_Graph_Lookup.state := SOME (#table table, #size table, #lookup table)
    val (_, lthy2) = Local_Theory.note
      ((Binding.name "comma_m204_graph_rows_size", []), [#size table]) lthy1
    val (_, lthy3) = Local_Theory.note
      ((Binding.name "comma_m204_graph_rows_six", []),
       [#lookup table 6 RS @{thm meta_eq_to_obj_eq}]) lthy2
    val (_, lthy3a) = Local_Theory.note
      ((Binding.name "comma_m204_graph_rows_one", []),
       [#lookup table 1 RS @{thm meta_eq_to_obj_eq}]) lthy3
    val lthy4 = define "comma_m204_graph_dead_order" (nat_list order) lthy3a
    val lthy5 = define "comma_m204_graph_live" (nat_list live) lthy4
    val bits = Syntax.read_term (Local_Theory.target_of lthy5)
      (Comma_M204_Rankfree_Graph_Proposal.dead_bits_decimal ^ " :: nat")
    val lthy6 = define "comma_m204_graph_dead_bits" bits lthy5
  in lthy6 end\<close>

declare comma_m204_graph_rows_def [code]
  comma_m204_graph_rows_chunks_def [code]
  comma_m204_graph_dead_order_def [code]
  comma_m204_graph_live_def [code]
  comma_m204_graph_dead_bits_def [code]

definition comma_m204_dead_words :: "nat list" where
  "comma_m204_dead_words = [18302347410656919487,18446744073709551615,18446744072635809791,18446744073709551615,
     18446603327631261695,18446744073441116159,13834912747927633727,18446744073709551103,
     18445618173802708991,18446744073709551482,9223354444131859455,18445617039931342715,
     17293751513146982399,18157946280838413815,18445617624046895103,18446744004855856639,
     18446708889337461759,17293813773009682431,18446744073701160959,18302628885633695743,
     17870265720428167167,18302624483273318399,18446427410871091197,9078130948872077311,
     18158477962893000703,18437736840085635071,16140900922627719167,18446673704964849650,
     18446744073709551607,18446725382009782267,16121655212686434238,18446744073441115615,
     18446744064713813503,9223301663815614463,18302593701261606903,18446744073709551579,
     18428728575419973373,18446741324930473695,18406176346653720575,16136397464868487159,
     16122886519957477375,18365661686083354623,18446743454957436927,18401426602457038847,
     18293058117946048510,18446181104426123199,18446744071562064895,18081952503892541183,
     15848167088716775423,16140901064495824831,18442097537499266815,18158513422679899135,
     18428729674124226487,18446686881924904957,17861135384663029759,18445055206635859967,
     6908521827295821823,18300236348331653119,18437701672902721275,18446726481519312893,
     18410714980328357822,9001569617228791803,18446741874686295007,16140865740537266158,
     18446708468430667771,18446744073038462975,18158513696483041215,18374686410817929211,
     17293699419505424383,18446744056529682431,18302628748194729981,18446744073709551615,
     18446673695836434415,15324442263551]"

definition comma_m204_graph_children :: "nat \<Rightarrow> nat list" where
  "comma_m204_graph_children q =
    (if q < length comma_m204_graph_rows then comma_m204_graph_rows ! q else [])"

lemma comma_m204_graph_row_six:
  "comma_m204_graph_children 6 = [1653,1]"
  using comma_m204_graph_rows_size comma_m204_graph_rows_six
  by (simp add: comma_m204_graph_children_def)

lemma comma_m204_graph_row_one:
  "comma_m204_graph_children 1 = []"
  using comma_m204_graph_rows_size comma_m204_graph_rows_one
  by (simp add: comma_m204_graph_children_def)

ML \<open>
  val checked = @{thms comma_m204_graph_row_six comma_m204_graph_row_one};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Candidate row used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Candidate row contains skipped proofs" else ();
\<close>

end
