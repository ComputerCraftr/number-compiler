theory Antihydra_Physical_Release
  imports Antihydra_Machine_Encoding Antihydra_Physical_Summary
begin

text \<open>The export certifies one blank-derived section. Tape intervals
are inclusive absolute coordinates with the initial head at zero.\<close>

definition antihydra_release_fields_three :: "int list" where
  "antihydra_release_fields_three =
    (let n = 3;
         H = antihydra_family_orbit 8 n;
         a = antihydra_family_balance 8 0 n;
         s = -4 - int n;
         t = 11 + literal_return_time 8 0 n;
         c = (ah_step ^^ t) ah_blank
     in [int n, int H, a, s, ah_head c,
         s-a, s-1, s+1, s+int (H-4),
         int (ah_left c), int (ah_right c), int t])"

theorem antihydra_blank_physical_three:
  "let c = (ah_step ^^ 419) ah_blank in
     ah_control c = StateE \<and> \<not> ah_halted c \<and> ah_read c = Blank \<and>
     ah_head c = 17 \<and>
     ah_ones c = {i. -13 \<le> i \<and> i \<le> -8} \<union> {i. -6 \<le> i \<and> i \<le> 16} \<and>
     ah_left c = 201 \<and> ah_right c = 218"
  "antihydra_release_fields_three = [3,27,6,-7,17,-13,-8,-6,16,201,218,419]"
  "ah_control ah_blank = StateA \<and> ah_head ah_blank = 0 \<and> ah_ones ah_blank = {}"
  "antihydra_block_safe 8 0 3 \<and> 11 + literal_return_time 8 0 3 = 419"
proof -
  have literal:
    "let c = (ah_step ^^ 419) ah_blank in
       ah_control c = StateE \<and> \<not> ah_halted c \<and> ah_read c = Blank \<and>
       ah_head c = 17 \<and>
       ah_ones c = {i. -13 \<le> i \<and> i \<le> -8} \<union> {i. -6 \<le> i \<and> i \<le> 16} \<and>
       ah_left c = 201 \<and> ah_right c = 218"
    unfolding Let_def
    by (rule Antihydra_Physical_Summary.antihydra_blank_physical_three; rule reflexive)
  then show "let c = (ah_step ^^ 419) ah_blank in
       ah_control c = StateE \<and> \<not> ah_halted c \<and> ah_read c = Blank \<and>
       ah_head c = 17 \<and>
       ah_ones c = {i. -13 \<le> i \<and> i \<le> -8} \<union> {i. -6 \<le> i \<and> i \<le> 16} \<and>
       ah_left c = 201 \<and> ah_right c = 218" .
  let ?c = "(ah_step ^^ 419) ah_blank"
  have head: "ah_head ?c = 17" and left: "ah_left ?c = 201"
    and right: "ah_right ?c = 218"
    using literal unfolding Let_def by blast+
  have orbit_value: "antihydra_family_orbit 8 3 = 27"
    unfolding antihydra_family_step_def by code_simp
  have ledger: "antihydra_family_balance 8 0 3 = 6"
    unfolding antihydra_family_balance_def antihydra_family_step_def by code_simp
  have time: "11 + literal_return_time 8 0 3 = 419"
    by (simp add: antihydra_three_return_time)
  show "antihydra_release_fields_three = [3,27,6,-7,17,-13,-8,-6,16,201,218,419]"
    by (simp add: antihydra_release_fields_three_def orbit_value ledger
        antihydra_three_return_time head left right)
  show "ah_control ah_blank = StateA \<and> ah_head ah_blank = 0 \<and> ah_ones ah_blank = {}"
    by (simp add: ah_blank_def)
  show "antihydra_block_safe 8 0 3 \<and> 11 + literal_return_time 8 0 3 = 419"
    using antihydra_first_three_safe time by blast
qed

ML \<open>
  val checked = @{thms antihydra_blank_physical_three antihydra_compact_code_exact
    antihydra_compact_all_ports antihydra_first_visit_tnf
    antihydra_tnf_labels_and_orientation_unique antihydra_blank_and_halt_contract};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra physical export depends on an untrusted proof";
  fun closed theorem =
    if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
      null (Thm.tpairs_of theorem) then ()
    else error "Antihydra physical export has an undischarged assumption";
  val _ = List.app closed @{thms antihydra_blank_physical_three antihydra_compact_code_exact};
  val rhs = snd o HOLogic.dest_eq o HOLogic.dest_Trueprop o Thm.concl_of;
  val code = HOLogic.dest_string (rhs @{thm antihydra_compact_code_exact});
  val digest = Message_Digest.rep (SHA256.digest code);
  val fields = map (Value.print_int o snd o HOLogic.dest_number)
    (HOLogic.dest_list (rhs @{thm antihydra_blank_physical_three(2)}));
  fun payload [index, value, ledger, separator, head, a, b, c, d, left, right, ticks] =
    "{\"version\":1,\"family\":\"antihydra\",\"machine\":" ^ quote code ^
    ",\"machine_sha256\":" ^ quote digest ^
    ",\"start\":{\"state\":\"A\",\"head\":0,\"blank\":true},\"result\":{\"index\":" ^ index ^
    ",\"kind\":\"live-section\",\"value\":" ^ value ^ ",\"ledger\":" ^ ledger ^
    ",\"separator\":" ^ separator ^ ",\"state\":\"E\",\"head\":" ^ head ^
    ",\"read\":0,\"marked_intervals\":[[" ^ a ^ "," ^ b ^ "],[" ^ c ^ "," ^ d ^
    "]],\"left\":" ^ left ^ ",\"right\":" ^ right ^ ",\"ticks\":" ^ ticks ^
    "},\"proof\":{\"session\":\"Antihydra\",\"theorem\":\"" ^
    "Antihydra_Physical_Release.antihydra_blank_physical_three\"}}\n"
    | payload _ = error "Antihydra physical export has the wrong field list";
  val _ = Export.export @{theory}
    (Path.explode_binding0 "antihydra-physical-v1.json") [XML.Text (payload fields)];
\<close>

end
