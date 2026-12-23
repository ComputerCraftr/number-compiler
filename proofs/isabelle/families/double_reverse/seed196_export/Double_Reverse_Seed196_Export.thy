theory Double_Reverse_Seed196_Export
  imports Double_Reverse_Seed196_Trace.Double_Reverse_Seed196_Trace
begin

text \<open>Only a checked physical stream and source width law can issue an
export. Seed 89 uses the separately proved predecessor transfer.\<close>
ML \<open>
  val authorities = @{thms seed196_cut151_future seed196_cut151_period384
    seed196_cut152_export_word seed196_cut152_stream_period seed89_cut151 seed89_cut152};
  val _ = if null (Thm_Deps.all_oracles authorities) andalso
      not (Thm_Deps.has_skip_proof authorities) andalso
      forall (fn th => Thm.nprems_of th = 0) authorities
    then () else error "Untrusted Seed 196 rail export";
  val (_, args) = strip_comb (HOLogic.dest_Trueprop (Thm.concl_of @{thm cut151_chain}));
  fun numbers t = map (snd o HOLogic.dest_number) (HOLogic.dest_list t);
  val births = numbers (nth args 7);
  val first = take 384 (numbers (nth args 8));
  val (_, second_term) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of @{thm seed196_cut152_export_word}));
  val second = numbers second_term;
  fun word size limit xs =
    if length xs = size andalso forall (fn n => 0 <= n andalso n <= limit) xs
    then String.concat (map string_of_int xs) else error "Malformed rail word";
  val b = word 768 1 births;
  fun emit cut entry period digits =
    let val payload = "{\"schema\":1,\"source_seed\":196,\"rail\":\"complementary\",\"cut\":" ^
      string_of_int cut ^ ",\"entry_tick\":" ^ string_of_int entry ^
      ",\"period\":" ^ string_of_int period ^ ",\"width_origin\":3005,\"width\":1501,\"births\":\"" ^ b ^
      "\",\"digits\":\"" ^ word period 9 digits ^ "\"}"
    in Export.export @{theory} (Path.explode_binding0 ("seed196-cut" ^ string_of_int cut ^ "-v1.json")) [XML.Text payload] end;
  val _ = emit 151 3005 384 first;
  val _ = emit 152 3016 768 second;
\<close>
end
