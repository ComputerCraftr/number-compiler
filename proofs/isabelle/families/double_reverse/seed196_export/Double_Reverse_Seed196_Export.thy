theory Double_Reverse_Seed196_Export
  imports Double_Reverse_Seed196_Trace.Double_Reverse_Seed196_Trace
begin

text \<open>The runtime uses one 768-tick width calendar for both cuts.
A second copy of the 384-tick growth word preserves every prefix count.\<close>

lemma cyclic_birth_count_twice:
  assumes len: "length bs = 384"
  shows "cyclic_birth_count (bs @ bs) n = cyclic_birth_count bs n"
proof (induction n)
  case 0
  show ?case by (simp add: cyclic_birth_count_def)
next
  case (Suc n)
  have ne: "bs \<noteq> []" using len by auto
  have both: "bs @ bs \<noteq> []" using ne by simp
  have reduce: "n mod 768 mod 384 = n mod (384::nat)"
    by (rule mod_mod_cancel) simp
  have idx: "(bs @ bs) ! (n mod 768) = bs ! (n mod 384)"
  proof -
    have small: "n mod 768 < (768::nat)" by simp
    have shrink: "(n mod 768 - 384) mod 384 = n mod 768 - 384"
      by (rule mod_less, use small in arith)
    have phase: "(n mod 768) mod 384 =
      (if n mod 768 < 384 then n mod 768 else n mod 768 - 384)"
      by (subst mod_if[of "n mod 768" 384], simp only: shrink)
    have equal: "(bs @ bs) ! (n mod 768) = bs ! ((n mod 768) mod 384)"
      by (simp only: nth_append len phase split: if_splits; blast)
    show ?thesis by (simp only: equal reduce)
  qed
  have twice: "(384::nat)+384 = 768" by simp
  show ?case
    by (simp only: cyclic_birth_count_step[OF both] cyclic_birth_count_step[OF ne]
       Suc.IH length_append len twice idx)
qed

text \<open>Only a checked physical stream and source width law can issue an
export. Seed 89 uses the separately proved predecessor transfer.\<close>
ML \<open>
  val authorities = @{thms seed196_certified_growth seed196_cut151_future seed196_cut151_period384
    seed196_cut152_export_word seed196_cut152_stream_period seed89_cut151 seed89_cut152};
  val _ = if null (Thm_Deps.all_oracles (@{thm cyclic_birth_count_twice} :: authorities)) andalso
      not (Thm_Deps.has_skip_proof (@{thm cyclic_birth_count_twice} :: authorities)) andalso
      forall (fn th => Thm.nprems_of th = 0) authorities
    then () else error "Untrusted Seed 196 rail export";
  val (_, args) = strip_comb (HOLogic.dest_Trueprop (Thm.concl_of @{thm cut151_chain}));
  fun numbers t = map (snd o HOLogic.dest_number) (HOLogic.dest_list t);
  val births = numbers (nth args 7);
  val first = numbers (nth args 8);
  val (_, second_term) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of @{thm seed196_cut152_export_word}));
  val second = numbers second_term;
  fun word size limit xs =
    if length xs = size andalso forall (fn n => 0 <= n andalso n <= limit) xs
    then String.concat (map string_of_int xs) else error "Malformed rail word";
  val birth_cycle = word 384 1 births;
  val b = birth_cycle ^ birth_cycle;
  fun emit cut entry period digits =
    let val payload = "{\"schema\":1,\"source_seed\":196,\"rail\":\"complementary\",\"cut\":" ^
      string_of_int cut ^ ",\"entry_tick\":" ^ string_of_int entry ^
      ",\"period\":" ^ string_of_int period ^ ",\"width_origin\":3005,\"width\":1501,\"births\":\"" ^ b ^
      "\",\"digits\":\"" ^ word period 9 digits ^ "\"}"
    in Export.export @{theory} (Path.explode_binding0 ("seed196-cut" ^ string_of_int cut ^ "-v1.json")) [XML.Text payload] end;
  val _ = emit 151 3005 384 first;
  val _ = emit 152 3016 768 second;
\<close>

ML \<open>
  val checked = @{thms cyclic_birth_count_twice seed196_certified_growth seed196_cut151_future seed196_cut151_period384 seed196_cut152_export_word seed196_cut152_stream_period seed89_cut151 seed89_cut152};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 196 rail authority";
\<close>
end
