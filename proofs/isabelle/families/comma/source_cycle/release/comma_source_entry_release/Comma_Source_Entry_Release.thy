theory Comma_Source_Entry_Release
  imports Comma_Source_Cycle_Decimal_Cut.Comma_Source_Cycle_Decimal_Cut
    Comma_Ordered_Cycle_Path.Comma_Ordered_Cycle_Path Comma_Entry_Crossing_Prefix
begin

text \<open>The relative Entry clock is the unique source-20 index of the
transported chart boundary. Decoding a word uses the offset from that clock
and does not require evaluating the absolute index.\<close>

lemma entry_complete_period_bound:
  fixes j M L P S u H :: nat
  assumes positive: "L > 0" "P > 0" and period: "P = M*L"
    and guard: "M*j + M*((L-j mod L) mod L) + u + H \<le> S"
  shows "j \<le> ((S-u-H) div P)*L"
proof -
  let ?r = "j mod L"
  let ?d = "(L-?r) mod L"
  let ?q = "j div L"
  have less: "?r < L" using positive(1) by simp
  have split: "?q*L + ?r = j" by (simp add: div_mult_mod_eq)
  obtain extra where rem: "?r + ?d = extra*L"
  proof (cases "?r = 0")
    case True
    show ?thesis by (rule that[of 0]) (simp add: True)
  next
    case False
    have "0 < L-?r" "L-?r < L" using less False by simp_all
    then have delta: "?d = L-?r" by simp
    have sum: "?r + (L-?r) = L" using less by simp
    show ?thesis
    proof (rule that[of 1])
      show "?r+?d = 1*L" using delta sum by simp
    qed
  qed
  have rounded: "j + ?d = (?q+extra)*L"
  proof -
    have "j + ?d = (?q*L + ?r) + ?d" by (simp only: split)
    also have "... = ?q*L + (?r+?d)" by (simp only: add.assoc)
    also have "... = (?q+extra)*L" by (simp only: rem distrib_right)
    finally show ?thesis .
  qed
  have product: "P*(?q+extra) = M*j+M*?d"
  proof -
    have "M*(j+?d) = M*((?q+extra)*L)" by (simp only: rounded)
    then show ?thesis unfolding period
      by (simp add: distrib_left mult.assoc mult.left_commute mult.commute)
  qed
  have cost: "P*(?q+extra)+u+H \<le> S" using guard unfolding product .
  have bound: "P*(?q+extra) \<le> S-u-H" using cost by arith
  have div: "(P*(?q+extra)) div P \<le> (S-u-H) div P"
    by (rule div_le_mono[OF bound])
  have "?q+extra \<le> (S-u-H) div P" using div positive(2) by simp
  then have limit: "j+?d \<le> ((S-u-H) div P)*L" unfolding rounded
    by (rule mult_right_mono) simp
  have "j \<le> j+?d" by simp
  then show ?thesis by (rule order_trans[OF _ limit])
qed

lemma source_entry_1_0_3_constants:
  "comma_cycle_length 1 = 10"
  "comma_finite_period 1 (3 mod 10) = 460"
  "comma_finite_headroom 1 5 0 3 = 177"
  unfolding comma_cycle_length_def comma_finite_period_def
    comma_finite_headroom_def comma_finite_guard_extra_def
    comma_power_residue_def comma_short_period_def
  by code_simp+

lemma source_entry_1_0_3_on_query:
  "\<exists>index. comma_source20_exact_query index = comma_chart_value (929+924*k) (Comma_Entry 1 0 3)"
proof -
  let ?p = "925+924*k"
  let ?source = "Comma_Entry 8 0 0"
  let ?target = "Comma_Entry 1 0 3"
  obtain index where start:
    "comma_source20_exact_query index = comma_boundary_value (Comma_Z,8,1) ?p"
    using source20_checked_query_reaches_Z8[of k] by blast
  have start_chart: "comma_source20_exact_query index = comma_chart_value ?p ?source"
    using start by (simp add: comma_boundary_value_def comma_zero_boundary_def comma_chart_value_def)
  have edge: "comma_point_cycle_step ((Comma_Z,8,1),9,2) ((Comma_N,2,10),2,7)"
    by (rule comma_source_live_cycle_batch_308(6))
  have trace: "comma_source_point_trace 1 ?source 9 (Comma_Terminal_Fork 2)"
    using edge by (simp add: comma_point_cycle_step_def Let_def comma_finite_initial_def)
  have p: "5 \<le> ?p" and phase: "1 = ?p mod 924" and admitted: "comma_round_admitted ?source"
    by simp_all
  have count: "(4::nat) \<le> 9" by simp
  have target: "comma_point_round_requests 1 ?source 9 ! 4 = (5,?target)"
    using wrap_requests by simp
  let ?elapsed = "comma_source_rounds_elapsed ?p (take 4 (comma_point_round_requests 1 ?source 9))"
  have segment: "comma_unique_literal_path ?elapsed (comma_chart_value ?p ?source)
      (comma_chart_value (?p+4) ?target)"
    using comma_point_crossing_prefix[OF trace p admitted phase count target] by blast
  have hit: "comma_source20_exact_query (index+?elapsed) = comma_chart_value (?p+4) ?target"
    by (rule source20_query_unique_prefix[OF start_chart segment])
  have places: "?p+4 = 929+924*k" by (simp add: algebra_simps)
  show ?thesis using hit unfolding places by blast
qed

definition source20_relative_entry_clock :: "nat \<Rightarrow> nat" where
  "source20_relative_entry_clock k =
     (THE i. comma_source20_exact_query i = comma_chart_value (929+924*k) (Comma_Entry 1 0 3))"

lemma source20_relative_entry_clock_exact:
  "comma_source20_exact_query (source20_relative_entry_clock k) =
    comma_chart_value (929+924*k) (Comma_Entry 1 0 3)"
proof -
  obtain index where hit:
    "comma_source20_exact_query index = comma_chart_value (929+924*k) (Comma_Entry 1 0 3)"
    using source_entry_1_0_3_on_query by blast
  have "source20_relative_entry_clock k = index"
    unfolding source20_relative_entry_clock_def by (rule source20_exact_first_hit[OF hit])
  with hit show ?thesis by simp
qed

lemma source20_relative_entry_guarded_cut:
  assumes guard: "46*j+46*((10-j mod 10) mod 10)+180 \<le> 10^(929+924*k)"
  shows "comma_source20_exact_query (source20_relative_entry_clock k+j) =
    comma_symbolic_entry_cut 1 (929+924*k) 0 3 j"
proof -
  let ?p = "929+924*k"
  let ?origin = "comma_chart_value ?p (Comma_Entry 1 0 3)"
  let ?steps = "((10^?p-3-177) div 460)*10"
  have power: "5 \<le> ?p" and phase: "?p mod 924 = 5" by simp_all
  have L: "0 < (10::nat)" and P: "0 < (460::nat)" and product: "(460::nat) = 46*10" by simp_all
  have cost: "46*j+46*((10-j mod 10) mod 10)+3+177 \<le> 10^?p" using guard by (simp add: add.assoc)
  have bound: "j \<le> ?steps" by (rule entry_complete_period_bound[OF L P product cost])
  have one: "(1::nat) \<le> 1" "1 \<le> (9::nat)" and off: "(3::nat) \<le> 98" by simp_all
  have edge_children: "\<forall>i<?steps.
      comma_child (comma_fixed_iter 1 i ?origin) (comma_fixed_iter 1 (Suc i) ?origin) \<and>
      (\<forall>v. comma_child (comma_fixed_iter 1 i ?origin) v \<longrightarrow>
         v = comma_fixed_iter 1 (Suc i) ?origin)"
    using comma_entry_chart_exact_literal_path(5)[OF one power off, where delta=0]
      phase source_entry_1_0_3_constants by simp
  have edges: "comma_child (comma_fixed_iter 1 i ?origin) v \<longleftrightarrow>
      v = comma_fixed_iter 1 (Suc i) ?origin" if "i < ?steps" for i v
    using edge_children that by blast
  have all: "comma_unique_literal_path ?steps ?origin (comma_fixed_iter 1 ?steps ?origin)"
  proof -
    have path: "comma_unique_literal_path ?steps (comma_fixed_iter 1 0 ?origin)
      (comma_fixed_iter 1 ?steps ?origin)"
      by (rule comma_unique_literal_path_from_points) (rule edges)
    show ?thesis using path by (simp only: comma_fixed_iter.simps(1))
  qed
  obtain mid where prefix: "comma_unique_literal_path j ?origin mid"
    using comma_unique_literal_path_prefix[OF all bound] by blast
  have observed: "comma_literal_path j ?origin (comma_symbolic_entry_cut 1 ?p 0 3 j)"
    using comma_symbolic_entry_cut_exact(2)[OF one power off, where delta=0 and j=j]
      bound phase source_entry_1_0_3_constants by simp
  have equal: "comma_symbolic_entry_cut 1 ?p 0 3 j = mid"
    by (rule comma_unique_literal_path_endpoint[OF prefix observed])
  show ?thesis using source20_query_unique_prefix[OF source20_relative_entry_clock_exact prefix] equal by simp
qed

theorem comma_source_entry_release_checked:
  "comma_source_cycle_release_contract \<and>
   (\<forall>k. comma_source20_exact_query (source20_relative_entry_clock k) =
     comma_chart_value (929+924*k) (Comma_Entry 1 0 3)) \<and>
   (\<forall>k j. 46*j+46*((10-j mod 10) mod 10)+180 \<le> 10^(929+924*k) \<longrightarrow>
     comma_source20_exact_query (source20_relative_entry_clock k+j) =
       comma_symbolic_entry_cut 1 (929+924*k) 0 3 j)"
  using comma_source_cycle_release_checked source20_relative_entry_clock_exact
    source20_relative_entry_guarded_cut by blast

lemma source20_relative_entry_successor:
  assumes guard: "46*j+46*((10-j mod 10) mod 10)+180 \<le> 10^(929+924*k)"
    and following: "46*Suc j+46*((10-Suc j mod 10) mod 10)+180 \<le> 10^(929+924*k)"
  shows "comma_child (comma_symbolic_entry_cut 1 (929+924*k) 0 3 j)
    (comma_symbolic_entry_cut 1 (929+924*k) 0 3 (Suc j))"
proof -
  have edge: "comma_child (comma_source20_exact_query (source20_relative_entry_clock k+j))
      (comma_source20_exact_query (source20_relative_entry_clock k+Suc j))"
    using comma_source20_exact_query_is_stream unfolding comma_source20_stream_def by simp
  show ?thesis using edge source20_relative_entry_guarded_cut[OF guard]
    source20_relative_entry_guarded_cut[OF following] by simp
qed

ML \<open>
  val checked = @{thms comma_source_entry_release_checked source20_relative_entry_successor};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Comma Entry release used an untrusted proof";
  val release = @{thm comma_source_entry_release_checked};
  val _ = if null (Thm.prems_of release) andalso null (Thm.hyps_of release)
    then () else error "Comma Entry release theorem has undischarged premises";
  val receipt =
    "{\"schema\":\"comma-source-entry-v1\",\"source_cycle_sha256\":\"3729d457bd0e07952f1bee8d5366bb21bbcc33560b224f71f075445fac4722dc\"," ^
    "\"cycle_origin\":[\"N\",2,10],\"row\":[\"Z\",8,1],\"row_crossings\":9,\"crossing\":4," ^
    "\"entry\":[\"Entry\",1,0,3],\"exponent\":929,\"cycle_decades\":924," ^
    "\"proof\":{\"session\":\"Comma_Source_Entry_Release\",\"theorem\":\"Comma_Source_Entry_Release.comma_source_entry_release_checked\"}}\n";
  val _ = Export.export @{theory} (Path.explode_binding0 "comma/source-entry-v1.json") [XML.Text receipt];
\<close>

end
