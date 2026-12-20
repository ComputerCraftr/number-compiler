theory Double_Reverse_Reflected_Physical
  imports Double_Reverse_Four_Port_Numeric_Refinement
    "Shared_Carry_Dynamics.Reflected_Wave_Readout"
begin

theorem double_reverse_physical_word_one_step:
  assumes "list_all (\<lambda>digit. digit < 10) source"
    "source \<noteq> []" "last source > 0"
  shows "decimal_lsd_value (reflected_physical_word 2 source) =
    double_reverse_T (decimal_lsd_value source)"
  using reflected_physical_word_one_step[OF assms, of 2]
  by (simp only: double_reverse_T_def)

theorem double_reverse_prefix_fringe_readout:
  fixes grid :: "int \<Rightarrow> int \<Rightarrow> nat"
  assumes digits: "reflected_decimal entry" and canonical: "reflected_trim_high entry = entry"
    and prefix: "decimal_lsd_value entry = (double_reverse_T ^^ p) source"
    and inlet: "\<And>i. grid i (s-i) = reflected_signed_source (rev entry) i"
    and step: "\<And>u v. s<u+v \<Longrightarrow> u+v\<le>s+int (Suc t) \<Longrightarrow>
      grid u v = reflected_alternating_gate 2 (nat (u+v-s-1))
        (grid (u-1) v) (grid u (v-1))"
  shows "reflected_msf_value (reflected_wave_physical_readout 2 (Suc t)
    (map (\<lambda>i. grid (int i) (s+int (Suc t)-int i)) [0..<length entry + Suc t])) =
    (double_reverse_T ^^ (p + Suc t)) source"
proof -
  have two: "(2::nat)=2 \<or> 2=5" by simp
  have readout: "reflected_msf_value (reflected_wave_physical_readout 2 (Suc t)
      (map (\<lambda>i. grid (int i) (s+int (Suc t)-int i))
        [0..<length (reflected_me_word 2 (Suc t) (rev entry))])) =
      decimal_lsd_value ((reflected_physical_word 2 ^^ Suc t) entry)"
    by (rule reflected_fringe_word_readout[where m=2 and t=t and s=s and grid=grid and seed=entry,
          OF _ digits canonical inlet step]) simp_all
  note clock = reflected_physical_clock_value[where m=2 and ticks="Suc t", OF two digits canonical]
  have combine: "(double_reverse_T ^^ (p + Suc t)) source =
      (double_reverse_T ^^ Suc t) ((double_reverse_T ^^ p) source)"
    by (subst add.commute) (simp only: funpow_add comp_apply)
  have law: "double_reverse_T = (\<lambda>x. 2 * decimal_reverse x)"
    by (rule ext) (simp only: double_reverse_T_def)
  have final: "(double_reverse_T ^^ (p + Suc t)) source =
      ((\<lambda>x. 2 * decimal_reverse x) ^^ Suc t) (decimal_lsd_value entry)"
    unfolding combine by (simp only: law prefix)
  show ?thesis unfolding final
    using trans[OF readout clock] by (simp only: reflected_me_word_length length_rev)
qed

lemma double_reverse_cone_preserves_a_nonzero:
  assumes "digit \<noteq> 0"
  shows "reflected_alternating_gate 2 phase left digit \<noteq> 0 \<or>
    reflected_alternating_gate 2 phase digit right \<noteq> 0"
proof -
  have split: "digit mod 5 \<noteq> 0 \<or> digit div 5 \<noteq> 0"
    using assms div_mult_mod_eq[of digit "5::nat"] by auto
  show ?thesis using split
    by (cases "even phase"; auto simp: reflected_alternating_gate_def)
qed

lemma double_reverse_cone_support:
  assumes "source j \<noteq> 0"
  shows "\<exists>i. j \<le> i \<and> i \<le> j + int ticks \<and>
    reflected_single_run (reflected_alternating_gate 2) ticks source i \<noteq> 0"
  using assms
proof (induction ticks)
  case 0
  then show ?case by auto
next
  case (Suc ticks)
  let ?run = "\<lambda>t. reflected_single_run (reflected_alternating_gate 2) t source"
  obtain i where i: "j \<le> i" "i \<le> j + int ticks" "?run ticks i \<noteq> 0"
    using Suc.IH[OF Suc.prems] by blast
  have either: "?run (Suc ticks) i \<noteq> 0 \<or> ?run (Suc ticks) (i+1) \<noteq> 0"
    using double_reverse_cone_preserves_a_nonzero[OF i(3),
      of ticks "?run ticks (i-1)" "?run ticks (i+1)"] by simp
  have first: "i \<le> j + int (Suc ticks)" using i(2) by linarith
  have shifted_bounds: "j \<le> i+1" "i+1 \<le> j + int (Suc ticks)"
    using i(1,2) by linarith+
  show ?case using either i(1) first shifted_bounds by blast
qed

theorem double_reverse_terminal_edge_cones:
  fixes width :: int
  assumes zero_low: "\<And>j. j < 0 \<Longrightarrow> source j = 0"
      and zero_high: "\<And>j. width \<le> j \<Longrightarrow> source j = 0"
      and first: "source 0 \<noteq> 0" and last: "source (width-1) \<noteq> 0"
  defines "gate \<equiv> reflected_alternating_gate 2"
  shows "\<exists>i. 0 \<le> i \<and> i \<le> int ticks \<and>
      reflected_single_run gate ticks source i \<noteq> 0"
    and "\<exists>i. width-1 \<le> i \<and> i \<le> width+int ticks-1 \<and>
      reflected_single_run gate ticks source i \<noteq> 0"
    and "\<And>i. i < int ticks + 2 \<Longrightarrow> reflected_single_run gate ticks source i =
      reflected_single_run gate ticks (reflected_clip 0 (int ticks+2) source) i"
    and "\<And>i. width-2 \<le> i \<Longrightarrow> i < width+int ticks \<Longrightarrow>
      reflected_single_run gate ticks source i =
      reflected_single_run gate ticks
        (reflected_clip (width-int ticks-2) (width+int ticks) source) i"
    and "\<And>i. i < 0 \<or> width + int ticks \<le> i \<Longrightarrow>
      reflected_single_run gate ticks source i = 0"
proof -
  show "\<exists>i. 0 \<le> i \<and> i \<le> int ticks \<and>
      reflected_single_run gate ticks source i \<noteq> 0"
    using double_reverse_cone_support[where source=source and j=0 and ticks=ticks, OF first]
    by (simp add: gate_def)
  show "\<exists>i. width-1 \<le> i \<and> i \<le> width+int ticks-1 \<and>
      reflected_single_run gate ticks source i \<noteq> 0"
    using double_reverse_cone_support[where source=source and j="width-1" and ticks=ticks, OF last]
    by (simp add: gate_def algebra_simps)
  show "\<And>i. i < int ticks + 2 \<Longrightarrow> reflected_single_run gate ticks source i =
      reflected_single_run gate ticks (reflected_clip 0 (int ticks+2) source) i"
    by (rule reflected_single_run_locality) (use zero_low in \<open>auto simp: reflected_clip_def\<close>)
  show "\<And>i. width-2 \<le> i \<Longrightarrow> i < width+int ticks \<Longrightarrow>
      reflected_single_run gate ticks source i =
      reflected_single_run gate ticks
        (reflected_clip (width-int ticks-2) (width+int ticks) source) i"
    by (rule reflected_single_run_clip; linarith)
  have zeros: "reflected_single_run gate t (\<lambda>_. 0) i = 0" for t i
    by (induction t arbitrary: i) (simp_all add: gate_def reflected_alternating_gate_def)
  fix i assume out: "i < 0 \<or> width + int ticks \<le> i"
  have "reflected_single_run gate ticks source i =
      reflected_single_run gate ticks (\<lambda>_. 0) i"
    by (rule reflected_single_run_locality)
      (use out zero_low zero_high in \<open>auto; linarith\<close>)
  then show "reflected_single_run gate ticks source i = 0" using zeros by simp
qed

theorem double_reverse_readout_edge_pairs:
  fixes ticks :: nat
  assumes "reflected_wave_trim raw = [a,b] @ middle @ [c,d]"
  defines "physical \<equiv> reflected_wave_physical_readout 2 ticks raw"
  defines "edge \<equiv> if odd ticks then a else d"
  shows "length physical = 4 + length middle + (if odd edge then 1 else 0)"
    and "take 2 physical = (if odd ticks then [d,c] else [a,b])"
    and "take 2 (rev physical) =
      (if odd edge then [0,edge] else if odd ticks then [a,b] else [d,c])"
  using assms(1) by (auto simp: physical_def edge_def reflected_wave_physical_readout_def
    reflected_wave_oriented_def last_append Let_def odd_iff_mod_2_eq_one split: if_splits)

ML \<open>
  val checked = @{thms double_reverse_lsf_value_shared
    reflected_physical_word_one_step double_reverse_physical_word_one_step double_reverse_prefix_fringe_readout
    double_reverse_terminal_edge_cones double_reverse_readout_edge_pairs};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Reflected physical source proof depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped reflected physical source proof" else ();
\<close>

end
