theory Double_Reverse_Seed1_Readout
  imports Double_Reverse_Seed1_Closure.Double_Reverse_Seed1_Closure
    Double_Reverse_Seed1_Sharpness.Double_Reverse_Seed1_Sharpness
begin

abbreviation anchor_word where
  "anchor_word \<equiv> (reflected_physical_word 2 ^^ 2224) [1]"

lemma anchor_decimal: "reflected_decimal anchor_word"
proof -
  have pad: "reflected_pad_equiv (reflected_me_word 2 2224 (rev [1])) (rev anchor_word)"
    using reflected_wave_padding_equiv[where m=2 and seed="[1]" and t=2224] by simp
  show ?thesis using reflected_readout_pad_decimal[OF pad] by (simp add: list_all_iff)
qed

lemma anchor_ne: "anchor_word \<noteq> []"
  using seed1_width_2224 by auto

lemma anchor_future:
  assumes chain: "guard_reaches 576 True 109 n f n' f' bs rs"
    and near: "guard_subset n' n" and far: "guard_subset f' f"
    and an: "guard_admits (take 122 (rev anchor_word)) n"
    and af: "guard_admits (take 12 anchor_word) f"
  shows "length ((reflected_physical_word 2 ^^ (2224+k)) [1]) =
    1112 + (k div 576) * sum_list bs + sum_list (take (k mod 576) bs) \<and>
    rail_digit True 109 ((reflected_physical_word 2 ^^ (2224+k)) [1]) k = rs ! (k mod 576)"
proof -
  have pos: "0 < (576::nat)" and par: "even (576::nat)" by simp_all
  have n: "guard_admits (if True then rev anchor_word else anchor_word) n"
    using admit_from_take[OF an] by simp
  have f: "guard_admits (if True then anchor_word else rev anchor_word) f"
    using admit_from_take[OF af] by simp
  note result = guard_reaches_all_future[OF pos par chain near far anchor_decimal anchor_ne n f, of k]
  show ?thesis using result by (simp only: add.commute[of 2224 k] funpow_add comp_apply seed1_width_2224)
qed

lemma normalize_period:
  "guard_reaches p True 109 n f n' f' bs rs \<Longrightarrow> p = 576 \<Longrightarrow>
   guard_reaches 576 True 109 n f n' f' bs rs" by simp

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      fun discharge th tactic =
        let val fact = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
            (fn {context,...} => tactic context)
        in Thm.implies_elim th fact end
      val chain = discharge (@{thm normalize_period} OF [@{thm cut109_chain}])
        (fn context => simp_tac context 1)
      val pending = @{thm anchor_future} OF
        [chain,@{thm cut109_near_closes},@{thm cut109_far_closes}]
      fun admit context =
        let val ss = fold Simplifier.add_simp
              @{thms seed1_boundary_instantiated[simplified] decode_b3_list_def decode_b3_def} context
            val pack = Simplifier.add_simp @{thm t_pack_def} context
        in simp_tac ss 1 THEN
          REPEAT_DETERM (resolve_tac context [@{thm admit_cons}] 1 THEN
            SOLVED' (simp_tac pack) 1) THEN
          TRY (resolve_tac context [@{thm admit_nil}] 1 THEN simp_tac context 1) end
      val future = discharge (discharge pending admit) admit
      val _ = if Thm.nprems_of future = 0 andalso null (Thm_Deps.all_oracles [future])
        andalso not (Thm_Deps.has_skip_proof [future]) then ()
        else error "Cut 109 requires an unconditional kernel theorem"
      val (_, result) = Local_Theory.note ((@{binding seed1_cut109_future}, []), [future]) lthy
  in result end
\<close>

definition cut_stream :: "nat \<Rightarrow> nat" where
  "cut_stream k = rail_digit True 109 ((reflected_physical_word 2 ^^ (2224+k)) [1]) k"

lemma cut_period: "cut_stream (k+576) = cut_stream k"
  unfolding cut_stream_def by (simp only: seed1_cut109_future[THEN conjunct2] mod_add_self2)

lemma period_multiple:
  fixes f :: "nat \<Rightarrow> nat"
  assumes p: "\<And>i. f (i+p) = f i" and d: "p dvd m"
  shows "f (k+m) = f k"
proof -
  obtain n where "m = p*n" using d by (auto simp: dvd_def)
  moreover have "f (k+p*n) = f k" by (induction n) (simp_all only: mult_0_right mult_Suc_right add.commute[of p "p * _"] add_0_right add.assoc[symmetric] p)
  ultimately show ?thesis by simp
qed

lemma period_gcd:
  fixes f :: "nat \<Rightarrow> nat"
  assumes "\<And>i. f (i+p) = f i" "\<And>i. f (i+q) = f i"
  shows "\<And>i. f (i+gcd p q) = f i"
  using assms
proof (induction p q rule: gcd_nat_induct)
  case (base m)
  then show ?case by simp
next
  case (step m n)
  have rem: "f (j+m mod n) = f j" for j
  proof -
    have "f (j+m mod n+n*(m div n)) = f (j+m mod n)"
      by (rule period_multiple[where f=f and p=n, OF step.prems(2)]) simp
    then show ?thesis by (simp add: add.assoc mod_mult_div_eq step.prems)
  qed
  show ?case using step.IH[OF step.prems(2) rem] step.hyps(1) by (simp add: gcd_non_0_nat)
qed

lemma proper_factor_576:
  assumes "d dvd (576::nat)" "d < 576"
  shows "d dvd 288 \<or> d dvd 192"
proof -
  obtain q where e: "576 = d*q" using assms by (auto simp: dvd_def)
  have div: "q dvd 576" using e by (metis dvd_triv_right)
  have "2 dvd q \<or> 3 dvd q"
  proof (rule ccontr)
    assume neg: "\<not>(2 dvd q \<or> 3 dvd q)"
    have m2: "q mod 2 = 1" and m3: "q mod 3 = 1 \<or> q mod 3 = 2"
      using neg by presburger+
    have c2: "coprime q 2"
      by (simp add: coprime_iff_gcd_eq_1 gcd_non_0_nat m2)
    have c3: "coprime q 3"
      using m3 by (auto simp: coprime_iff_gcd_eq_1 gcd_non_0_nat)
    have show_factor: "(2::nat)^6 * 3^2 = 576" by (simp add: power_numeral_reduce)
    have "coprime q (2^6 * 3^2)" using c2 c3
      by (auto simp only: coprime_mult_right_iff coprime_power_right_iff)
    then have "coprime q 576" by (simp only: show_factor)
    then have "q=1" using div by (simp add: coprime_iff_gcd_eq_1 gcd_proj1_if_dvd)
    then show False using e assms by simp
  qed
  then show ?thesis
  proof
    assume "2 dvd q"
    then obtain z where "q=2*z" by (auto simp: dvd_def)
    then have "576 = 2*(d*z)" using e by (simp add: ac_simps)
    then show ?thesis by (intro disjI1 dvdI[where k=z]) arith
  next
    assume "3 dvd q"
    then obtain z where "q=3*z" by (auto simp: dvd_def)
    then have "576 = 3*(d*z)" using e by (simp add: ac_simps)
    then show ?thesis by (intro disjI2 dvdI[where k=z]) arith
  qed
qed

lemma cut_split192: "cut_stream (0 + 192) \<noteq> cut_stream 0"
  unfolding cut_stream_def by (simp only: seed1_cut109_future[THEN conjunct2]; simp)

lemma cut_split288: "cut_stream (286 + 288) \<noteq> cut_stream 286"
  unfolding cut_stream_def by (simp only: seed1_cut109_future[THEN conjunct2]; simp)

theorem cut109_primitive:
  assumes p: "\<And>k. cut_stream (k+p) = cut_stream k" and positive: "0 < p"
  shows "576 \<le> p"
proof (rule ccontr)
  assume "\<not>576 \<le> p"
  then have small: "gcd p 576 < 576" using gcd_le1_nat[of p 576] positive by arith
  note g = period_gcd[OF p cut_period]
  show False using proper_factor_576[OF gcd_dvd2 small]
    by (meson period_multiple[where f=cut_stream and p="gcd p 576", OF g] cut_split192 cut_split288)
qed


theorem seed1_cut109_sharp:
  "rail_digit True 109 ((reflected_physical_word 2 ^^ 2223) [1]) 2223 = 7"
  "rail_digit True 109 ((reflected_physical_word 2 ^^ 2799) [1]) 2799 = 9"
proof -
  show "rail_digit True 109 ((reflected_physical_word 2 ^^ 2223) [1]) 2223 = 7"
    using seed1_cut109_previous by (simp add: rail_digit_def)
  have "cut_stream 575 = 9"
    unfolding cut_stream_def by (simp only: seed1_cut109_future[THEN conjunct2]; simp)
  then show "rail_digit True 109 ((reflected_physical_word 2 ^^ 2799) [1]) 2799 = 9"
    by (simp add: cut_stream_def rail_digit_def)
qed

theorem seed1_cut109_least_start:
  assumes period: "\<And>t. start \<le> t \<Longrightarrow>
    rail_digit True 109 ((reflected_physical_word 2 ^^ (t+576)) [1]) (t+576) =
    rail_digit True 109 ((reflected_physical_word 2 ^^ t) [1]) t"
  shows "2224 \<le> start"
proof (rule ccontr)
  assume "\<not> 2224 \<le> start"
  then have "start \<le> 2223" by arith
  then show False using period[of 2223] seed1_cut109_sharp by simp
qed
ML \<open>
  val authorities = @{thms seed1_cut109_future cut_period cut109_primitive seed1_cut109_sharp seed1_cut109_least_start};
  val _ = if null (Thm_Deps.all_oracles authorities) andalso
      not (Thm_Deps.has_skip_proof authorities)
    then () else error "Untrusted cut readout";
  val _ = if
      forall (fn th => Thm.nprems_of th = 0) @{thms seed1_cut109_future cut_period}
    then () else error "Unverified cut authority";
  val (_, args) = strip_comb (HOLogic.dest_Trueprop (Thm.concl_of @{thm cut109_chain}));
  fun word limit t =
    let val xs = map (snd o HOLogic.dest_number) (HOLogic.dest_list t)
    in if length xs = 576 andalso forall (fn n => 0 <= n andalso n <= limit) xs
       then String.concat (map string_of_int xs)
       else error "Malformed cut word" end;
  val payload = "{\"schema\":1,\"seed\":1,\"rail\":\"complementary\",\"cut\":109," ^
    "\"entry_tick\":2224,\"phase_origin\":2224,\"coordinates\":\"one_based_msd_even_lsd_odd\"," ^
    "\"width\":1112,\"period\":576,\"births\":\"" ^ word 1 (nth args 7) ^
    "\",\"digits\":\"" ^ word 9 (nth args 8) ^ "\"}";
  val _ = Export.export @{theory} (Path.explode_binding0 "seed1-cut109-v1.json") [XML.Text payload];
\<close>
end
