theory Double_Reverse_Rail_Guard_Prefix
  imports Double_Reverse_Rail_Prefix_Driver.Double_Reverse_Rail_Prefix_Driver
begin

text \<open>One already checked overlap guard can fix a whole prefix when
every retained bucket has a unique leading digit. This checks the guard
itself, not a further list of phase frames.\<close>

definition guard_fixed_heads where
  "guard_fixed_heads k g \<longleftrightarrow>
    k \<le> length g \<and>
    list_all (\<lambda>bucket. \<forall>a \<in> set bucket. \<forall>b \<in> set bucket. t_d0 a = t_d0 b)
      (take k g)"

lemma guard_fixed_heads_prefix:
  assumes fixed: "guard_fixed_heads k g"
    and xdec: "reflected_decimal xs" and ydec: "reflected_decimal ys"
    and xadmit: "guard_admits xs g" and yadmit: "guard_admits ys g"
  shows "take k xs = take k ys"
proof -
  have kg: "k \<le> length g" and heads:
    "list_all (\<lambda>bucket. \<forall>a \<in> set bucket. \<forall>b \<in> set bucket. t_d0 a = t_d0 b)
      (take k g)"
    using fixed unfolding guard_fixed_heads_def by auto
  have lens: "length g + 2 \<le> length xs" "length g + 2 \<le> length ys"
    using xadmit yadmit unfolding guard_admits_def by auto
  show ?thesis
  proof (rule nth_equalityI)
    have "k \<le> length xs" "k \<le> length ys" using kg lens by arith+
    then show "length (take k xs) = length (take k ys)" by simp
  next
    fix i assume idx: "i < length (take k xs)"
    have ik: "i < k" using idx by simp
    have ig: "i < length g" using ik kg by arith
    have xi: "i+2 < length xs" and yi: "i+2 < length ys" using ig lens by arith+
    have xin: "word_triple xs i \<in> set (g ! i)"
      using xadmit ig unfolding guard_admits_def by blast
    have yin: "word_triple ys i \<in> set (g ! i)"
      using yadmit ig unfolding guard_admits_def by blast
    have pos: "i < length (take k g)" using ik ig by simp
    have member: "g ! i \<in> set (take k g)" using nth_mem[OF pos] ik by simp
    have fixed_i: "\<forall>a \<in> set (g ! i). \<forall>b \<in> set (g ! i). t_d0 a = t_d0 b"
      using heads member unfolding list_all_iff by blast
    have equal: "t_d0 (word_triple xs i) = t_d0 (word_triple ys i)"
      using fixed_i xin yin by blast
    have xd: "t_d0 (word_triple xs i) = xs ! i"
      using word_triple_unpack(2)[OF dec_nth3[OF xdec xi]] by (simp only: word_triple_def)
    have yd: "t_d0 (word_triple ys i) = ys ! i"
      using word_triple_unpack(2)[OF dec_nth3[OF ydec yi]] by (simp only: word_triple_def)
    show "take k xs ! i = take k ys ! i" using idx ik equal xd yd by simp
  qed
qed

lemma rail_guard_return_unique:
  assumes chain: "guard_reaches 384 False 151 near far near' far' bs rs"
    and near: "guard_subset near' near" and far: "guard_subset far' far"
    and dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and an: "guard_admits w near" and af: "guard_admits (rev w) far"
    and fixed: "guard_fixed_heads 150 near"
  shows "take 150 ((reflected_physical_word 2 ^^ 384) w) = take 150 w"
proof -
  have pos: "0 < (384::nat)" and parity: "even (384::nat)" by simp_all
  have an': "guard_admits (if False then rev w else w) near"
    and af': "guard_admits (if False then w else rev w) far"
    using an af by simp_all
  note cyc = guard_reaches_iterate_cycles[OF pos parity chain near far dec ne an' af', of 1]
  have outdec: "reflected_decimal ((reflected_physical_word 2 ^^ 384) w)"
    and outadmit: "guard_admits ((reflected_physical_word 2 ^^ 384) w) near"
    using cyc by (simp_all add: Let_def)
  show ?thesis by (rule guard_fixed_heads_prefix[OF fixed outdec dec outadmit an])
qed

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    fun discharge th tactic =
      let val fact = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
            (fn {context,...} => tactic context)
      in Thm.implies_elim th fact end
    val chain = discharge (@{thm normalize_period} OF [@{thm cut151_chain}])
      (fn context => simp_tac context 1)
    val pending = @{thm rail_guard_return_unique} OF
      [chain,@{thm cut151_near_closes},@{thm cut151_far_closes},
       @{thm anchor_decimal},@{thm anchor_ne}]
    fun admit rule context =
      let
        val ss = fold Simplifier.add_simp
          @{thms nested_boundaries(1,2)[simplified] decode_b3_list_def decode_b3_def} context
        val pack = Simplifier.add_simp @{thm t_pack_def} context
      in resolve_tac context [rule] 1 THEN
        simp_tac ss 1 THEN
        REPEAT_DETERM (resolve_tac context [@{thm admit_cons}] 1 THEN
          SOLVED' (simp_tac pack) 1) THEN
        TRY (resolve_tac context [@{thm admit_nil}] 1 THEN simp_tac context 1) end

    fun admission th rule =
      Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
        (fn {context,...} => admit rule context)
    val near = admission pending @{thm admit_from_take[where n=161]}
    val with_near = Thm.implies_elim pending near
    val far = admission with_near @{thm admit_from_take[where n=12]}
    val with_admissions = Thm.implies_elim with_near far
    val result = discharge with_admissions (fn context =>
      simp_tac (context |> Simplifier.add_simps
        @{thms guard_fixed_heads_def t_d0_def list_all_iff}) 1)
    val _ = if Thm.nprems_of result = 0 andalso null (Thm_Deps.all_oracles [result])
      andalso not (Thm_Deps.has_skip_proof [result]) then ()
      else error "Untrusted fixed guard prefix return"
    val (_, bound) = Local_Theory.note
      ((@{binding rail_151_guard_inputs},[]),[chain,near,far]) lthy
  in #2 (Local_Theory.note ((@{binding seed196_guard_prefix_return},[]),[result]) bound) end
\<close>

corollary rail_151_prefix_return:
  "rail_151_prefix 384 = rail_151_prefix 0"
proof -
  have row: "rail_151_row 384 = (reflected_physical_word 2 ^^ 384) nested_origin"
    by (simp only: add.commute[of 3005 384] funpow_add comp_apply)
  have parity: "even (384::nat)" "even (0::nat)" by simp_all
  show ?thesis using seed196_guard_prefix_return
    by (simp only: rail_151_prefix_def parity if_True row add.right_neutral)
qed

corollary rail_151_source_driver_closed:
  "rail_151_prefix (Suc p mod 384) =
    (if even p then
      if p mod 4 = 2 then 1 # take (150-1) (aperture_row (rail_151_prefix p) 0 True)
      else aperture_row (rail_151_prefix p) (5 * threshold5_digit (rail_151_digit p)) True
     else aperture_row (rail_151_prefix p) 0 False)"
  by (rule rail_151_source_driver[OF rail_151_prefix_return])

ML \<open>
  val checked = @{thms guard_fixed_heads_prefix rail_guard_return_unique
    seed196_guard_prefix_return rail_151_prefix_return rail_151_source_driver_closed};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted rail guard prefix";
\<close>

end
