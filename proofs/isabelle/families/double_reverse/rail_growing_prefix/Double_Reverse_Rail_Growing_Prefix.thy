theory Double_Reverse_Rail_Growing_Prefix
  imports Double_Reverse_Rail_Coupled.Double_Reverse_Rail_Coupled
begin

text \<open>One growing physical step in the right-moving chart. The width
premise is a physical fact, not a claim that every seed grows at this phase.\<close>

lemma rail_growing_prefix:
  assumes dec: "reflected_decimal w" and positive: "0 < cut" and room: "cut \<le> length w"
    and growing: "length (reflected_physical_word 2 w) = Suc (length w)"
  shows "take cut (rev (reflected_physical_word 2 w)) =
    1 # take (cut-1) (aperture_row (take cut w) 0 True)"
proof -
  let ?body = "fst (decimal_block_run 2 (rev w) 0)"
  let ?c = "snd (decimal_block_run 2 (rev w) 0)"
  have ne: "w \<noteq> []" using positive room by auto
  have rdec: "reflected_decimal (rev w)" using dec by (simp add: list_all_iff)
  have rne: "rev w \<noteq> []" using ne by simp
  have blen: "length ?body = length w" by (simp add: reflected_digit_pass_length)
  have cbound: "?c < 2"
    using decimal_block_run_snd[OF rdec rne, of False]
    by (simp add: t_carry_def decimal_double_bit_def)
  have raw: "reflected_physical_word 2 w = reflected_trim_high (?body @ [?c])"
    by (simp add: reflected_physical_word_def reflected_padded_multiply_def Let_def)
  have cnonzero: "?c \<noteq> 0"
  proof
    assume zero: "?c = 0"
    have trimmed: "length (reflected_trim_high (?body @ [0])) \<le> length ?body"
      using length_dropWhile_le[of "(=) (0::nat)" "rev ?body"]
      by (simp add: reflected_trim_high_def)
    have at_most: "length (reflected_physical_word 2 w) \<le> length w"
      using trimmed by (simp only: raw zero blen)
    show False using growing at_most by arith
  qed
  have carry: "?c = 1" using cbound cnonzero by arith
  have physical: "reflected_physical_word 2 w = ?body @ [1]"
    using raw carry by (simp add: reflected_trim_high_def)
  have short: "cut-1 \<le> length w" using room by arith
  have tail: "take (cut-1) (rev ?body) =
      take (cut-1) (aperture_row (take cut w) 0 True)"
  proof (rule nth_equalityI)
    show "length (take (cut-1) (rev ?body)) =
        length (take (cut-1) (aperture_row (take cut w) 0 True))"
      using room short blen by (simp add: aperture_row_def)
  next
    fix i :: nat assume ix: "i < length (take (cut-1) (rev ?body))"
    have small: "i < cut-1" using ix by simp
    have wi: "Suc i < length w" using small room by arith
    let ?j = "length w - Suc i"
    have jb: "?j < length (rev w)" using wi by (simp; arith)
    have jp: "0 < ?j" using wi by arith
    have jnz: "?j \<noteq> 0" using jp by simp
    have ibody: "i < length ?body" using small room blen by arith
    have inv: "length w - Suc ?j = i"
      "length w - Suc (?j-1) = Suc i" using wi by arith+
    note digit = decimal_block_run_nth[OF rdec jb, of False]
    have body_digit: "rev ?body ! i = (2*w!i + t_carry (w ! Suc i)) mod 10"
      using digit ibody blen jnz inv by (simp add: rev_nth)
    show "take (cut-1) (rev ?body) ! i =
        take (cut-1) (aperture_row (take cut w) 0 True) ! i"
      using body_digit small room
      by (simp add: aperture_row_def aperture_carry_def double_reverse_first_pass_cell_def
        threshold5_digit_def t_carry_def decimal_double_bit_def nth_take nth_map)
  qed
  show ?thesis using physical tail positive by (cases cut) simp_all
qed

text \<open>The first positive-base aperture window uses the final prefix
digit as its actual inlet. No choice is made for any later free exterior.\<close>

lemma rail_growing_first_window:
  assumes dec: "reflected_decimal w" and positive: "0 < cut"
    and room: "cut + 5 \<le> length w"
    and growing: "length (reflected_physical_word 2 w) = Suc (length w)"
    and prefix: "prefix = take cut w"
  shows "seed37_five_window (rev (reflected_physical_word 2 w)) cut =
    aperture_carry (last prefix) (hd (seed37_five_window w cut)) #
      take 4 (aperture_row (seed37_five_window w cut) 0 True)"
proof -
  have plen: "length prefix = cut" using prefix room by simp
  have pne: "prefix \<noteq> []" using plen positive by auto
  have prior: "w ! (cut-1) = last prefix"
    using prefix plen positive by (subst last_conv_nth[OF pne]) (simp add: nth_take)
  have cut_lt: "cut < length w" using room by arith
  have head: "w ! cut = hd (seed37_five_window w cut)"
    using cut_lt by (simp add: seed37_five_window_def hd_take hd_drop_conv_nth)
  have width: "0 < (5::nat)" by simp
  show ?thesis using aperture_physical_growing_right_window[OF dec positive width room growing]
      prior head by (simp add: seed37_five_window_def)
qed

ML \<open>
  val checked = @{thms rail_growing_prefix rail_growing_first_window};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted growing rail prefix";
\<close>

end
