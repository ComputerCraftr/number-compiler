theory Double_Reverse_Chunk_Entry
  imports Double_Reverse_Guard_Rules
begin

text \<open>A seed enters through a proved padding relation. The chunk recurrence
and the two physical orientations are shared by every seed. Guard admission
and the physical edge remain separate obligations for each checkpoint.\<close>

fun chunk_pairs :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "chunk_pairs seed 0 = seed"
| "chunk_pairs seed (Suc k) = e_rev3 0 (m_rev3 0 (chunk_pairs seed k) []) []"

lemma chunk_pairs_sound:
  assumes init: "list_all (\<lambda>b. b < 1000) seed"
    "reflected_pad_equiv (decode_b3_list seed) word"
  shows "list_all (\<lambda>b. b < 1000) (chunk_pairs seed k) \<and>
    reflected_pad_equiv (decode_b3_list (chunk_pairs seed k)) (reflected_me_word 2 (2 * k) word)"
  using init
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  have m: "list_all (\<lambda>b. b < 1000) (m_rev3 0 (chunk_pairs seed k) []) \<and>
    reflected_pad_equiv (decode_b3_list (rev (m_rev3 0 (chunk_pairs seed k) [])))
      (reflected_padded_multiply 2 (reflected_me_word 2 (2 * k) word))"
    by (rule m_rev3_pad_step[OF Suc.IH[OF init, THEN conjunct1] Suc.IH[OF init, THEN conjunct2]])
  show ?case using e_rev3_pad_step[OF m[THEN conjunct1] m[THEN conjunct2]] by simp
qed

lemma chunk_half_sound:
  assumes "list_all (\<lambda>b. b < 1000) seed"
    "reflected_pad_equiv (decode_b3_list seed) word"
  shows "list_all (\<lambda>b. b < 1000) (m_rev3 0 (chunk_pairs seed k) []) \<and>
    reflected_pad_equiv (decode_b3_list (rev (m_rev3 0 (chunk_pairs seed k) [])))
      (reflected_padded_multiply 2 (reflected_me_word 2 (2 * k) word))"
  using chunk_pairs_sound[OF assms, of k] m_rev3_pad_step by blast



lemma decode_b3_list_length:
  "length (decode_b3_list bs) = 3 * length bs"
  by (induction bs) (simp_all add: decode_b3_list_def decode_b3_def)

lemma physical_last_from_strip:
  assumes trim: "reflected_trim_high w = w"
    and stripped: "reflected_strip (rev w) = d # ds"
  shows "w \<noteq> []" "last w = d"
proof -
  have ne: "w \<noteq> []" using stripped
    by (auto simp: reflected_strip_def reflected_trim_high_def reflected_trim_low_def)
  have nz: "last w > 0" by (rule trim_high_last_pos[OF trim ne])
  have low: "reflected_trim_low w \<noteq> []"
    using stripped by (cases "dropWhile ((=) 0) w") (auto simp: reflected_strip_def reflected_trim_high_def reflected_trim_low_def)
  have h: "hd (rev (reflected_trim_low w)) = last w"
    by (simp add: hd_rev low reflected_trim_low_last[OF low])
  have eq: "reflected_trim_high (rev w) = rev (reflected_trim_low w)"
    by (simp add: reflected_trim_high_def reflected_trim_low_def)
  have rg: "reflected_trim_low (rev (reflected_trim_low w)) = rev (reflected_trim_low w)"
    using low h nz by (cases "rev (reflected_trim_low w)") (auto simp: reflected_trim_low_def)
  have "hd (reflected_strip (rev w)) = last w"
    unfolding reflected_strip_def by (simp only: eq rg h)
  then show "last w = d" using stripped by simp
  show "w \<noteq> []" by (rule ne)
qed

lemma seed196_initial:
  "list_all (\<lambda>b. b < 1000) [691::nat] \<and>
    reflected_pad_equiv (decode_b3_list [691]) [1,9,6]"
  by (simp add: decode_b3_list_def decode_b3_def reflected_pad_equiv.same)

ML \<open>
  val checked = @{thms chunk_pairs_sound chunk_half_sound seed196_initial decode_b3_list_length physical_last_from_strip};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted chunk entry theorem";
\<close>
end
