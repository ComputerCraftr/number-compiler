theory Double_Reverse_Chunk_Driver
  imports Double_Reverse_Chunk_Entry
begin

lemma chunk_link:
  "chunk_pairs seed k = bs \<Longrightarrow> m_rev3 0 bs [] = mid \<Longrightarrow>
    e_rev3 0 mid [] = nxt \<Longrightarrow> n = Suc k \<Longrightarrow> chunk_pairs seed n = nxt"
  by simp

lemma chunk_half_link:
  "chunk_pairs seed k = bs \<Longrightarrow> m_rev3 0 bs [] = mid \<Longrightarrow>
    m_rev3 0 (chunk_pairs seed k) [] = mid"
  by simp

ML_file "chunk_entry.ML"

ML \<open>
  val checked = @{thms chunk_link chunk_half_link};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Chunk_Driver facts";
\<close>
end
