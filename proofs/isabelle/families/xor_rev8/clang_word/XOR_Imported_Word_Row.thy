theory XOR_Imported_Word_Row
  imports XOR_Reverse_Octal_Carry_Sync.XOR_Reverse_Octal_Carry_Sync
    XOR_Reverse_Octal.XOR_Reverse_Octal
begin

unbundle bit_operations_syntax
hide_const (open) mask

text \<open>The two definitions are emitted from the authenticated typed Clang
AST. Their source language uses unsigned 64-bit product operations and an
unsigned 32-bit outlet cast. They do not prove caller or native refinement.\<close>
definition clang_xor_word_digits :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "clang_xor_word_digits source reflected mode inlet mask = ((source XOR ((((mode * reflected) mod 2^64) + inlet) mod 2^64)) AND mask)"

definition clang_xor_word_outlet :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "clang_xor_word_outlet reflected mode inlet bits = ((((((mode * reflected) mod 2^64) + inlet) mod 2^64) div 2^bits) mod 2^32)"

ML \<open>
  val checked = @{thms clang_xor_word_digits_def clang_xor_word_outlet_def};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted imported XOR definitions";
\<close>

end
