theory Clang_Imported_Relative_Cell
  imports Shared_Carry_Dynamics.Reflected_H_Cells
begin

text \<open>The trusted Clang and typed importer produced this definition.
  Division by zero and signed overflow are excluded by the calling contract.
  Kernel acceptance of this theory is a separate obligation.\<close>

definition clang_cxx_div :: "int \<Rightarrow> int \<Rightarrow> int" where
  "clang_cxx_div a b =
    (if (a < 0) = (b < 0) then abs a div abs b else - (abs a div abs b))"

definition clang_cxx_rem :: "int \<Rightarrow> int \<Rightarrow> int" where
  "clang_cxx_rem a b = a - clang_cxx_div a b * b"

definition clang_imported_relative_cell ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "clang_imported_relative_cell multiplier base left digit right =
    (let left_intermediate = ((multiplier * (clang_cxx_rem digit base)) + (clang_cxx_div left base)); right_intermediate = ((multiplier * (clang_cxx_rem right base)) + (clang_cxx_div digit base)) in ((multiplier * (clang_cxx_rem left_intermediate base)) + (clang_cxx_div right_intermediate base)))"

ML \<open>
  val checked = @{thms clang_cxx_div_def clang_cxx_rem_def clang_imported_relative_cell_def};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted imported relative cell";
\<close>

end
