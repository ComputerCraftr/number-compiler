theory Comma_Sector_Response
  imports Comma_Decade_Orbit.Comma_Decade_Masks Comma_Fast_Sector.Comma_Sector_Alphabet
begin

text \<open>A sector response branches on the short cyclotomic phase, never on
all 924 absolute phases. Leaves retain the exact round outcome, including the
raw crossing offset and exponent delta. Orbit projection is a later consumer.
The recursion budget here bounds the at most nine sectors inside ONE decade;
it is not a bound on the number of decades before termination.\<close>

datatype comma_sector_response =
    Comma_Response_Leaf comma_round_result
  | Comma_Response_Phases nat nat nat "comma_sector_response list"

primrec comma_response_value ::
  "nat \<Rightarrow> comma_sector_response \<Rightarrow> comma_round_result" where
  "comma_response_value r (Comma_Response_Leaf result)=result"
| "comma_response_value r (Comma_Response_Phases f delta x children)=
    (let k=comma_entry_alphabet_phase f r delta x in
      if k<length children then map (comma_response_value r) children ! k
      else Comma_Round_Invalid)"

text \<open>Select the demanded child before recursion. The primitive-recursion
specification uses map to express the recursive calls, but executable consumers
must not evaluate unselected siblings. Missing-child admission stays Invalid.\<close>

declare comma_response_value.simps(2) [simp del, code drop]
declare comma_response_value.simps(1) [code]

lemma comma_response_value_selected [simp, code]:
  "comma_response_value r (Comma_Response_Phases f delta x children)=
    (let k=comma_entry_alphabet_phase f r delta x in
      if k<length children then comma_response_value r (children!k)
      else Comma_Round_Invalid)"
  by (cases "comma_entry_alphabet_phase f r delta x<length children")
    (simp_all only: comma_response_value.simps(2) Let_def if_True if_False nth_map)

lemma comma_response_value_missing_child:
  assumes "length children\<le>comma_entry_alphabet_phase f r delta x"
  shows "comma_response_value r (Comma_Response_Phases f delta x children)=
    Comma_Round_Invalid"
  using assms by (simp only: comma_response_value_selected Let_def; simp)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_response_value_selected comma_response_value_missing_child}) then ()
    else error "Sector response construction depends on an oracle";
\<close>
end
