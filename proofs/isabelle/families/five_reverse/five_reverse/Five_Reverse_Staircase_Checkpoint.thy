theory Five_Reverse_Staircase_Checkpoint
  imports Main
begin

definition backward :: "nat list \<Rightarrow> nat list" where
  "backward word = (let a = tl word @ [hd word]; b = map (\<lambda>x. 9-x) (rev a)
    in map (\<lambda>i. b!i div 2 + 5*(b!((i+1) mod 10) mod 2)) [0..<10])"

fun backward_power :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "backward_power 0 word = word"
| "backward_power (Suc n) word = backward_power n (backward word)"

lemma checkpoint:
  "backward_power 64 [0,1,2,3,4,5,6,7,8,9] = [2,9,0,7,5,1,3,5,2,2]"
  by code_simp

ML \<open>
  val checked = @{thms checkpoint};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then () else error "unchecked checkpoint";
\<close>
end
