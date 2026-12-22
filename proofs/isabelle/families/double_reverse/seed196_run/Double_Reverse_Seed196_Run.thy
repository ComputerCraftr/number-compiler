theory Double_Reverse_Seed196_Run
  imports Double_Reverse_Seed196_Check.Double_Reverse_Seed196_Check
begin

text \<open>Check a contiguous interval as a single transition. Carry the
current finite cover forward, and stop at the first split. An interval
may be split at any block without adding an intermediate assumption.\<close>

fun rail4_run :: "nat \<Rightarrow> nat \<Rightarrow> rail4_lists \<Rightarrow> rail4_lists option" where
  "rail4_run 0 k U = Some U"
| "rail4_run (Suc n) k U =
     (if rail4_agrees U then rail4_run n (Suc k) (rail4_next k U) else None)"

lemma rail4_run_sound:
  assumes "rail4_run n k U = Some V"
  shows "rail4_cert k n U V"
  using assms
proof (induction n arbitrary: k U)
  case 0 then show ?case by (simp add: rail4_cert_def)
next
  case (Suc n)
  have good: "rail4_agrees U" and tail: "rail4_run n (Suc k) (rail4_next k U) = Some V"
    using Suc.prems by (auto split: if_splits)
  have one: "rail4_cert k 1 U (rail4_next k U)" by (rule rail4_unit[OF good refl])
  have rest: "rail4_cert (k+1) n (rail4_next k U) V"
    using Suc.IH[OF tail] by simp
  show ?case using rail4_append[OF one rest] by simp
qed

lemma rail4_run_split:
  "rail4_run (m+n) k U = Option.bind (rail4_run m k U) (rail4_run n (k+m))"
  by (induction m arbitrary: k U) (simp_all split: if_splits)

definition rail4_closed where
  "rail4_closed = (case rail4_run 192 0 rail4_initial of None \<Rightarrow> False
    | Some V \<Rightarrow> rail4_included V)"

lemma rail4_closed_sound:
  assumes "rail4_closed" "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof -
  obtain V where run: "rail4_run 192 0 rail4_initial = Some V" and inc: "rail4_included V"
    using assms(1) unfolding rail4_closed_def by (cases "rail4_run 192 0 rail4_initial") auto
  show ?thesis by (rule seed196_checked_return[OF rail4_run_sound[OF run] inc assms(2)])
qed

declare rail4_initial_def[code] rail4_digits_def[code]

lemma rail4_entry_step:
  "case rail4_run 1 0 rail4_initial of None \<Rightarrow> False | Some V \<Rightarrow> rail4_agrees V"
  by code_simp

ML \<open>
 val checked = @{thms rail4_run_sound rail4_run_split rail4_closed_sound rail4_entry_step};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted run";
\<close>
end
