theory Comma_Symbolic_Weighted_Power
  imports Comma_Symbolic_Writer
begin

text \<open>A dyadic writer retains one action per level. At a cut, its
left elapsed weight is evaluated on the admitted source; the right half
receives the exact left endpoint and the remaining physical index.\<close>

fun comma_symbolic_writer_dyadic ::
  "nat \<Rightarrow> 's comma_symbolic_writer_action \<Rightarrow> 's comma_symbolic_writer_action"
where
  "comma_symbolic_writer_dyadic 0 atom = atom"
| "comma_symbolic_writer_dyadic (Suc k) atom =
    (let half = comma_symbolic_writer_dyadic k atom in comma_symbolic_writer_then half half)"

lemma comma_symbolic_writer_dyadic_sound:
  assumes "comma_symbolic_writer_action_sound value admitted atom"
  shows "comma_symbolic_writer_action_sound value admitted (comma_symbolic_writer_dyadic k atom)"
  by (induction k) (simp_all add: assms Let_def comma_symbolic_writer_then_sound)

lemma comma_symbolic_writer_dyadic_follows:
  assumes sound: "comma_symbolic_writer_action_sound value admitted atom"
    and follows: "comma_symbolic_writer_follows choice admitted atom"
  shows "comma_symbolic_writer_follows choice admitted (comma_symbolic_writer_dyadic k atom)"
proof (induction k)
  case 0
  show ?case using follows by simp
next
  case (Suc k)
  have half: "comma_symbolic_writer_action_sound value admitted (comma_symbolic_writer_dyadic k atom)"
    by (rule comma_symbolic_writer_dyadic_sound[OF sound])
  show ?case
    using comma_symbolic_writer_then_follows[OF half half Suc.IH Suc.IH]
    by (simp only: comma_symbolic_writer_dyadic.simps Let_def)
qed

lemma comma_symbolic_writer_dyadic_advance:
  "comma_writer_advance (comma_symbolic_writer_dyadic k atom) s =
    (comma_writer_advance atom ^^ (2^k)) s"
proof (induction k arbitrary: s)
  case 0
  show ?case by simp
next
  case (Suc k)
  have double: "(2::nat)^Suc k = 2^k+2^k" by (simp add: power_Suc)
  show ?case
    by (simp only: comma_symbolic_writer_dyadic.simps Let_def comma_symbolic_writer_then_def
        comma_symbolic_writer_action.select_convs Suc.IH double funpow_add comp_apply)
qed

theorem comma_symbolic_writer_dyadic_cut_exact:
  assumes sound: "comma_symbolic_writer_action_sound value admitted atom"
    and admitted: "admitted s"
    and bound: "i \<le> comma_writer_duration (comma_symbolic_writer_dyadic k atom) s"
  shows "comma_literal_path i (value s)
      (comma_writer_point (comma_symbolic_writer_dyadic k atom) s i)"
    and "comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k atom) s-i)
      (comma_writer_point (comma_symbolic_writer_dyadic k atom) s i)
      (value ((comma_writer_advance atom ^^ (2^k)) s))"
  using comma_symbolic_writer_checked_cut[OF comma_symbolic_writer_dyadic_sound[OF sound]
      admitted bound]
  by (simp_all only: comma_symbolic_writer_dyadic_advance)

lemma comma_symbolic_writer_positive_dyadic_duration:
  assumes sound: "comma_symbolic_writer_action_sound value admitted atom"
    and positive: "\<And>v. admitted v \<Longrightarrow> 0 < comma_writer_duration atom v"
    and admitted: "admitted s"
  shows "2^k \<le> comma_writer_duration (comma_symbolic_writer_dyadic k atom) s"
  using admitted
proof (induction k arbitrary: s)
  case 0
  then show ?case using positive[OF "0.prems"] by simp
next
  case (Suc k)
  let ?half = "comma_symbolic_writer_dyadic k atom"
  have half: "comma_symbolic_writer_action_sound value admitted ?half"
    by (rule comma_symbolic_writer_dyadic_sound[OF sound])
  have middle: "admitted (comma_writer_advance ?half s)"
    using half Suc.prems unfolding comma_symbolic_writer_action_sound_def by blast
  have "2^k + 2^k \<le> comma_writer_duration ?half s +
      comma_writer_duration ?half (comma_writer_advance ?half s)"
    by (rule add_mono[OF Suc.IH[OF Suc.prems] Suc.IH[OF middle]])
  moreover have "(2::nat)^Suc k = 2^k+2^k" by (simp add: power_Suc)
  ultimately show ?case
    by (simp only: comma_symbolic_writer_dyadic.simps Let_def
      comma_symbolic_writer_then_def comma_symbolic_writer_action.select_convs)
qed

theorem comma_symbolic_writer_covered_position:
  assumes sound: "comma_symbolic_writer_action_sound value admitted atom"
    and positive: "\<And>v. admitted v \<Longrightarrow> 0 < comma_writer_duration atom v"
    and admitted: "admitted s"
    and index: "i \<le> 2^k"
  shows "comma_literal_path i (value s)
      (comma_writer_point (comma_symbolic_writer_dyadic k atom) s i)"
    and "comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k atom) s-i)
      (comma_writer_point (comma_symbolic_writer_dyadic k atom) s i)
      (value ((comma_writer_advance atom ^^ (2^k)) s))"
proof -
  have duration: "2^k \<le> comma_writer_duration (comma_symbolic_writer_dyadic k atom) s"
    by (rule comma_symbolic_writer_positive_dyadic_duration[OF sound _ admitted], rule positive)
  have within: "i \<le> comma_writer_duration (comma_symbolic_writer_dyadic k atom) s"
    by (rule le_trans[OF index duration])
  show "comma_literal_path i (value s)
      (comma_writer_point (comma_symbolic_writer_dyadic k atom) s i)"
    by (rule comma_symbolic_writer_dyadic_cut_exact(1)[OF sound admitted within])
  show "comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k atom) s-i)
      (comma_writer_point (comma_symbolic_writer_dyadic k atom) s i)
      (value ((comma_writer_advance atom ^^ (2^k)) s))"
    by (rule comma_symbolic_writer_dyadic_cut_exact(2)[OF sound admitted within])
qed

ML \<open>
  val checked = @{thms comma_symbolic_writer_dyadic_sound comma_symbolic_writer_dyadic_follows
    comma_symbolic_writer_dyadic_advance comma_symbolic_writer_dyadic_cut_exact
    comma_symbolic_writer_positive_dyadic_duration comma_symbolic_writer_covered_position};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in dyadic writer";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped dyadic writer proof" else ();
\<close>

end
