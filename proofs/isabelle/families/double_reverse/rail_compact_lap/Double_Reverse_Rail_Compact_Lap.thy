theory Double_Reverse_Rail_Compact_Lap
  imports Double_Reverse_Rail_Source_Return.Double_Reverse_Rail_Source_Return
begin

text \<open>A bounded run stores a finite list of buckets at each step and
returns only its terminal state.  It checks stable-right feedback as it goes;
it neither records an occurrence table nor assumes later physical laps.\<close>

type_synonym rail_compact_state = "nat list \<times> nat list list list"

definition rail_compact_view :: "rail_compact_state \<Rightarrow> rail_source_state" where
  "rail_compact_view s = (fst s, (!) (snd s))"

definition rail_compact_step where
  "rail_compact_step cut count right grow s =
    (let result = rail_source_step cut count right grow (rail_compact_view s)
     in (fst result, map (remdups \<circ> snd result) [0..<count]))"

definition rail_compact_ready where
  "rail_compact_ready count right grow (s :: rail_compact_state) \<longleftrightarrow>
    length (snd s) = count \<and>
    (right \<and> \<not> grow \<longrightarrow> rail_source_feedback (rail_compact_view s))"

fun rail_compact_run where
  "rail_compact_run cut count right grow j 0 s = Some s"
| "rail_compact_run cut count right grow j (Suc n) s =
    (if rail_compact_ready count (right j) (grow j) s then
       rail_compact_run cut count right grow (Suc j) n
         (rail_compact_step cut count (right j) (grow j) s)
     else None)"

lemma rail_compact_step_view:
  "rail_compact_view (rail_compact_step cut count right grow s) =
    rail_source_compact count (rail_source_step cut count right grow (rail_compact_view s))"
  by (simp add: rail_compact_view_def rail_compact_step_def rail_source_compact_def Let_def)

lemma rail_compact_run_add:
  "rail_compact_run cut count right grow j (m+n) s =
    Option.bind (rail_compact_run cut count right grow j m s)
      (\<lambda>middle. rail_compact_run cut count right grow (j+m) n middle)"
  by (induction m arbitrary: j s) (auto simp: add.assoc split: if_splits)

lemma rail_compact_run_checked_prefix:
  assumes finished: "rail_compact_run cut count right grow 0 period initial = Some terminal"
    and before: "j < period"
  obtains current where
    "rail_compact_run cut count right grow 0 j initial = Some current"
    "rail_compact_ready count (right j) (grow j) current"
    "rail_compact_run cut count right grow 0 (Suc j) initial =
      Some (rail_compact_step cut count (right j) (grow j) current)"
proof -
  have split: "period = j + Suc (period - Suc j)" using before by arith
  have run: "rail_compact_run cut count right grow 0 (j + Suc (period - Suc j)) initial = Some terminal"
    using finished by (subst split[symmetric]) assumption
  obtain current where prefix:
      "rail_compact_run cut count right grow 0 j initial = Some current"
    and rest: "rail_compact_run cut count right grow j (Suc (period - Suc j)) current = Some terminal"
    using run unfolding rail_compact_run_add by (cases "rail_compact_run cut count right grow 0 j initial") auto
  have ready: "rail_compact_ready count (right j) (grow j) current"
    using rest by (auto split: if_splits)
  have next_split: "rail_compact_run cut count right grow 0 (j+1) initial =
      Option.bind (rail_compact_run cut count right grow 0 j initial)
        (\<lambda>middle. rail_compact_run cut count right grow j 1 middle)"
    by (simp only: rail_compact_run_add add_0)
  have successor: "rail_compact_run cut count right grow 0 (Suc j) initial =
      Some (rail_compact_step cut count (right j) (grow j) current)"
    using next_split prefix ready by simp
  show thesis by (rule that[OF prefix ready successor])
qed

theorem rail_compact_laps:
  fixes word :: "nat \<Rightarrow> nat list" and right grow :: "nat \<Rightarrow> bool"
  assumes pos: "0 < cut" "0 < count" "0 < period"
    and physical: "\<And>n. word (Suc n) = reflected_physical_word 2 (word n)"
    and dec: "\<And>n. reflected_decimal (word n)"
    and room: "\<And>n. cut + count + 4 < length (word n)"
    and width: "\<And>n. right (n mod period) \<Longrightarrow> length (word (Suc n)) =
      (if grow (n mod period) then Suc (length (word n)) else length (word n))"
    and entry: "rail_coupled cut count (snd (rail_compact_view initial))
      (fst (rail_compact_view initial)) (if right 0 then word 0 else rev (word 0))"
    and flip: "\<And>j. j < period \<Longrightarrow> right (Suc j mod period) = (\<not> right j)"
    and finished: "rail_compact_run cut count right grow 0 period initial = Some terminal"
    and wrap: "fst terminal = fst initial"
    and cover: "list_all (\<lambda>i. set (snd terminal ! i) \<subseteq> set (snd initial ! i)) [0..<count]"
  shows "rail_coupled cut count
    (snd (rail_compact_view (the (rail_compact_run cut count right grow 0 (n mod period) initial))))
    (fst (rail_compact_view (the (rail_compact_run cut count right grow 0 (n mod period) initial))))
    (if right (n mod period) then word n else rev (word n))"
proof -
  let ?state = "\<lambda>j. rail_compact_view (the (rail_compact_run cut count right grow 0 j initial))"
  have checked: "\<exists>current. rail_compact_run cut count right grow 0 j initial = Some current \<and>
      rail_compact_ready count (right j) (grow j) current \<and>
      rail_compact_run cut count right grow 0 (Suc j) initial =
        Some (rail_compact_step cut count (right j) (grow j) current)" if "j < period" for j
    using rail_compact_run_checked_prefix[OF finished that] by blast
  have feedback: "rail_source_feedback (?state j)" if j: "j < period" "right j" "\<not> grow j" for j
  proof -
    obtain current where current: "rail_compact_run cut count right grow 0 j initial = Some current"
      and ready: "rail_compact_ready count (right j) (grow j) current"
      using checked[OF j(1)] by blast
    show ?thesis using ready j current by (simp add: rail_compact_ready_def)
  qed
  have prefix: "fst (?state (Suc j)) = fst (rail_source_step cut count (right j) (grow j) (?state j))"
      if "j < period" for j
    using checked[OF that] by (auto simp: rail_compact_step_view rail_source_compact_prefix)
  have image: "set (snd (rail_source_step cut count (right j) (grow j) (?state j)) i)
      \<subseteq> set (snd (?state (Suc j)) i)" if "j < period" "i < count" for j i
    using checked[OF that(1)] rail_source_compact_image[OF that(2), of "rail_source_step cut count (right j) (grow j) (?state j)"]
    by (auto simp: rail_compact_step_view)
  have cycle: "fst (?state period) = fst (?state 0)"
    using finished wrap by (simp add: rail_compact_view_def)
  have inclusion: "set (snd (?state period) i) \<subseteq> set (snd (?state 0) i)" if "i < count" for i
    using finished cover that by (auto simp: rail_compact_view_def list_all_iff)
  have start: "rail_coupled cut count (snd (?state 0)) (fst (?state 0))
      (if right 0 then word 0 else rev (word 0))"
    using entry by simp
  show ?thesis
    by (rule rail_source_laps[where state="?state", OF pos physical dec room width start
          flip feedback prefix image cycle inclusion])
qed

ML \<open>
  val checked = @{thms rail_compact_step_view rail_compact_run_add
    rail_compact_run_checked_prefix rail_compact_laps};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted compact rail lap";
\<close>
end
