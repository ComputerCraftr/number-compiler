theory Rail_RUP_Nested_Miter
  imports Rail_RUP_Selector
begin

text \<open>Shape of the finite boundary miter: 256 fixed commitment units,
  one domain selecting a violated relation, then one domain and its negative
  pair clauses per relation. The exact correspondence to serialized input and
  to source words remains an independent premise.\<close>

definition rail_commitment_units :: "bool list \<Rightarrow> rup_db" where
  "rail_commitment_units bits = map (\<lambda>i. [(Suc i, bits ! i)]) [0..<256]"

definition rail_miter_blocks :: "(nat list \<times> (nat \<times> nat) list) list \<Rightarrow> rup_db" where
  "rail_miter_blocks blocks = concat (map (\<lambda>(xs, ps).
    rup_domain xs @ rup_forbidden_pairs ps) blocks)"

definition rail_nested_miter :: "bool list \<Rightarrow> nat list \<Rightarrow>
    (nat list \<times> (nat \<times> nat) list) list \<Rightarrow> rup_db" where
  "rail_nested_miter bits bad blocks = rail_commitment_units bits @
    rup_domain bad @ rail_miter_blocks blocks"

definition rail_escape_value :: "bool list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    nat set \<Rightarrow> nat \<Rightarrow> bool" where
  "rail_escape_value bits bad selected chosen n =
    (if n \<le> 256 then bits ! (n - 1)
     else if n \<in> set bad then n = selected else n \<in> chosen)"

lemma rail_commitment_model:
  "rup_model (rail_escape_value bits bad selected chosen) (rail_commitment_units bits)"
  unfolding rup_model_def rup_false_def rup_true_def rail_commitment_units_def
    rail_escape_value_def
  by auto

lemma rail_bad_domain_model:
  assumes member: "selected \<in> set bad"
    and bounds: "\<And>x. x \<in> set bad \<Longrightarrow> 256 < x"
  shows "rup_model (rail_escape_value bits bad selected chosen) (rup_domain bad)"
proof (rule rup_domain_model[OF member])
  fix x
  assume xb: "x \<in> set bad"
  then show "rail_escape_value bits bad selected chosen x \<longleftrightarrow> x = selected"
    using bounds[OF xb] by (simp add: rail_escape_value_def)
qed

lemma rail_blocks_model:
  assumes bounds: "\<And>xs ps x. (xs,ps) \<in> set blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> 256 < x"
    and separate: "\<And>xs ps x. (xs,ps) \<in> set blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<notin> set bad"
    and unique: "\<And>xs ps. (xs,ps) \<in> set blocks \<Longrightarrow> \<exists>!x. x \<in> set xs \<and> x \<in> chosen"
    and bad_bounds: "\<And>x. x \<in> set bad \<Longrightarrow> 256 < x"
    and typed: "\<And>xs ps x y. (xs,ps) \<in> set blocks \<Longrightarrow> (x,y) \<in> set ps \<Longrightarrow> x \<in> set bad \<and> y \<in> set xs"
    and escape: "\<And>xs ps y. (xs,ps) \<in> set blocks \<Longrightarrow> y \<in> chosen \<Longrightarrow> (selected,y) \<notin> set ps"
  shows "rup_model (rail_escape_value bits bad selected chosen) (rail_miter_blocks blocks)"
proof -
  let ?v = "rail_escape_value bits bad selected chosen"
  have each: "\<And>xs ps. (xs,ps) \<in> set blocks \<Longrightarrow>
      rup_model ?v (rup_domain xs @ rup_forbidden_pairs ps)"
  proof -
    fix xs ps
    assume block: "(xs,ps) \<in> set blocks"
    obtain a where a: "a \<in> set xs" "a \<in> chosen"
      and only: "\<And>x. x \<in> set xs \<Longrightarrow> x \<in> chosen \<Longrightarrow> x = a"
      using unique[OF block] by blast
    have choice_val: "\<And>x. x \<in> set xs \<Longrightarrow> ?v x \<longleftrightarrow> x = a"
    proof -
      fix x
      assume mem: "x \<in> set xs"
      have "?v x \<longleftrightarrow> x \<in> chosen"
        using bounds[OF block mem] separate[OF block mem] by (simp add: rail_escape_value_def)
      then show "?v x \<longleftrightarrow> x = a" using only[OF mem] a(2) by blast
    qed
    have safe: "\<And>x y. (x,y) \<in> set ps \<Longrightarrow> \<not> (?v x \<and> ?v y)"
    proof -
      fix x y
      assume pair: "(x,y) \<in> set ps"
      have xy: "x \<in> set bad" "y \<in> set xs" using typed[OF block pair] by auto
      have xv: "?v x \<longleftrightarrow> x = selected"
        using xy(1) bad_bounds[OF xy(1)] by (simp add: rail_escape_value_def)
      have yv: "?v y \<longleftrightarrow> y \<in> chosen"
        using bounds[OF block xy(2)] separate[OF block xy(2)]
        by (simp add: rail_escape_value_def)
      show "\<not> (?v x \<and> ?v y)" using escape[OF block] pair xv yv by blast
    qed
    show "rup_model ?v (rup_domain xs @ rup_forbidden_pairs ps)"
      using rup_domain_model[OF a(1) choice_val] rup_forbidden_pairs_model[OF safe]
      unfolding rup_model_def by auto
  qed
  show ?thesis using each unfolding rail_miter_blocks_def rup_model_def
    by (auto split: prod.splits)
qed

theorem rail_refutation_excludes_escape:
  assumes checked: "rup_refutation (rail_nested_miter bits bad blocks) lines"
    and member: "selected \<in> set bad"
    and bad_bounds: "\<And>x. x \<in> set bad \<Longrightarrow> 256 < x"
    and bounds: "\<And>xs ps x. (xs,ps) \<in> set blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> 256 < x"
    and separate: "\<And>xs ps x. (xs,ps) \<in> set blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<notin> set bad"
    and unique: "\<And>xs ps. (xs,ps) \<in> set blocks \<Longrightarrow> \<exists>!x. x \<in> set xs \<and> x \<in> chosen"
    and typed: "\<And>xs ps x y. (xs,ps) \<in> set blocks \<Longrightarrow> (x,y) \<in> set ps \<Longrightarrow> x \<in> set bad \<and> y \<in> set xs"
  shows "\<exists>xs ps y. (xs,ps) \<in> set blocks \<and> y \<in> chosen \<and> (selected,y) \<in> set ps"
proof (rule ccontr)
  assume no_pair: "\<not> (\<exists>xs ps y. (xs,ps) \<in> set blocks \<and> y \<in> chosen \<and> (selected,y) \<in> set ps)"
  have escape: "\<And>xs ps y. (xs,ps) \<in> set blocks \<Longrightarrow> y \<in> chosen \<Longrightarrow> (selected,y) \<notin> set ps"
    using no_pair by blast
  have model: "rup_model (rail_escape_value bits bad selected chosen)
      (rail_nested_miter bits bad blocks)"
    using rail_commitment_model rail_bad_domain_model[OF member bad_bounds]
      rail_blocks_model[OF bounds separate unique bad_bounds typed escape]
    unfolding rail_nested_miter_def rup_model_def by auto
  show False using rup_refutation_sound[OF checked, of "rail_escape_value bits bad selected chosen"] model by blast
qed

text \<open>Connect a refutation to componentwise inclusion when the caller
  supplies an explicit escaping-word-to-selector construction. This premise
  is the remaining encoding obligation, not a claim about an imported file.\<close>

theorem rail_refutation_cover_inclusion:
  fixes source target :: "'a list list"
  assumes checked: "rup_refutation (rail_nested_miter bits bad blocks) lines"
    and bad_bounds: "\<And>x. x \<in> set bad \<Longrightarrow> 256 < x"
    and bounds: "\<And>xs ps x. (xs,ps) \<in> set blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> 256 < x"
    and separate: "\<And>xs ps x. (xs,ps) \<in> set blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<notin> set bad"
    and typed: "\<And>xs ps x y. (xs,ps) \<in> set blocks \<Longrightarrow> (x,y) \<in> set ps \<Longrightarrow> x \<in> set bad \<and> y \<in> set xs"
    and encoding: "\<And>i w. i < length source \<Longrightarrow> w \<in> set (source ! i) \<Longrightarrow>
      w \<notin> set (target ! i) \<Longrightarrow>
      \<exists>selected chosen. selected \<in> set bad \<and>
        (\<forall>(xs,ps) \<in> set blocks. \<exists>!x. x \<in> set xs \<and> x \<in> chosen) \<and>
        (\<forall>(xs,ps) \<in> set blocks. \<forall>y \<in> chosen. (selected,y) \<notin> set ps)"
  shows "\<forall>i<length source. set (source ! i) \<subseteq> set (target ! i)"
proof (intro allI impI subsetI)
  fix i w
  assume i: "i < length source" and w: "w \<in> set (source ! i)"
  show "w \<in> set (target ! i)"
  proof (rule ccontr)
    assume not_target: "w \<notin> set (target ! i)"
    obtain selected chosen where member: "selected \<in> set bad"
      and singles: "\<forall>(xs,ps) \<in> set blocks. \<exists>!x. x \<in> set xs \<and> x \<in> chosen"
      and avoids: "\<forall>(xs,ps) \<in> set blocks. \<forall>y \<in> chosen. (selected,y) \<notin> set ps"
      using encoding[OF i w not_target] by blast
    have unique: "\<And>xs ps. (xs,ps) \<in> set blocks \<Longrightarrow> \<exists>!x. x \<in> set xs \<and> x \<in> chosen"
    proof -
      fix xs ps
      assume block: "(xs,ps) \<in> set blocks"
      show "\<exists>!x. x \<in> set xs \<and> x \<in> chosen"
        using bspec[OF singles block] by simp
    qed
    have escape: "\<And>xs ps y. (xs,ps) \<in> set blocks \<Longrightarrow> y \<in> chosen \<Longrightarrow> (selected,y) \<notin> set ps"
    proof -
      fix xs ps y
      assume block: "(xs,ps) \<in> set blocks" and choice: "y \<in> chosen"
      show "(selected,y) \<notin> set ps" using bspec[OF avoids block] choice by auto
    qed
    have "\<exists>xs ps y. (xs,ps) \<in> set blocks \<and> y \<in> chosen \<and> (selected,y) \<in> set ps"
      by (rule rail_refutation_excludes_escape[OF checked member bad_bounds bounds separate unique typed])
    then show False using escape by blast
  qed
qed

definition rail_cover_escape :: "'a list list \<Rightarrow> 'a list list \<Rightarrow> bool" where
  "rail_cover_escape source target \<longleftrightarrow>
    (\<exists>i<length source. \<exists>w \<in> set (source ! i). w \<notin> set (target ! i))"

lemma rail_cover_inclusion_no_escape:
  assumes "\<forall>i<length source. set (source ! i) \<subseteq> set (target ! i)"
  shows "\<not> rail_cover_escape source target"
  using assms unfolding rail_cover_escape_def by blast

text \<open>When the source cover has length 17, rail_cover_escape unfolds to
  the same existential as seed37_cover_escape in the staged coupled-cover
  theory. Linking that family theory requires its own registered session and
  the source-specific encoding premise above.\<close>

text \<open>To infer cover inclusion, a separate theorem must identify each
  selector and blocked pair with its source-derived relation, and establish a
  simultaneous choice for every nonempty domain. Physical entry and driver
  closure are not consequences of this finite miter alone.\<close>

ML \<open>
 val checked = @{thms rail_commitment_model rail_bad_domain_model
   rail_blocks_model rail_refutation_excludes_escape
   rail_refutation_cover_inclusion rail_cover_inclusion_no_escape};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
