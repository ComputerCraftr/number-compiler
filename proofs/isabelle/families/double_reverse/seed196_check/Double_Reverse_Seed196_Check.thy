theory Double_Reverse_Seed196_Check
  imports Double_Reverse_Seed196_Port.Double_Reverse_Seed196_Port
begin

text \<open>Use the anchor already checked against the physical row. The
finite representation is defined by its existing list of literal sets.\<close>
local_setup \<open>fn lthy =>
 let
   val rhs = Thm.concl_of @{thm seed196_anchor_def} |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> snd
   fun bucket (Const (@{const_name insert}, _) $ w $ rest) = w :: bucket rest
     | bucket t = if t aconv @{term "{} :: nat list set"} then [] else raise TERM ("nonliteral bucket",[t])
   val words = map (HOLogic.mk_list @{typ "nat list"} o bucket) (HOLogic.dest_list rhs)
   val literal = HOLogic.mk_list @{typ "nat list list"} words
   val name = @{binding rail4_initial}
 in snd (Local_Theory.define ((name, NoSyn), ((Thm.def_binding name, []), literal)) lthy) end\<close>

lemma rail4_initial_exact: "map set rail4_initial = seed196_anchor"
  by (simp add: rail4_initial_def seed196_anchor_def)

lemma rail4_initial_length: "length rail4_initial = 14"
  by (simp add: rail4_initial_def)

definition rail4_next where
  "rail4_next k U = rail4_transfer (rail4_port k) U"

lemma rail4_next_length: "length (rail4_next k U) = 14"
  by (simp add: rail4_next_def rail4_transfer_def Let_def split: prod.splits)

lemma rail4_next_exact:
  assumes "length U = 14" "map set U = rail4_iterate k"
  shows "map set (rail4_next k U) = rail4_iterate (Suc k)"
  by (simp only: rail4_next_def rail4_transfer_exact[OF assms(1)]
    assms(2) rail4_iterate.simps seed196_port_executable)

text \<open>A checked segment records only its initial and final cover.
Concatenation requires equality of the intermediate cover and exact
continuation of the physical port clock.\<close>

definition rail4_cert where
  "rail4_cert k n U V \<longleftrightarrow>
    (map set U = rail4_iterate k \<and> length U = 14 \<longrightarrow>
      map set V = rail4_iterate (k+n) \<and> length V = 14 \<and>
      (\<forall>i<n. rail4_uniform (rail4_iterate (k+i))))"

lemma rail4_unit:
  assumes good: "rail4_agrees U" and step: "rail4_next k U = V"
  shows "rail4_cert k 1 U V"
proof (unfold rail4_cert_def, intro impI)
  assume initial: "map set U = rail4_iterate k \<and> length U = 14"
  have same: "rail4_uniform (rail4_iterate k)"
    using good rail4_agrees_exact[OF initial[THEN conjunct2]] initial by simp
  show "map set V = rail4_iterate (k+1) \<and> length V = 14 \<and>
    (\<forall>i<1. rail4_uniform (rail4_iterate (k+i)))"
    using rail4_next_exact[OF initial[THEN conjunct2] initial[THEN conjunct1]]
      rail4_next_length[of k U] same by (simp add: step)
qed

lemma rail4_append:
  assumes a: "rail4_cert k m U V" and b: "rail4_cert (k+m) n V W"
  shows "rail4_cert k (m+n) U W"
proof (unfold rail4_cert_def, intro impI)
  assume start: "map set U = rail4_iterate k \<and> length U = 14"
  have left: "map set V = rail4_iterate (k+m) \<and> length V = 14 \<and>
    (\<forall>i<m. rail4_uniform (rail4_iterate (k+i)))"
    using a start unfolding rail4_cert_def by blast
  have right: "map set W = rail4_iterate (k+m+n) \<and> length W = 14 \<and>
    (\<forall>i<n. rail4_uniform (rail4_iterate (k+m+i)))"
    using b left unfolding rail4_cert_def by blast
  have all: "rail4_uniform (rail4_iterate (k+i))" if bound: "i < m+n" for i
  proof (cases "i < m")
    case True then show ?thesis using left by blast
  next
    case False
    have j: "i-m < n" "k+m+(i-m) = k+i" using bound False by arith+
    show ?thesis using right[THEN conjunct2, THEN conjunct2, rule_format, OF j(1)]
      by (simp only: j(2))
  qed
  show "map set W = rail4_iterate (k+(m+n)) \<and> length W = 14 \<and>
    (\<forall>i<m+n. rail4_uniform (rail4_iterate (k+i)))"
    using right all by (simp add: add.assoc)
qed

definition rail4_included where
  "rail4_included V = list_all (\<lambda>i. list_all (\<lambda>w. w \<in> set (rail4_initial ! i))
    (V ! i)) [0..<14]"

theorem seed196_checked_return:
  assumes cert: "rail4_cert 0 192 rail4_initial V"
    and inc: "rail4_included V" and start: "3016 \<le> t"
  shows "rail_digit True 152 ((reflected_physical_word 2 ^^ (t+768)) [6,9,1]) (t+768) =
    rail_digit True 152 ((reflected_physical_word 2 ^^ t) [6,9,1]) t"
proof -
  have final: "map set V = rail4_iterate 192 \<and> length V = 14 \<and>
      (\<forall>i<192. rail4_uniform (rail4_iterate i))"
    using cert by (simp add: rail4_cert_def rail4_initial_exact rail4_initial_length)
  have sub: "seed196_cover (map set V) \<subseteq> seed196_cover (map set rail4_initial)"
  proof
    fix xs assume mem: "xs \<in> seed196_cover (map set V)"
    have len: "length xs = 17" using mem by (simp add: seed196_cover_def)
    have each: "rail4 xs i \<in> map set rail4_initial ! i" if ix: "i<14" for i
    proof -
      have m: "rail4 xs i \<in> set (V ! i)"
        using rail4_member[OF mem ix] ix final[THEN conjunct2, THEN conjunct1] by simp
      have "rail4 xs i \<in> set (rail4_initial ! i)" using inc ix m
        unfolding rail4_included_def list_all_iff by auto
      then show ?thesis using ix by (simp add: rail4_initial_length)
    qed
    show "xs \<in> seed196_cover (map set rail4_initial)" using each len
      unfolding seed196_cover_def by blast
  qed
  show ?thesis by (rule seed196_period_from_computed_cover)
    (use sub final start in \<open>auto simp: rail4_initial_exact\<close>)
qed

ML \<open>
 val checked = @{thms rail4_initial_exact rail4_next_exact rail4_unit rail4_append seed196_checked_return};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted return checker";
\<close>
end
