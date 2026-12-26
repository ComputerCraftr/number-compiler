theory Double_Reverse_Seed196_Terminal_Cover
  imports Double_Reverse_Seed196_Observe.Double_Reverse_Seed196_Observe
begin

text \<open>The already checked return yields a terminal cover, not just a
Boolean. This leaf retains that cover and transports its componentwise
inclusion along the actual periodic physical port. It does not identify the
terminal four-window cover with the separately proved five-window RUP image.\<close>

definition rail4_componentwise :: "nat list set list \<Rightarrow> nat list set list \<Rightarrow> bool" where
  "rail4_componentwise U V \<longleftrightarrow> (\<forall>i<14. U ! i \<subseteq> V ! i)"

lemma rail4_image_componentwise:
  assumes sub: "rail4_componentwise U V"
  shows "rail4_componentwise (rail4_image right grow edge U) (rail4_image right grow edge V)"
proof (unfold rail4_componentwise_def, intro allI impI)
  fix i :: nat assume ix: "i < 14"
  have at_index: "map f [0..<14] ! i = f i" for f :: "nat \<Rightarrow> nat list set"
    using ix by simp
  have join_mono: "rail4_join r A B \<subseteq> rail4_join r C D"
    if "A \<subseteq> C" "B \<subseteq> D" for A B C D r
    using that unfolding rail4_join_def by blast
  have here: "U ! i \<subseteq> V ! i" using sub ix by (simp add: rail4_componentwise_def)
  have previous: "U ! (i-1) \<subseteq> V ! (i-1)" if "0 < i"
    using sub ix that by (auto simp: rail4_componentwise_def)
  have following: "U ! Suc i \<subseteq> V ! Suc i" if "i < 13"
    using sub that by (auto simp: rail4_componentwise_def)
  show "rail4_image right grow edge U ! i \<subseteq> rail4_image right grow edge V ! i"
  proof (cases "right \<and> \<not> grow")
    case True
    note forward = True
    show ?thesis
    proof (cases "i = 13")
      case True
      have last: "U ! 13 \<subseteq> V ! 13" using here True by simp
      show ?thesis
        by (simp only: rail4_image_def at_index if_P[OF forward] if_P[OF True];
            use last in blast)
    next
      case False
      have lt: "i < 13" using ix False by arith
      show ?thesis
        by (simp only: rail4_image_def at_index if_P[OF forward] if_not_P[OF False];
            rule join_mono[OF here following[OF lt]])
    qed
  next
    case False
    note backward = False
    show ?thesis
    proof (cases "i = 0")
      case True
      have zero: "U ! 0 \<subseteq> V ! 0" using here True by simp
      show ?thesis
        by (simp only: rail4_image_def at_index if_not_P[OF backward] if_P[OF True];
            rule image_mono[OF zero])
    next
      case False
      have pos: "0 < i" using False by simp
      show ?thesis
        by (simp only: rail4_image_def at_index if_not_P[OF backward] if_not_P[OF False];
            rule join_mono[OF previous[OF pos] here])
    qed
  qed
qed

lemma rail4_block_componentwise:
  assumes sub: "rail4_componentwise U V"
  shows "rail4_componentwise (rail4_block port U) (rail4_block port V)"
proof -
  obtain a b c d where port: "port = (a,b,c,d)" by (cases port) auto
  have first: "rail4_componentwise (rail4_image False False (5*a) U)
      (rail4_image False False (5*a) V)"
    by (rule rail4_image_componentwise[OF sub])
  have second: "rail4_componentwise
      (rail4_image True False 0 (rail4_image False False (5*a) U))
      (rail4_image True False 0 (rail4_image False False (5*a) V))"
    by (rule rail4_image_componentwise[OF first])
  have third: "rail4_componentwise
      (rail4_image False False (5*c) (rail4_image True False 0 (rail4_image False False (5*a) U)))
      (rail4_image False False (5*c) (rail4_image True False 0 (rail4_image False False (5*a) V)))"
    by (rule rail4_image_componentwise[OF second])
  show ?thesis using rail4_image_componentwise[OF third, where right=True and grow=True and edge=d]
    by (simp only: rail4_block_def port Let_def prod.case)
qed

lemma rail4_terminal_retained:
  obtains V where "rail4_run 192 0 rail4_initial = Some V"
    "map set V = rail4_iterate 192" "length V = 14"
    "\<And>i. i < 192 \<Longrightarrow> rail4_uniform (rail4_iterate i)"
    "rail4_included V"
proof -
  obtain V where run: "rail4_run 192 0 rail4_initial = Some V" and included: "rail4_included V"
    using rail4_return unfolding rail4_closed_def
    by (cases "rail4_run 192 0 rail4_initial") auto
  have final: "map set V = rail4_iterate 192 \<and> length V = 14 \<and>
      (\<forall>i<192. rail4_uniform (rail4_iterate i))"
    using rail4_run_sound[OF run]
    by (simp add: rail4_cert_def rail4_initial_exact rail4_initial_length)
  have uniform: "rail4_uniform (rail4_iterate i)" if "i < 192" for i
    using final that by blast
  show thesis
    by (rule that[OF run final[THEN conjunct1] final[THEN conjunct2, THEN conjunct1] uniform included])
qed

lemma rail4_terminal_componentwise:
  "rail4_componentwise (rail4_iterate 192) seed196_anchor"
proof (rule rail4_terminal_retained)
  fix V assume run: "rail4_run 192 0 rail4_initial = Some V"
    and final: "map set V = rail4_iterate 192" "length V = 14"
    and uniform: "\<And>i. i < 192 \<Longrightarrow> rail4_uniform (rail4_iterate i)"
    and included: "rail4_included V"
  show ?thesis
  proof (unfold rail4_componentwise_def, intro allI impI)
    fix i :: nat assume ix: "i < 14"
    have subset: "set (V ! i) \<subseteq> set (rail4_initial ! i)"
      using included ix unfolding rail4_included_def list_all_iff by auto
    have lhs: "rail4_iterate 192 ! i = set (V ! i)"
      using arg_cong[OF final(1), of "\<lambda>rows. rows ! i"] final(2) ix by simp
    have rhs: "seed196_anchor ! i = set (rail4_initial ! i)"
      using arg_cong[OF rail4_initial_exact, of "\<lambda>rows. rows ! i"]
        rail4_initial_length ix by simp
    show "rail4_iterate 192 ! i \<subseteq> seed196_anchor ! i"
      using subset by (simp only: lhs rhs)
  qed
qed

lemma rail4_phase_transport:
  "rail4_componentwise (rail4_iterate (192+k)) (rail4_iterate k)"
proof (induction k)
  case 0 show ?case using rail4_terminal_componentwise by simp
next
  case (Suc k)
  have port: "seed196_physical_port (192+k) = seed196_physical_port k"
    using seed196_port_period96[of k] seed196_port_period96[of "k+96"]
    by (simp add: add.assoc add.commute)
  have step: "rail4_componentwise
      (rail4_block (seed196_physical_port k) (rail4_iterate (192+k)))
      (rail4_block (seed196_physical_port k) (rail4_iterate k))"
    by (rule rail4_block_componentwise[OF Suc.IH])
  show ?case using step by (simp only: add_Suc_right rail4_iterate.simps port)
qed

corollary seed196_physical_phase_cover:
  "take 17 (seed196_152_aperture (seed196_152_row (192+k)) 0) \<in>
    seed196_cover (rail4_iterate k)"
proof -
  have actual: "take 17 (seed196_152_aperture (seed196_152_row (192+k)) 0) \<in>
      seed196_cover (rail4_iterate (192+k))"
    using seed196_cover_reachable[of "192+k"] by simp
  show ?thesis using actual rail4_phase_transport[of k]
    unfolding seed196_cover_def rail4_componentwise_def by blast
qed

ML \<open>
 val checked = @{thms rail4_componentwise_def rail4_image_componentwise rail4_block_componentwise
   rail4_terminal_retained rail4_terminal_componentwise rail4_phase_transport seed196_physical_phase_cover};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted terminal cover transport";
\<close>

end
