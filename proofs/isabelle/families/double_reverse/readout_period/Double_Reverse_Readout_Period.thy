theory Double_Reverse_Readout_Period
  imports Main
begin
lemma period_multiple:
  fixes f :: "nat \<Rightarrow> nat"
  assumes p: "\<And>i. f (i+p) = f i" and d: "p dvd m"
  shows "f (k+m) = f k"
proof -
  obtain n where "m = p*n" using d by (auto simp: dvd_def)
  moreover have "f (k+p*n) = f k" by (induction n) (simp_all only: mult_0_right mult_Suc_right add.commute[of p "p * _"] add_0_right add.assoc[symmetric] p)
  ultimately show ?thesis by simp
qed

lemma period_gcd:
  fixes f :: "nat \<Rightarrow> nat"
  assumes "\<And>i. f (i+p) = f i" "\<And>i. f (i+q) = f i"
  shows "\<And>i. f (i+gcd p q) = f i"
  using assms
proof (induction p q rule: gcd_nat_induct)
  case (base m)
  then show ?case by simp
next
  case (step m n)
  have rem: "f (j+m mod n) = f j" for j
  proof -
    have "f (j+m mod n+n*(m div n)) = f (j+m mod n)"
      by (rule period_multiple[where f=f and p=n, OF step.prems(2)]) simp
    then show ?thesis by (simp add: add.assoc mod_mult_div_eq step.prems)
  qed
  show ?case using step.IH[OF step.prems(2) rem] step.hyps(1) by (simp add: gcd_non_0_nat)
qed

ML \<open>
  val checked = @{thms period_multiple period_gcd};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Readout_Period facts";
\<close>
end
