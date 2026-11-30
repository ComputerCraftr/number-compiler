theory Comma_Decade_Entry_Seam
  imports Comma_Symbolic_Round_Unique.Comma_Symbolic_Round_Unique
    Comma_Decimal_Root_Pure.Comma_Decimal_Root_Pure
begin

text \<open>A genuine decimal crossing has its unique incoming literal
edge below the new power of ten. Its low offset characterizes that property
uniformly in the exponent.\<close>

lemma comma_decade_entry_parent:
  fixes p x :: nat
  assumes exponent: "2 \<le> p" and offset: "x \<le> 90"
  shows "comma_parent (10^p+x) = 10^p+x - (10*((x+9) mod 10)+1)"
proof -
  have scale: "(100::nat) \<le> 10^p"
    using power_increasing[OF exponent, of "10::nat"] by simp
  have sector: "comma_sector 1 p (10^p+x)"
    using scale offset by (auto simp: comma_sector_def; arith)
  have positive: "(0::nat) < 10^p+x" by simp
  obtain q where actual: "comma_sector (comma_leading_digit (10^p+x)) q (10^p+x)"
    using comma_leading_sector[OF positive] by blast
  have "q = p" by (rule comma_sector_exponent_unique[OF actual sector])
  then have leading: "comma_leading_digit (10^p+x) = 1"
    using comma_sector_leading_unique[OF _ sector] actual by simp
  obtain k where p: "p = Suc k" using exponent by (cases p) auto
  have one: "(1::nat) \<le> 10^k" by simp
  have decomp: "(10::nat)^p+x-1 = (x+9)+10*(10^k-1)"
    using one by (simp add: p power_Suc; arith)
  have residue: "((10::nat)^p+x-1) mod 10 = (x+9) mod 10"
    using decomp by (simp only: decomp mod_mult_self2)
  show ?thesis by (simp only: comma_parent_def Let_def leading residue)
qed

lemma comma_decade_entry_parent_below_scale:
  fixes p x :: nat
  assumes "2 \<le> p" "x \<le> 90"
  shows "comma_parent (10^p+x) < 10^p \<longleftrightarrow> x < 10*((x+9) mod 10)+1"
proof -
  obtain predecessor where scale: "(10::nat)^p = Suc predecessor"
    by (cases "(10::nat)^p") simp_all
  show ?thesis
    by (subst comma_decade_entry_parent[OF assms]) (simp add: scale less_Suc_eq_le le_diff_conv)
qed

ML \<open>
  val checked = @{thms comma_decade_entry_parent comma_decade_entry_parent_below_scale};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Decade entry seam" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Decade entry seam"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
