theory Double_Reverse_Seventh
  imports Double_Reverse_Temporal_Refinement.Double_Reverse_Temporal_Refinement
    Double_Reverse_Exact_Seeds
begin

text \<open>The open-tail rule reads the left neighbor on the first pass and
the right neighbor on the second. Coordinates run from units toward tenths.
This theory reuses the shared local two-pass digit rule from
\<open>Double_Reverse_Temporal_Refinement\<close>.\<close>

theorem two_tick_digit_stencil:
  "double_reverse_two_pass_cell l m r = double_reverse_t2_digit l m r"
proof -
  have prod: "\<And>a :: nat. (2 * (a mod 10)) mod 10 = (2 * a) mod 10"
    by (rule mod_mult_right_eq)
  have shift: "\<And>a b :: nat. (2 * (a mod 10) + b) mod 10 = (2 * a + b) mod 10"
    by (rule mod_add_cong[OF prod refl])
  show ?thesis
    unfolding double_reverse_two_pass_cell_def double_reverse_first_pass_cell_def
      double_reverse_t2_digit_def threshold5_digit_def
    by (simp only: shift distrib_left mult.assoc[symmetric], simp)
qed

definition seventh_rows :: "nat list list" where
  "seventh_rows = [[1,4,2,8,5,7],[7,6,9,2,3,0],[8,7,9,1,2,0],
    [3,1,8,6,8,1],[2,5,2,7,4,7],[0,1,0,9,8,9],[2,4,1,7,5,8],
    [1,6,4,8,3,5],[6,5,9,3,4,0],[4,3,9,5,6,0],[7,3,6,2,6,3],
    [9,4,5,0,5,4],[7,8,0,2,1,9]]"

definition bulk :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "bulk t i = seventh_rows ! (t mod 13) ! (i mod 6)"

lemma source_seventh:
  "foldl (\<lambda>n d. 10*n+d) 0 (hd seventh_rows) * 7 = 10^6 - 1"
  by (simp add: seventh_rows_def)

lemma ring_check:
  "list_all (\<lambda>t. list_all (\<lambda>i. bulk (t+1) i =
    double_reverse_two_pass_cell (bulk t (i+5)) (bulk t i) (bulk t (i+1))) [0..<6]) [0..<13]"
  by code_simp

lemma bulk_step:
  "bulk (t+1) i = double_reverse_two_pass_cell (bulk t (i+5)) (bulk t i) (bulk t (i+1))"
proof -
  have h: "bulk (t mod 13+1) (i mod 6) =
    double_reverse_two_pass_cell (bulk (t mod 13) (i mod 6+5)) (bulk (t mod 13) (i mod 6))
      (bulk (t mod 13) (i mod 6+1))"
  proof -
    have a: "t mod 13 \<in> set [0..<13]" by simp
    have b: "i mod 6 \<in> set [0..<6]" by simp
    show ?thesis by (rule bspec[OF bspec[OF ring_check[unfolded list_all_iff] a] b])
  qed
  show ?thesis using h by (simp add: bulk_def mod_simps)
qed

text \<open>At time t the first safe bulk coordinate is t, numbering tenths
zero. The source is constrained only on the fractional side.\<close>
theorem cone_alignment:
  fixes read :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes seed: "\<And>i. read 0 i = bulk 0 i"
      and step: "\<And>t i. read (Suc t) (Suc i) =
        double_reverse_two_pass_cell (read t i) (read t (Suc i)) (read t (Suc (Suc i)))"
      and "t \<le> i"
  shows "read t i = bulk t i"
  using assms(3)
proof (induction t arbitrary: i)
  case 0 then show ?case by (simp add: seed)
next
  case (Suc t)
  then obtain j where j: "i = Suc j" "t \<le> j" by (cases i) auto
  have show_six: "Suc j + 5 = j + 6" by simp
  have left: "bulk t (Suc j + 5) = bulk t j"
    by (simp only: show_six bulk_def mod_add_self2)
  show ?case unfolding j(1) step
    using bulk_step[of t "Suc j"] left Suc.IH[of j] Suc.IH[of "Suc j"]
      Suc.IH[of "Suc (Suc j)"] j(2) by simp
qed

lemma seventh_periods:
  "bulk (t+13) i = bulk t i"
  "bulk (t+78) (t+78) = bulk t t"
proof -
  show "bulk (t+13) i = bulk t i" by (simp add: bulk_def)
  show "bulk (t+78) (t+78) = bulk t t"
    by (rule pair_common_period[where pa=13 and pb=6]) (simp_all add: bulk_def)
qed

lemma seventh_splits:
  "bulk 0 0 \<noteq> bulk 1 0 \<and> bulk 0 0 \<noteq> bulk 39 39 \<and>
   bulk 0 0 \<noteq> bulk 26 26 \<and> bulk 0 0 \<noteq> bulk 6 6 \<and>
   double_reverse_two_pass_cell 0 (bulk 0 0) (bulk 0 1) = 5 \<and> bulk 1 0 = 7"
  by code_simp

ML \<open>
  val results = @{thms two_tick_digit_stencil source_seventh bulk_step
    cone_alignment seventh_periods seventh_splits};
  val _ = if null (Thm_Deps.all_oracles results) andalso not (Thm_Deps.has_skip_proof results)
    then ()
    else error "Untrusted seventh proof";
\<close>
end
