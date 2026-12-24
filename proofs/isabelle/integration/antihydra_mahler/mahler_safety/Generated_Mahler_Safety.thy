theory Generated_Mahler_Safety
  imports Mahler_Safety_Cylinders
begin

(* Adapted from the supplied 2026-09-20 Mahler safety release.
   Upstream SHA-256: f59bfd518bbf9989b516b303789efb377c45b051213724a41f1d5deeb5e3ad70
   Scope and import changes: docs/research/antihydra-mahler.md. *)

text \<open>Exact interval bounds for fractional offsets t in [0,1/2).
Bounds are closed below and open above. Empty intervals reject the entire
integer-part cylinder. Surviving intervals certify six steps only.\<close>

text \<open>The seven physical ticks share one integer-scaled interval. The
lower endpoint is closed and the upper endpoint is open. No row of computed
residue intervals is an assumption of the fold.\<close>

definition mahler_six_low :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "mahler_six_low r n =
    int (2^n * 3^(6-n) * (2*mahler_orbit r n)) - 1458 * int r"

definition mahler_six_high :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "mahler_six_high r n =
    int (2^n * 3^(6-n) * (2*mahler_orbit r n+1)) - 1458 * int r"

definition mahler_six_lower :: "nat \<Rightarrow> int" where
  "mahler_six_lower r = foldl max 0 (map (mahler_six_low r) [0,1,2,3,4,5,6])"

definition mahler_six_upper :: "nat \<Rightarrow> int" where
  "mahler_six_upper r = foldl min 729 (map (mahler_six_high r) [0,1,2,3,4,5,6])"

definition mahler_six_nonempty :: "nat \<Rightarrow> bool" where
  "mahler_six_nonempty r \<longleftrightarrow> mahler_six_lower r < mahler_six_upper r"

lemma mahler_fold_max_le:
  fixes a x :: real
  shows "foldl max a xs \<le> x \<longleftrightarrow> a \<le> x \<and> list_all (\<lambda>v. v \<le> x) xs"
  by (induction xs arbitrary: a) (simp_all add: conj_assoc)

lemma mahler_fold_min_gt:
  fixes a x :: real
  shows "x < foldl min a xs \<longleftrightarrow> x < a \<and> list_all (\<lambda>v. x < v) xs"
  by (induction xs arbitrary: a) (simp_all add: conj_assoc)

lemma mahler_cast_fold_max:
  fixes a :: int
  shows "of_int (foldl max a xs) = (foldl max (of_int a) (map of_int xs) :: real)"
  by (induction xs arbitrary: a) (auto simp: max_def)

lemma mahler_cast_fold_min:
  fixes a :: int
  shows "of_int (foldl min a xs) = (foldl min (of_int a) (map of_int xs) :: real)"
  by (induction xs arbitrary: a) (auto simp: min_def)

lemma mahler_six_scaled_bounds:
  fixes t :: real
  assumes "n \<le> 6"
  shows "(of_nat (mahler_orbit r n) \<le> (of_nat r+t)*(3/2)^n) =
       (of_int (mahler_six_low r n) \<le> 1458*t)"
    "((of_nat r+t)*(3/2)^n < of_nat (mahler_orbit r n)+1/2) =
       (1458*t < of_int (mahler_six_high r n))"
proof -
  have cases: "n=0 \<or> n=1 \<or> n=2 \<or> n=3 \<or> n=4 \<or> n=5 \<or> n=6"
    using assms by arith
  show "(of_nat (mahler_orbit r n) \<le> (of_nat r+t)*(3/2)^n) =
       (of_int (mahler_six_low r n) \<le> 1458*t)"
    using cases by (elim disjE; simp add: mahler_six_low_def power_divide; linarith)
  show "((of_nat r+t)*(3/2)^n < of_nat (mahler_orbit r n)+1/2) =
       (1458*t < of_int (mahler_six_high r n))"
    using cases by (elim disjE; simp add: mahler_six_high_def power_divide; linarith)
qed

lemma mahler_six_fold_exact:
  fixes t :: real
  assumes "0 \<le> t" "t < 1/2"
  shows "safe_prefix 6 (of_nat r+t) \<longleftrightarrow>
    of_int (mahler_six_lower r) \<le> 1458*t \<and>
      1458*t < of_int (mahler_six_upper r)"
proof -
  have lo: "of_nat r \<le> of_nat r+t" using assms by simp
  have hi: "of_nat r+t < of_nat r+1/2" using assms by simp
  have lower: "(of_int (mahler_six_lower r) \<le> 1458*t) \<longleftrightarrow>
    0 \<le> 1458*t \<and> (\<forall>n\<le>6. of_int (mahler_six_low r n) \<le> 1458*t)"
    by (simp only: mahler_six_lower_def mahler_cast_fold_max mahler_fold_max_le;
        simp add: all_upto_six)
  have upper: "(1458*t < of_int (mahler_six_upper r)) \<longleftrightarrow>
    1458*t < 729 \<and> (\<forall>n\<le>6. 1458*t < of_int (mahler_six_high r n))"
    by (simp only: mahler_six_upper_def mahler_cast_fold_min mahler_fold_min_gt;
        simp add: all_upto_six)
  show ?thesis
    using safe_prefix_exact[OF lo hi, of 6] assms lower upper
      mahler_six_scaled_bounds[of _ r t]
    by (auto; linarith)
qed

definition surviving_residues :: "nat set" where
  "surviving_residues = {0,4,6,9,13,14,16,20,21,24,30,32,37,45,46,52,53,56}"

definition rejected_residues :: "nat set" where
  "rejected_residues = {0..<64} - surviving_residues"

lemma rejected_residue_membership:
  "(r \<in> rejected_residues) = (r < 64 \<and> r \<notin> surviving_residues)"
  by (simp add: rejected_residues_def)

lemma rejected_residue_boundary_controls:
  "0 \<notin> rejected_residues" "9 \<notin> rejected_residues"
  "7 \<in> rejected_residues" "25 \<in> rejected_residues"
  "64 \<notin> rejected_residues"
  by (simp_all add: rejected_residue_membership surviving_residues_def)

theorem residue_partition:
  assumes "r < 64"
  shows "r \<in> surviving_residues \<or> r \<in> rejected_residues"
  using assms
  by (simp add: rejected_residue_membership)

theorem residue_counts:
  "card surviving_residues = 18" "card rejected_residues = 46"
proof -
  have finite: "finite surviving_residues"
    by (simp add: surviving_residues_def)
  have subset: "surviving_residues \<subseteq> {0..<64}"
    by (auto simp: surviving_residues_def)
  show "card surviving_residues = 18"
    by (simp add: surviving_residues_def)
  show "card rejected_residues = 46"
    unfolding rejected_residues_def
    using card_Diff_subset[OF finite subset]
    by (simp add: surviving_residues_def)
qed

lemma mahler_extend_partition:
  fixes P :: "nat \<Rightarrow> bool"
  assumes "\<forall>r<n. P r" "P n"
  shows "\<forall>r<Suc n. P r"
  using assms by (auto simp: less_Suc_eq)

lemma mahler_empty_partition:
  "\<forall>r<(0::nat). mahler_six_nonempty r = (r \<in> surviving_residues)"
  by simp

text \<open>Normalize each endpoint on its own before comparing the two
integers. This keeps the comparison from distributing over both folds.\<close>

local_setup \<open>fn lthy =>
 let
  val ctxt = Local_Theory.target_of lthy
  val pred = @{term "\<lambda>r. mahler_six_nonempty r = (r \<in> surviving_residues)"}
  val base = @{thm mahler_empty_partition}
  val ss = fold Simplifier.add_simp
     @{thms mahler_six_lower_def mahler_six_upper_def mahler_six_low_def
       mahler_six_high_def mahler_D_step_def min_def max_def} ctxt
  fun extend r previous =
   let
    val n = Thm.term_of (Thm.rhs_of (Simplifier.rewrite ctxt
      (Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} r))))
    fun endpoint f = Simplifier.rewrite ss (Thm.cterm_of ctxt (f $ n))
    val lo = endpoint @{term mahler_six_lower}
    val hi = endpoint @{term mahler_six_upper}
    val cmp = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (Term.betapply (pred,n)))
      (fn {context,...} => simp_tac (fold Simplifier.add_simp
        (lo :: hi :: @{thms mahler_six_nonempty_def surviving_residues_def}) context) 1)
    val next = @{thm mahler_extend_partition} OF [previous, cmp]
    val bound = Thm.term_of (Thm.rhs_of (Simplifier.rewrite ctxt
      (Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} (r+1)))))
    val equal = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop
      (HOLogic.mk_eq (@{term Suc} $ n, bound)))
      (fn {context,...} => simp_tac context 1)
    val rhs = Conv.arg_conv (Conv.arg_conv (Conv.abs_conv
      (fn _ => Conv.arg1_conv (Conv.arg_conv
        (Conv.rewr_conv (Drule.mk_meta_eq equal)))) ctxt))
   in Conv.fconv_rule rhs next end
  val result = fold extend (0 upto 63) base
 in snd (Local_Theory.note ((@{binding mahler_six_source_partition}, []), [result]) lthy) end
\<close>

lemma mahler_six_nonempty_iff_surviving:
  assumes "r < 64"
  shows "mahler_six_nonempty r \<longleftrightarrow> r \<in> surviving_residues"
  using mahler_six_source_partition assms by blast

theorem rejected_residue_unsafe:
  fixes t :: real
  assumes r: "r \<in> rejected_residues" and t: "0 \<le> t" "t < 1/2"
  shows "\<not> safe_prefix 6 (of_nat r+t)"
proof
  assume safe: "safe_prefix 6 (of_nat r+t)"
  have bounds: "of_int (mahler_six_lower r) \<le> 1458*t"
    "1458*t < of_int (mahler_six_upper r)"
    using safe mahler_six_fold_exact[OF t, of r] by blast+
  have nonempty: "mahler_six_nonempty r"
    using bounds by (simp add: mahler_six_nonempty_def; linarith)
  have "r < 64" "r \<notin> surviving_residues"
    using r by (simp_all add: rejected_residue_membership)
  with nonempty mahler_six_nonempty_iff_surviving show False by blast
qed

lemma mahler_six_terminal_only_refused:
  "\<not> safe_prefix 6 (2 + 3/8)"
  using mahler_six_fold_exact[of "3/8" 2]
  by (simp add: mahler_six_lower_def mahler_six_upper_def mahler_six_low_def
      mahler_six_high_def mahler_D_step_def; linarith)

lemma mahler_six_strict_endpoint_controls:
  "safe_prefix 6 (4 + 52/243)" "\<not> safe_prefix 6 (4 + 2/9)"
proof -
  show "safe_prefix 6 (4 + 52/243)"
    using mahler_six_fold_exact[where r=4 and t="52/243"]
    by (simp add: mahler_six_lower_def mahler_six_upper_def mahler_six_low_def
        mahler_six_high_def mahler_D_step_def; linarith)
  show "\<not> safe_prefix 6 (4 + 2/9)"
    using mahler_six_fold_exact[where r=4 and t="2/9"]
    by (simp add: mahler_six_lower_def mahler_six_upper_def mahler_six_low_def
        mahler_six_high_def mahler_D_step_def; linarith)
qed

lemma mahler_six_high_fiber_control:
  "safe_prefix 6 (of_nat r + 64 + t) \<longleftrightarrow> safe_prefix 6 (of_nat r+t)"
  using six_step_translation[of "of_nat r+t" 1] by (simp add: algebra_simps)

theorem rejected_cylinder_unsafe:
  fixes t :: real and k :: nat
  assumes "r \<in> rejected_residues" "0 \<le> t" "t < 1/2"
  shows "\<not> safe_prefix 6 (of_nat r + 64*of_nat k + t)"
  using rejected_residue_unsafe[OF assms] six_step_translation[of "of_nat r+t" k]
  by (simp add: algebra_simps)

theorem rejected_cylinder_not_Z:
  fixes t :: real and k :: nat
  assumes "r \<in> rejected_residues" "0 \<le> t" "t < 1/2"
  shows "\<not> z_candidate (of_nat r + 64*of_nat k + t)"
  using rejected_cylinder_unsafe[OF assms] candidate_prefix by blast

theorem source_seven_not_Z:
  fixes t :: real and k :: nat
  assumes "0 \<le> t" "t < 1/2"
  shows "\<not> z_candidate (7 + 64*of_nat k + t)"
  using rejected_cylinder_not_Z[of 7 t k] assms
  by (simp add: rejected_residues_def surviving_residues_def)

theorem candidate_residue:
  assumes candidate: "z_candidate x"
  shows "nat (floor x) mod 64 \<in> surviving_residues"
proof -
  let ?D = "nat (floor x)"
  let ?r = "?D mod 64"
  let ?k = "?D div 64"
  have nat_eq: "?r + ?k * 64 = ?D" by (rule mod_div_mult_eq)
  have real_eq: "(of_nat ?D::real) = of_nat ?r + 64*of_nat ?k"
    using arg_cong[OF nat_eq, of "\<lambda>n. (of_nat n::real)"]
    by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
  have decomp: "x = of_nat ?r + 64*of_nat ?k + frac x"
    using candidate_integer_part(1)[OF candidate] real_eq by simp
  have not_rejected: "?r \<notin> rejected_residues"
    using rejected_cylinder_not_Z[of ?r "frac x" ?k]
      candidate_integer_part(2,3)[OF candidate] candidate decomp by auto
  show ?thesis
    using residue_partition[of ?r] not_rejected by simp
qed

theorem candidate_all_time_residues:
  assumes "z_candidate x"
  shows "\<forall>n::nat. nat (floor (x*(3/2)^n)) mod 64 \<in> surviving_residues"
  using candidate_residue candidate_scaled assms by blast

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms mahler_fold_max_le mahler_fold_min_gt mahler_cast_fold_max mahler_cast_fold_min
      mahler_six_scaled_bounds
      mahler_six_fold_exact mahler_six_source_partition mahler_six_nonempty_iff_surviving
      mahler_six_terminal_only_refused mahler_six_strict_endpoint_controls
      mahler_six_high_fiber_control
      rejected_residue_unsafe rejected_cylinder_unsafe rejected_cylinder_not_Z
      source_seven_not_Z rejected_residue_membership rejected_residue_boundary_controls
      residue_partition residue_counts
      candidate_residue candidate_all_time_residues})
    then ()
    else error "Generated safety certificates depend on an oracle";
\<close>

end
