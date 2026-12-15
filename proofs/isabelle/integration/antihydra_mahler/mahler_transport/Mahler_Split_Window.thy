theory Mahler_Split_Window imports Main "HOL.Groebner_Basis" begin

lemma strict_cutoff_div:
  fixes c num den :: nat
  assumes "0 < den" "0 < num"
  shows "c * den < num \<longleftrightarrow> c \<le> (num - 1) div den"
  using assms by (simp add: less_eq_div_iff_mult_less_eq; presburger)

lemma split_residue_inverse:
  fixes a inv c modulus x z t :: int
  assumes "inv*a = 1 + modulus*z" "a*x+c = modulus*t"
  shows "x mod modulus = (-inv*c) mod modulus"
proof -
  have "x - (-inv*c) = modulus * (inv*t-z*x)"
    using assms by algebra
  then have "modulus dvd x - (-inv*c)" by (rule dvdI)
  then show ?thesis by (simp add: mod_eq_dvd_iff)
qed

lemma split_low_reconstruction:
  fixes low r m h v :: int
  assumes "0 < r" "0 < m" "0 \<le> low" "low < r"
  shows "(low + r*h-r*v) mod (r*m) = low + r*((h-v) mod m)"
proof -
  have eq: "low + r*h-r*v = (r*m) * ((h-v) div m) + (low+r*((h-v) mod m))"
    using div_mult_mod_eq[of "h-v" m] by algebra
  have rem_nonneg: "0 \<le> (h-v) mod m" using assms by simp
  have rem_lt: "(h-v) mod m < m" using assms by simp
  have rem_le: "(h-v) mod m \<le> m-1" using rem_lt by simp
  have prod: "r*((h-v) mod m) \<le> r*(m-1)"
    using rem_le assms by (simp add: mult_left_mono)
  have prod': "r*((h-v) mod m) \<le> r*m-r" using prod by (simp add: algebra_simps)
  have bounds: "0 \<le> low+r*((h-v) mod m)" "low+r*((h-v) mod m) < r*m"
    using assms rem_nonneg prod' mult_nonneg_nonneg[of r "(h-v) mod m"] by linarith+
  show ?thesis using int_mod_pos_eq[OF eq bounds] .
qed

lemma split_window_bound:
  fixes low r d q :: int
  assumes "0 < r" "0 \<le> low" "low < r"
  shows "low+r*d < r*q \<longleftrightarrow> d < q"
proof
  assume bound: "low+r*d < r*q"
  show "d < q"
  proof (rule ccontr)
    assume "\<not> d < q"
    then have "r*q \<le> r*d" using assms by (simp add: mult_left_mono)
    with bound assms show False by linarith
  qed
next
  assume "d < q"
  then have "d \<le> q-1" by simp
  then have "r*d \<le> r*(q-1)" using assms by (simp add: mult_left_mono)
  with assms show "low+r*d < r*q" by (simp add: algebra_simps; linarith)
qed

lemma split_window_zero:
  fixes low r d :: int
  assumes "0 < r" "0 \<le> low" "low < r" "0 \<le> d"
  shows "low+r*d = 0 \<longleftrightarrow> low=0 \<and> d=0"
proof -
  have nonneg: "0 \<le> r*d" using assms by simp
  show ?thesis
  proof
    assume eq: "low+r*d = 0"
    have l: "low = 0" using assms nonneg eq by linarith
    have "r*d = 0" using eq l by simp
    then have "d = 0" using assms by simp
    with l show "low=0 \<and> d=0" by simp
  next
    assume "low=0 \<and> d=0"
    then show "low+r*d = 0" by simp
  qed
qed

text \<open>Take A and B to be the two gains, r and m the two dyadic
  moduli. The joined innovation is B*L + r*R. Only the right modulus
  is needed for the right inverse. The witnesses p and q allow either
  representative to be reduced before reconstruction.\<close>

lemma split_window_innovation:
  fixes A B r m i j z w L R u v p q :: int
  assumes "i*A = 1 + (r*m)*z" "j*(A*B) = 1 + m*w"
      and "u = -i*L + (r*m)*p" "v = j*R + m*q"
  shows "(A*B)*(u-r*v) + (B*L + r*R) =
    (r*m)*(B*(A*p-z*L) - (w*R+A*B*q))"
proof -
  have "(A*B)*(u-r*v) + (B*L + r*R) =
    B*(A*(r*m)*p-(i*A-1)*L) - r*((j*(A*B)-1)*R + A*B*m*q)"
    by (simp only: assms(3,4); algebra)
  also have "... = (r*m)*(B*(A*p-z*L) - (w*R+A*B*q))"
    by (simp only: assms(1,2); algebra)
  finally show ?thesis .
qed

lemma circular_window:
  fixes h v m q :: int
  assumes "0 < m" "0 < q" "q \<le> m" "0 \<le> h" "h < m" "0 \<le> v" "v < m"
  shows "(h-v) mod m < q \<longleftrightarrow>
   (if h-q+1 \<ge> 0 then h-q+1 \<le> v \<and> v \<le> h
    else h-q+1+m \<le> v \<or> v \<le> h)"
proof (cases "v \<le> h")
  case True
  then have "(h-v) mod m = h-v" using assms by simp
  with True assms show ?thesis by auto
next
  case False
  have "(h-v) mod m = h-v+m"
    using assms False by (intro int_mod_pos_eq[of "h-v" m "-1" "h-v+m"]) auto
  with False assms show ?thesis by auto
qed

datatype window_tree = Leaf nat nat | Node window_tree window_tree

fun minimum :: "window_tree \<Rightarrow> nat" where
  "minimum (Leaf _ c) = c"
| "minimum (Node l r) = min (minimum l) (minimum r)"

fun window_entries :: "window_tree \<Rightarrow> (nat \<times> nat) list" where
  "window_entries (Leaf v c) = [(v,c)]"
| "window_entries (Node l r) = window_entries l @ window_entries r"

lemma minimum_bound: "(v,c) \<in> set (window_entries tree) \<Longrightarrow> minimum tree \<le> c"
  by (induction tree) auto

fun window_traverse_range :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> window_tree \<Rightarrow> nat list" where
  "window_traverse_range lo hi cut (Leaf v c) =
    (if lo \<le> v \<and> v < hi \<and> c \<le> cut then [v] else [])"
| "window_traverse_range lo hi cut (Node l r) =
    (if cut < min (minimum l) (minimum r) then []
     else window_traverse_range lo hi cut l @ window_traverse_range lo hi cut r)"

lemma window_traverse_range_exact:
  "window_traverse_range lo hi cut tree =
   map fst (filter (\<lambda>x. lo \<le> fst x \<and> fst x < hi \<and> snd x \<le> cut) (window_entries tree))"
  by (induction tree) (auto simp: filter_empty_conv dest: minimum_bound)

lemma window_index_prune:
  fixes a b lo hi x :: nat
  assumes "b \<le> lo \<or> hi \<le> a" "a \<le> x" "x < b"
  shows "\<not> (lo \<le> x \<and> x < hi)"
  using assms by auto

text \<open>These facts establish finite arithmetic and minimum-pruned tree
  contracts.  They do not certify unbounded survival or link a particular
  executable implementation to this logical tree.\<close>

ML \<open>
  val checked = @{thms strict_cutoff_div split_residue_inverse
    split_low_reconstruction split_window_bound split_window_zero
    split_window_innovation circular_window window_traverse_range_exact
    window_index_prune};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked) then ()
    else error "Mahler split-window proof depends on an oracle";
\<close>

end
