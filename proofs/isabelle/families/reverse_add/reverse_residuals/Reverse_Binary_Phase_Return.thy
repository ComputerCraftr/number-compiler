theory Reverse_Binary_Phase_Return
  imports Main
begin

text \<open>Read least-significant-first binary digits as integers. Reversing the
list reads the same fixed-width word in the other direction, including its zeroes.\<close>

fun binary_run_value :: "int list \<Rightarrow> int" where
  "binary_run_value [] = 0"
| "binary_run_value (x # xs) = x + 2 * binary_run_value xs"

lemma binary_run_append:
  "binary_run_value (xs @ ys) = binary_run_value xs + 2^length xs * binary_run_value ys"
  by (induction xs) (simp_all add: power_Suc algebra_simps)

lemma binary_run_ones:
  "binary_run_value (replicate n 1) = 2^n - 1"
  by (induction n) (simp_all add: power_Suc algebra_simps)

lemma binary_run_zeroes:
  "binary_run_value (replicate n 0) = 0"
  by (induction n) simp_all

text \<open>A paired constant run is read least-significant digit first. The
first carry may change; the outgoing carry then remains fixed for the rest of
the run. This local law does not assert that any source has aligned runs.\<close>

fun binary_paired_run :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<times> nat" where
  "binary_paired_run a b c 0 = ([], c)"
| "binary_paired_run a b c (Suc n) =
    (let (digits, out) = binary_paired_run a b ((a+b+c) div 2) n
     in ((a+b+c) mod 2 # digits, out))"

lemma binary_paired_column_value:
  fixes a b c :: nat
  shows "(a+b+c) mod 2 + 2*((a+b+c) div 2) = a+b+c"
  using div_mult_mod_eq[of "a+b+c" 2] by (simp add: ac_simps)

lemma binary_paired_run_append:
  "binary_paired_run a b c (n+m) =
    (case binary_paired_run a b c n of (digits, carry) \<Rightarrow>
      case binary_paired_run a b carry m of (rest, out) \<Rightarrow> (digits @ rest, out))"
  by (induction n arbitrary: c) (simp_all split: prod.splits)

lemma binary_paired_run_value:
  fixes a b c :: nat
  shows "binary_run_value (map int (fst (binary_paired_run a b c n))) +
      2^n * int (snd (binary_paired_run a b c n)) =
    int c + (int a + int b) * (2^n-1)"
proof (induction n arbitrary: c)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?carry = "(a+b+c) div 2"
  obtain digits out where run: "binary_paired_run a b ?carry n = (digits, out)"
    by (cases "binary_paired_run a b ?carry n") auto
  have ih: "binary_run_value (map int digits) + 2^n * int out =
      int ?carry + (int a + int b) * (2^n-1)"
    using Suc.IH[of ?carry] run by simp
  have column_nat: "(a+b+c) mod 2 + 2*((a+b+c) div 2) = a+b+c"
    by (rule binary_paired_column_value)
  note column_cast = arg_cong[OF column_nat, where f=int]
  have column: "int ((a+b+c) mod 2) + 2*int ?carry = int a+int b+int c"
    using column_cast by (simp only: of_nat_add of_nat_mult of_nat_numeral)
  have unfold_run: "binary_paired_run a b c (Suc n) =
      ((a+b+c) mod 2 # digits, out)"
    by (simp only: binary_paired_run.simps run Let_def prod.case)
  have "binary_run_value (map int (fst (binary_paired_run a b c (Suc n)))) +
      2^(Suc n) * int (snd (binary_paired_run a b c (Suc n))) =
      int ((a+b+c) mod 2) +
        2*(binary_run_value (map int digits) + 2^n * int out)"
    by (simp only: unfold_run; simp add: power_Suc algebra_simps)
  also have "... = int ((a+b+c) mod 2) +
      2*(int ?carry + (int a + int b) * (2^n-1))"
    by (simp only: ih)
  also have "... = int c + (int a + int b) * (2^(Suc n)-1)"
    using column by (simp add: power_Suc algebra_simps; linarith)
  finally show ?case .
qed

lemma binary_paired_aligned_compose:
  fixes xs ys left1 left2 right1 right2 :: "int list" and c d e :: int
  assumes left_width: "length left1 = length xs"
    and right_width: "length right1 = length xs"
    and first: "binary_run_value xs + 2^length xs*d =
      c + binary_run_value left1 + binary_run_value right1"
    and second: "binary_run_value ys + 2^length ys*e =
      d + binary_run_value left2 + binary_run_value right2"
  shows "binary_run_value (xs @ ys) + 2^length (xs @ ys)*e =
    c + binary_run_value (left1 @ left2) + binary_run_value (right1 @ right2)"
proof -
  have scaled: "2^length xs * (binary_run_value ys + 2^length ys*e) =
      2^length xs * (d + binary_run_value left2 + binary_run_value right2)"
    using second by simp
  show ?thesis using first scaled
    by (simp only: binary_run_append length_append power_add left_width right_width;
        simp add: algebra_simps; linarith)
qed

lemma binary_paired_carry_stable:
  fixes a b c :: nat
  assumes "a \<le> 1" "b \<le> 1" "c \<le> 1"
  shows "(a+b+(a+b+c) div 2) div 2 = (a+b+c) div 2"
proof -
  have "a = 0 \<or> a = 1" "b = 0 \<or> b = 1" "c = 0 \<or> c = 1"
    using assms by arith+
  then show ?thesis by auto
qed

lemma binary_paired_run_stabilizes:
  fixes a b c :: nat
  assumes "a \<le> 1" "b \<le> 1" "c \<le> 1"
  shows "binary_paired_run a b c (Suc n) =
    ((a+b+c) mod 2 # replicate n ((a+b+(a+b+c) div 2) mod 2),
     (a+b+c) div 2)"
proof -
  let ?carry = "(a+b+c) div 2"
  have stable: "(a+b+?carry) div 2 = ?carry"
    by (rule binary_paired_carry_stable[OF assms])
  have repeats: "binary_paired_run a b ?carry n =
      (replicate n ((a+b+?carry) mod 2), ?carry)"
    by (induction n) (simp_all add: stable)
  show ?thesis by (simp add: repeats)
qed

text \<open>The run parameter is indexed by j = k - 2 so every listed run is
positive. The four MSD-first words cover the two binary entries.\<close>

definition binary_return_0 :: "nat \<Rightarrow> int list" where
  "binary_return_0 j = [1,0] @ replicate (Suc (Suc (Suc j))) 1 @ [0,1] @ replicate (Suc (Suc (Suc j))) 0"

definition binary_return_1 :: "nat \<Rightarrow> int list" where
  "binary_return_1 j = [1,1] @ replicate (Suc j) 0 @ [1,0,0,0] @ replicate (Suc j) 1 @ [0,1]"

definition binary_return_2 :: "nat \<Rightarrow> int list" where
  "binary_return_2 j = [1,0] @ replicate (Suc (Suc (Suc j))) 1 @ [0,1] @ replicate (Suc (Suc (Suc (Suc j)))) 0"

definition binary_return_3 :: "nat \<Rightarrow> int list" where
  "binary_return_3 j = [1,1] @ replicate (Suc (Suc (Suc j))) 0 @ [1,0] @ replicate (Suc (Suc j)) 1 @ [0,1]"

theorem binary_return_physical_successors:
  "binary_run_value (rev (binary_return_0 j)) + binary_run_value (binary_return_0 j) =
    binary_run_value (rev (binary_return_1 j))"
  "binary_run_value (rev (binary_return_1 j)) + binary_run_value (binary_return_1 j) =
    binary_run_value (rev (binary_return_2 j))"
  "binary_run_value (rev (binary_return_2 j)) + binary_run_value (binary_return_2 j) =
    binary_run_value (rev (binary_return_3 j))"
  "binary_run_value (rev (binary_return_3 j)) + binary_run_value (binary_return_3 j) =
    binary_run_value (rev (binary_return_0 (Suc j)))"
  by (simp only: binary_return_0_def binary_return_1_def binary_return_2_def
      binary_return_3_def rev_append rev_replicate rev.simps binary_run_append
      binary_run_value.simps binary_run_ones binary_run_zeroes length_append
      list.size length_replicate power_add power_Suc power_0
      append_Nil append_Cons; simp add: algebra_simps)+

text \<open>The following two physical steps retain both source faces. The
intermediate words C and S are supplied at the displayed exact widths; their
values are checked by the two equations, not inferred from a single observed
transition. Their digits and the normalized-core guard must still be issued
by the caller.\<close>

lemma binary_asymmetric_sheath_two_steps:
  fixes M C S :: "int list"
  assumes c_width: "length C = length M + 2"
    and s_width: "length S = length M + d + 2"
    and c_value: "binary_run_value (rev C) =
      (binary_run_value (rev M) - 2^length M)*2^d + 4*binary_run_value M + 3"
    and s_value: "binary_run_value (rev S) =
      binary_run_value (rev C) + 2^d*binary_run_value C + 1"
  shows
    "binary_run_value (rev ([1,0] @ replicate (j+2) 1 @ M @ replicate (j+d+2) 0)) +
      binary_run_value ([1,0] @ replicate (j+2) 1 @ M @ replicate (j+d+2) 0) =
      binary_run_value (rev ([1,1] @ replicate (j+d) 0 @ C @ replicate j 1 @ [0,1]))"
    "binary_run_value (rev ([1,1] @ replicate (j+d) 0 @ C @ replicate j 1 @ [0,1])) +
      binary_run_value ([1,1] @ replicate (j+d) 0 @ C @ replicate j 1 @ [0,1]) =
      binary_run_value (rev ([1,0] @ replicate (j+1) 1 @ S @ replicate (j+2) 0))"
  by (simp only: length_rev c_width s_width s_value c_value rev_append rev_replicate rev.simps binary_run_append
      binary_run_value.simps binary_run_ones binary_run_zeroes length_append
      length_replicate list.size power_add power_Suc power_0 append_Nil append_Cons;
      simp add: algebra_simps)+

lemma binary_asymmetric_sheath_strip:
  fixes M :: "int list"
  assumes "S = replicate u 1 @ M @ replicate v 0"
  shows "[1,0] @ replicate (j+1) 1 @ S @ replicate (j+2) 0 =
    [1,0] @ replicate (j+1+u) 1 @ M @ replicate (j+2+v) 0"
  unfolding assms by (subst add.commute[of "j+2" v]) (simp only: replicate_add append_assoc)

lemma binary_asymmetric_sheath_strip_offset:
  fixes j u v :: nat
  assumes "u \<le> v+1"
  shows "(j+1+u) + (1+v-u) = j+2+v"
  using assms by arith

text \<open>For the stripped two-step result, the new one-run has length
j+1+u and the new zero-run has length j+2+v. The offset formula applies
when the latter is at least the former. A caller must also check the
normalized core, digit bounds and the minimum one-run width.\<close>

lemma binary_sheath_equal_growth_preserves_offset:
  fixes k d left1 left2 right1 right2 :: int
  assumes "left1+left2 = right1+right2"
  shows "(k+d+right1+right2) - (k+left1+left2) = d"
  using assms by linarith

lemma binary_return_seed_entries:
  "binary_run_value (rev (binary_return_0 0)) = 744"
  "binary_run_value (rev (binary_return_0 3)) = 48960"
  by (simp_all add: binary_return_0_def numeral_eq_Suc)

fun binary_physical_path :: "int \<Rightarrow> int list list \<Rightarrow> int \<Rightarrow> bool" where
  "binary_physical_path x [] y = (x = y)"
| "binary_physical_path x (w # ws) y =
    (w \<noteq> [] \<and> hd w = 1 \<and> set w \<subseteq> {0,1} \<and> binary_run_value (rev w) = x
     \<and> binary_physical_path (x + binary_run_value w) ws y)"

definition binary_physical_step :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "binary_physical_step x y \<longleftrightarrow>
    (\<exists>w. w \<noteq> [] \<and> hd w = 1 \<and> set w \<subseteq> {0,1} \<and>
      binary_run_value (rev w) = x \<and> y = x + binary_run_value w)"

fun binary_physical_reaches :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "binary_physical_reaches 0 x y = (x=y)"
| "binary_physical_reaches (Suc n) x y =
    (\<exists>z. binary_physical_step x z \<and> binary_physical_reaches n z y)"

lemma binary_physical_path_reaches:
  assumes "binary_physical_path x words y"
  shows "binary_physical_reaches (length words) x y"
  using assms by (induction words arbitrary: x) (auto simp: binary_physical_step_def)

lemma binary_asymmetric_sheath_physical_edge:
  fixes M C S core :: "int list"
  assumes source_digits: "set M \<subseteq> {0,1}"
    and carry_digits: "set C \<subseteq> {0,1}"
    and target_digits: "set S \<subseteq> {0,1}"
    and c_width: "length C = length M + 2"
    and s_width: "length S = length M + d + 2"
    and c_value: "binary_run_value (rev C) =
      (binary_run_value (rev M) - 2^length M)*2^d + 4*binary_run_value M + 3"
    and s_value: "binary_run_value (rev S) =
      binary_run_value (rev C) + 2^d*binary_run_value C + 1"
    and strip: "S = replicate u 1 @ core @ replicate v 0"
    and core_nonempty: "core \<noteq> []"
    and core_first: "hd core = 0"
    and core_last: "last core = 1"
    and core_digits: "set core \<subseteq> {0,1}"
    and next_width: "2 \<le> j+1+u"
    and next_offset: "u \<le> v+1"
  shows "binary_physical_reaches 2
    (binary_run_value (rev ([1,0] @ replicate (j+2) 1 @ M @ replicate (j+d+2) 0)))
    (binary_run_value (rev ([1,0] @ replicate (j+1+u) 1 @ core @ replicate (j+2+v) 0)))"
proof -
  let ?source = "[1,0] @ replicate (j+2) 1 @ M @ replicate (j+d+2) 0"
  let ?middle = "[1,1] @ replicate (j+d) 0 @ C @ replicate j 1 @ [0,1]"
  let ?raw = "[1,0] @ replicate (j+1) 1 @ S @ replicate (j+2) 0"
  let ?target = "[1,0] @ replicate (j+1+u) 1 @ core @ replicate (j+2+v) 0"
  have first: "binary_run_value (rev ?source) + binary_run_value ?source =
      binary_run_value (rev ?middle)"
    by (rule binary_asymmetric_sheath_two_steps(1)[OF c_width s_width c_value s_value])
  have second: "binary_run_value (rev ?middle) + binary_run_value ?middle =
      binary_run_value (rev ?raw)"
    by (rule binary_asymmetric_sheath_two_steps(2)[OF c_width s_width c_value s_value])
  have source_valid: "?source \<noteq> [] \<and> hd ?source = 1 \<and> set ?source \<subseteq> {0,1}"
    using source_digits by auto
  have middle_valid: "?middle \<noteq> [] \<and> hd ?middle = 1 \<and> set ?middle \<subseteq> {0,1}"
    using carry_digits by auto
  have path: "binary_physical_path (binary_run_value (rev ?source)) [?source, ?middle]
      (binary_run_value (rev ?raw))"
    using source_valid middle_valid first second by (simp only: binary_physical_path.simps; blast)
  have two_words: "length [?source, ?middle] = 2" by simp
  have reaches: "binary_physical_reaches 2 (binary_run_value (rev ?source))
      (binary_run_value (rev ?raw))"
    using binary_physical_path_reaches[OF path] unfolding two_words .
  have normalized: "?raw = ?target"
    by (rule binary_asymmetric_sheath_strip[OF strip])
  show ?thesis using reaches unfolding normalized .
qed

lemma binary_physical_reaches_append:
  assumes "binary_physical_reaches n x y" "binary_physical_reaches m y z"
  shows "binary_physical_reaches (n+m) x z"
  using assms by (induction n arbitrary: x) auto

text \<open>The two ordered edges are independently certified two-step
physical actions for every admitted source parameter. Once they return to the
same normalized source family with nonnegative common growth, they compose
for any finite number of laps without assuming a recorded occurrence tape.\<close>

lemma binary_sheath_guarded_four_step_laps:
  fixes source middle :: "nat \<Rightarrow> int"
  assumes first: "\<And>k. K \<le> k \<Longrightarrow> binary_physical_reaches 2 (source k) (middle k)"
    and second: "\<And>k. K \<le> k \<Longrightarrow> binary_physical_reaches 2 (middle k) (source (k+growth))"
    and initial: "K \<le> k"
  shows "binary_physical_reaches (4*n) (source k) (source (k+n*growth))"
  using initial
proof (induction n arbitrary: k)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have next_guard: "K \<le> k+growth" using Suc.prems by simp
  have first_lap: "binary_physical_reaches 4 (source k) (source (k+growth))"
    using binary_physical_reaches_append[OF first[OF Suc.prems] second[OF Suc.prems]] by simp
  have rest: "binary_physical_reaches (4*n) (source (k+growth))
      (source (k+growth+n*growth))"
    by (rule Suc.IH[OF next_guard])
  have "binary_physical_reaches (4+4*n) (source k)
      (source (k+growth+n*growth))"
    by (rule binary_physical_reaches_append[OF first_lap rest])
  then show ?case by (simp add: algebra_simps)
qed

lemma binary_physical_seed_22:
  "\<exists>ws. length ws = 8 \<and> binary_physical_path 22 ws 744"
  apply (rule exI[where x="[
    [1,0,1,1,0],
    [1,0,0,0,1,1],
    [1,0,1,0,1,0,0],
    [1,1,0,1,0,0,1],
    [1,0,1,1,0,1,0,0],
    [1,1,1,0,0,0,0,1],
    [1,0,1,1,0,1,0,0,0],
    [1,1,0,0,1,0,1,0,1]]"])
  by simp

lemma binary_physical_seed_1:
  "\<exists>ws. length ws = 21 \<and> binary_physical_path 1 ws 48960"
  apply (rule exI[where x="[
    [1],
    [1,0],
    [1,1],
    [1,1,0],
    [1,0,0,1],
    [1,0,0,1,0],
    [1,1,0,1,1],
    [1,1,0,1,1,0],
    [1,0,1,0,0,0,1],
    [1,0,0,1,0,1,1,0],
    [1,1,1,1,1,1,1,1],
    [1,1,1,1,1,1,1,1,0],
    [1,0,1,1,1,1,1,1,0,1],
    [1,0,1,1,1,1,1,1,0,1,0],
    [1,0,0,0,1,1,1,1,0,1,1,1],
    [1,0,1,1,1,1,1,1,0,1,0,0,0],
    [1,1,0,1,0,1,1,1,0,0,1,0,1],
    [1,0,1,1,1,1,1,1,0,1,0,0,0,0],
    [1,1,0,0,1,0,1,1,0,0,1,1,0,1],
    [1,0,1,1,1,1,1,1,0,1,0,0,0,0,0],
    [1,1,0,0,0,1,0,1,0,0,1,1,1,0,1]]"])
  by simp

ML \<open>
  val checked = @{thms binary_paired_column_value binary_paired_run_append
    binary_paired_run_value binary_paired_aligned_compose
    binary_paired_carry_stable binary_paired_run_stabilizes
    binary_return_physical_successors binary_asymmetric_sheath_two_steps
    binary_asymmetric_sheath_strip binary_asymmetric_sheath_strip_offset
    binary_sheath_equal_growth_preserves_offset binary_physical_step_def
    binary_physical_path_reaches binary_asymmetric_sheath_physical_edge
    binary_physical_reaches_append
    binary_sheath_guarded_four_step_laps
    binary_return_seed_entries binary_physical_seed_22 binary_physical_seed_1};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then () else error "Unchecked binary return";
\<close>

end
