theory Comma_Source_Cycle_Decimal_Cut
  imports Comma_Source_Cycle_Release.Comma_Source_Cycle_Release
    Comma_Symbolic_Entry_Source.Comma_Symbolic_Entry_Cut
begin

lemma seam_split:
  fixes a d r v R :: int
  assumes positive: "0 < d" "0 < R"
    and digits: "0 \<le> v" "v < R" "0 \<le> r" "r < R"
  shows "(a*R+v+r) div (d*R) =
    a div d + (if a mod d = d-1 \<and> r>0 \<and> v \<ge> R-r then 1 else 0)"
proof -
  have sum_bounds: "0 \<le> v+r" "v+r < 2*R" using digits by linarith+
  have split: "(a*R+v+r) div (d*R) = (a + (v+r) div R) div d"
  proof -
    have rearrange: "a*R+v+r = (v+r)+a*R" by (simp add: algebra_simps)
    show ?thesis unfolding rearrange
      using positive by (simp only: mult.commute[of d R] zdiv_zmult2_eq div_mult_self1)
  qed
  have carry: "(v+r) div R = (if v+r \<ge> R then 1 else 0)"
  proof (cases "v+r \<ge> R")
    case True
    have zero: "(v+r-R) div R = 0"
      using positive sum_bounds True by (simp add: zdiv_eq_0_iff; linarith)
    have "(v+r) div R = ((v+r-R)+R) div R" by simp
    also have "... = (v+r-R) div R + 1"
      by (rule div_add_self2; use positive in simp)
    finally show ?thesis using True zero by simp
  next
    case False
    then have "(v+r) div R = 0"
      using positive sum_bounds by (simp add: zdiv_eq_0_iff)
    then show ?thesis using False by simp
  qed
  have mod_bounds: "0 \<le> a mod d" "a mod d < d"
    using positive by simp_all
  have modbounds: "0 \<le> a mod d" "a mod d < d" using positive by simp_all
  have div_step: "(a+1) div d = a div d + (if a mod d=d-1 then 1 else 0)"
  proof (cases "d=1")
    case True
    then show ?thesis by simp
  next
    case False
    have gt: "1 < d" using positive False by linarith
    have next_div: "(a+1) div d = a div d + ((a mod d)+1) div d"
      using gt div_add1_eq[of a 1 d] by (simp add: zdiv_eq_0_iff)
    show ?thesis
    proof (cases "a mod d=d-1")
      case True
      then show ?thesis using next_div positive by simp
    next
      case False
      have bound: "0 \<le> (a mod d)+1" "(a mod d)+1 < d"
        using modbounds False by linarith+
      then have "((a mod d)+1) div d = 0"
        using positive by (simp add: zdiv_eq_0_iff)
      then show ?thesis using False next_div by simp
    qed
  qed
  have gate: "v+r \<ge> R \<longleftrightarrow> r>0 \<and> v \<ge> R-r"
    using digits by linarith
  show ?thesis
    unfolding split carry gate
    by (cases "r>0 \<and> R-r \<le> v"; simp add: div_step)
qed

lemma carry_check:
 fixes d M nlow beta ell h R U v q r a :: int
 assumes pos: "0 < d" "0 < R"
   and low: "d*M*nlow = U*R+v" "0 \<le> v" "v<R"
 defines "q \<equiv> (d*beta-M*ell) div R"
   and "r \<equiv> (d*beta-M*ell) mod R"
   and "a \<equiv> U+q-M*h"
 shows "(d*M*nlow + d*beta - M*(h*R+ell)) div (d*R) =
   a div d + (if a mod d=d-1 \<and> r>0 \<and> v\<ge>R-r then 1 else 0)"
proof -
  have low_div: "d*beta-M*ell = q*R+r"
    unfolding q_def r_def using div_mult_mod_eq[of "d*beta-M*ell" R] by (simp add: algebra_simps)
  have range: "0 \<le> r" "r<R" unfolding r_def using pos by simp_all
  have eq: "d*M*nlow + d*beta - M*(h*R+ell) = a*R+v+r"
    using low(1) low_div unfolding a_def by (simp add: algebra_simps)
  show ?thesis unfolding eq using seam_split[OF pos low(2,3) range] .
qed

definition entry_guard :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "entry_guard M t L u H S \<longleftrightarrow>
     0 \<le> t \<and> 0 \<le> M \<and> 0 < L \<and>
     M*t + M*((-t) mod L) + u + H \<le> S"

lemma entry_guard_nonnegative_delay:
  assumes guard: "entry_guard M t L u H S"
  shows "M*t + u + H \<le> S"
proof -
  have "0 \<le> M" "0 < L" "M*t + M*((-t) mod L) + u + H \<le> S"
    using guard unfolding entry_guard_def by blast+
  moreover have "0 \<le> M*((-t) mod L)"
    using calculation by (intro mult_nonneg_nonneg; simp)
  ultimately show ?thesis by linarith
qed

lemma entry_scaled_membership:
  fixes n I d M t boundary S :: int
  assumes d: "0 < d" and index: "n = I+t"
  shows "M*(d*n-d*I) + d*boundary \<le> d*S \<longleftrightarrow>
    M*t+boundary \<le> S"
proof -
  have eq: "M*(d*n-d*I) + d*boundary = d*(M*t+boundary)"
    using index by (simp add: algebra_simps)
  show ?thesis using d unfolding eq by simp
qed

lemma affine_cut_shift_above:
  fixes A B :: int
  assumes "j \<le> s"
  shows "(A*10^s+B) div (10^j) = A*10^(s-j) + B div (10^j)"
proof -
  have power: "(10::int)^s = 10^(s-j)*10^j"
  proof -
    have "s-j+j=s" using assms by simp
    then show ?thesis by (simp only: power_add[symmetric])
  qed
  have nz: "(10::int)^j \<noteq> 0" by simp
  have rearrange: "A*10^s+B = B+(A*10^(s-j))*10^j"
    unfolding power by (simp only: mult.assoc add.commute)
  show ?thesis unfolding rearrange
    by (simp only: div_mult_self1[OF nz] add.commute)
qed

lemma affine_cut_shift_below:
  fixes A B :: int
  assumes "s \<le> j"
  shows "(A*10^s+B) div (10^j) =
    (A + B div (10^s)) div (10^(j-s))"
proof -
  have power: "(10::int)^j = 10^s*10^(j-s)"
  proof -
    have "s+(j-s)=j" using assms by simp
    then show ?thesis by (simp only: power_add[symmetric])
  qed
  show ?thesis unfolding power
    by (simp add: zdiv_zmult2_eq algebra_simps)
qed

lemma entry_decimal_word:
  fixes S low :: int
  assumes "0 \<le> low" "low < 10^e" "j+c \<le> e"
    and scale: "S = (10::int)^e"
  shows "((S + low) div (10^j)) mod (10^c) =
    (low div (10^j)) mod (10^c)"
proof -
  have factor: "(10::int)^e = 10^j * 10^(e-j)"
  proof -
    have "j+(e-j)=e" using assms by simp
    then show ?thesis by (simp only: power_add[symmetric])
  qed
  have factor2: "(10::int)^(e-j) = 10^c * 10^(e-j-c)"
  proof -
    have "c+(e-j-c)=e-j" using assms by simp
    then show ?thesis by (simp only: power_add[symmetric])
  qed
  have nz: "(10::int)^j \<noteq> 0" by simp
  have eq: "S + low = low + (10^c * 10^(e-j-c))*(10::int)^j"
    unfolding scale factor factor2 by (simp only: mult.assoc mult.commute add.commute)
  show ?thesis unfolding eq
    by (simp only: div_mult_self1[OF nz] mod_mult_self1 mod_mult_self2 mod_mult_self3 mod_mult_self4)
qed

definition cycle_index :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "cycle_index I A B p step k =
    I + A*10^p*(\<Sum>i<k. (10::int)^(step*Suc i)) + B*int k"

lemma cycle_index_succ:
  "cycle_index I A B p step (Suc k) =
    cycle_index I A B p step k + A*(10::int)^(p+step*Suc k)+B"
  by (simp only: cycle_index_def sum.lessThan_Suc of_nat_Suc power_add;
      simp only: algebra_simps of_nat_1)



theorem comma_entry_affine_cut:
  fixes p offset j M L P h steps :: nat and beta :: int
  defines "L \<equiv> comma_cycle_length 1"
    and "P \<equiv> comma_finite_period 1 (offset mod 10)"
    and "h \<equiv> comma_finite_headroom 1 (p mod 924) 0 offset"
    and "steps \<equiv> ((10^p-offset-h) div P)*L"
    and "beta \<equiv> int offset +
      int (comma_period_displacement 1 (offset mod 10) (j mod L)) -
      int M * int (j mod L)"
  assumes exponent: "5 \<le> p" and offset: "offset \<le> 98"
    and cut: "j \<le> steps" and period: "P = M*L"
  shows "comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 offset))
      (comma_symbolic_entry_cut 1 p 0 offset j)"
    and "int (comma_symbolic_entry_cut 1 p 0 offset j) =
      (10::int)^p + int M * int j + beta"
proof -
  have path: "comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 offset))
      (comma_symbolic_entry_cut 1 p 0 offset j)"
    using comma_symbolic_entry_cut_exact(2)[where f=1 and p=p and delta=0 and offset=offset and j=j]
      exponent offset cut unfolding steps_def h_def P_def L_def by simp
  show "comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 offset))
      (comma_symbolic_entry_cut 1 p 0 offset j)" by (rule path)
  have split: "(j div L)*L + j mod L = j" by (simp add: div_mult_mod_eq)
  have amount: "(j div L)*P + M*(j mod L) = M*j"
  proof -
    have "M*j = M*((j div L)*L+j mod L)"
      by (simp only: split)
    also have "... = (j div L)*P + M*(j mod L)"
      unfolding period by (simp only: distrib_left mult.assoc mult.commute mult.left_commute)
    finally show ?thesis by simp
  qed
  have amount_int: "int (j div L)*int P + int M*int (j mod L) = int M*int j"
    using arg_cong[OF amount, of int] by simp
  show "int (comma_symbolic_entry_cut 1 p 0 offset j) =
      (10::int)^p + int M * int j + beta"
    unfolding comma_symbolic_entry_cut_def comma_chart_value_def Let_def
      beta_def
    using amount_int by (simp add: L_def P_def algebra_simps)

qed


lemma wrap_requests:
  "comma_point_round_requests 1 (Comma_Entry 8 0 0) 9 =
    [(1,Comma_Entry 8 0 0),(2,Comma_Entry 1 0 20),
     (3,Comma_Entry 1 0 10),(4,Comma_Entry 1 0 59),
     (5,Comma_Entry 1 0 3),(6,Comma_Entry 1 0 68),
     (7,Comma_Entry 1 0 79),(8,Comma_Entry 1 0 90),
     (9,Comma_Entry 1 0 27),(10,Comma_Entry 1 0 47)]"
  using comma_cycle_writer_requests_batch_308(6) .

lemma cycle_closure_shape:
  "length comma_source_live_cycle_candidate = 314"
  "sum_list (map (\<lambda>(_,crossings,_). crossings) comma_source_live_cycle_candidate) = 924"
  using comma_source_live_cycle_candidate_shape by auto


lemma wrap_entry_phase:
  "(929 + 924*k) mod 924 = 5"
  "(929 + 924*Suc k) = 929+924*k+924"
  by simp_all

lemma catalog_cycle_phase_repeat:
  fixes P p k :: nat
  assumes catalog: "P \<in> comma_cycle_displacements" and lower: "5 \<le> p"
  shows "10^(p+924*k) mod P = 10^p mod P"
proof -
  have lower': "5 \<le> p+924*k" using lower by simp
  note first = comma_power_residue_correct[OF catalog lower]
  note later = comma_power_residue_correct[OF catalog lower']
  show ?thesis using first later by simp
qed

theorem source_cycle_entry_release_binding:
  fixes k :: nat
  shows "comma_source_cycle_release_contract \<and>
   comma_point_cycle_trace_obligations comma_source_live_cycle_candidate \<and>
   length comma_source_live_cycle_candidate = 314 \<and>
   sum_list (map (\<lambda>(_,crossings,_). crossings) comma_source_live_cycle_candidate) = 924 \<and>
   comma_point_round_requests 1 (Comma_Entry 8 0 0) 9 ! 4 =
     (5,Comma_Entry 1 0 3) \<and>
   (929 + 924*k) mod 924 = 5"
  using comma_source_cycle_release_checked comma_source_live_cycle_checked
    cycle_closure_shape wrap_requests wrap_entry_phase by simp

lemma cycle_rotated_clock:
  fixes x first rest cycle prefix C D A B :: rat
  assumes first: "first = B + A*x + prefix*x + D"
    and rest: "rest = B + A*x + cycle*x + C"
  shows "rest + prefix*x*s + D - first =
    cycle*x + prefix*(s-1)*x + C"
  using assms by (simp add: algebra_simps)

ML \<open>
  val checked = @{thms seam_split carry_check entry_guard_nonnegative_delay
    entry_scaled_membership affine_cut_shift_above affine_cut_shift_below
    entry_decimal_word cycle_index_succ comma_entry_affine_cut wrap_requests
    cycle_closure_shape wrap_entry_phase catalog_cycle_phase_repeat source_cycle_entry_release_binding cycle_rotated_clock};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Comma decimal cut has an untrusted proof";
\<close>

end
