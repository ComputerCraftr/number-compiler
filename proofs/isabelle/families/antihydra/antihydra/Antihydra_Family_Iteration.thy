theory Antihydra_Family_Iteration
  imports Antihydra_Source_Barrier Radix_Ordered_Affine.Radix_Ordered_Affine
begin

text \<open>This is the family-first arithmetic object used before any
physical TM admission.  Its primary coordinate is total.  The ledger and its
minimum are projections of the generated parity word and do not feed back
into the primary recurrence.\<close>

definition antihydra_family_step :: "nat \<Rightarrow> nat" where
  "antihydra_family_step a = a + a div 2"

fun antihydra_family_orbit :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "antihydra_family_orbit a 0 = a"
| "antihydra_family_orbit a (Suc n) =
    antihydra_family_orbit (antihydra_family_step a) n"

fun antihydra_family_bits :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "antihydra_family_bits a 0 = []"
| "antihydra_family_bits a (Suc n) =
    a mod 2 # antihydra_family_bits (antihydra_family_step a) n"

definition antihydra_family_balance :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int"
where
  "antihydra_family_balance a initial n =
    initial + ledger_word_delta (antihydra_family_bits a n)"

definition antihydra_family_minimum :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int"
where
  "antihydra_family_minimum a initial n =
    initial + ledger_word_minprefix (antihydra_family_bits a n)"

definition antihydra_arithmetic_block :: "nat \<Rightarrow> nat \<Rightarrow> antihydra_skew"
where
  "antihydra_arithmetic_block a n = skew_word (antihydra_family_bits a n)"

definition antihydra_block_safe :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool"
where
  "antihydra_block_safe a initial n \<longleftrightarrow>
    0 \<le> antihydra_family_minimum a initial n"

definition antihydra_guarded_block_apply ::
    "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> (nat \<times> int) option"
where
  "antihydra_guarded_block_apply a initial n =
    (if antihydra_block_safe a initial n then
       Some (antihydra_family_orbit a n,
         antihydra_family_balance a initial n)
     else None)"

fun antihydra_ledger_prefixes_safe :: "int \<Rightarrow> nat list \<Rightarrow> bool" where
  "antihydra_ledger_prefixes_safe initial [] = (0\<le>initial)"
| "antihydra_ledger_prefixes_safe initial (b#bs) =
    (0\<le>initial \<and>
      antihydra_ledger_prefixes_safe (initial + (2-3*int b)) bs)"

theorem antihydra_family_step_is_total_skew:
  "antihydra_family_step a = antihydra_h_step a"
  by (cases a rule: nat_mod_two_cases;
      simp add: antihydra_family_step_def antihydra_h_step_def algebra_simps)

lemma antihydra_family_step_floor:
  "antihydra_family_step H = (3*H) div 2"
  unfolding antihydra_family_step_def by presburger

theorem antihydra_family_step_skew_equation:
  "2 * int (antihydra_family_step a) = 3 * int a - int (a mod 2)"
proof -
  have column: "int ((3*a) div 2) = (3*int a) div 2"
    "int ((3*a) mod 2) = (3*int a) mod 2"
    using radix_nat_int_column[where total="3*a" and base=2] by simp_all
  have step: "int (antihydra_family_step a) = (3*int a) div 2"
    using column(1) by (simp only: antihydra_family_step_floor of_nat_mult of_nat_numeral)
  have odd_factor: "(3*a) mod 2 = a mod 2" by presburger
  have parity: "(3*int a) mod 2 = int (a mod 2)"
    by (simp only: column(2)[symmetric] odd_factor)
  have split: "((3*int a) div 2)*2 + (3*int a) mod 2 = 3*int a"
    by (rule div_mult_mod_eq)
  show ?thesis using step parity split by linarith
qed

theorem antihydra_family_centered_orbit:
  "antihydra_family_orbit (D+1) n = mahler_orbit D n + 1"
proof (induct n arbitrary: D)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have first: "antihydra_family_step (D+1) = mahler_D_step D + 1"
    using centered_return_commutes[of D]
      antihydra_family_step_is_total_skew[of "D+1"] by simp
  have shifted:
    "mahler_orbit D (Suc n) = mahler_orbit (mahler_D_step D) n"
    by (rule mahler_orbit_shift)
  show ?case
    using Suc.hyps[of "mahler_D_step D"] first shifted by simp
qed

corollary antihydra_source_eight_centered_orbit:
  "antihydra_family_orbit 8 n = mahler_orbit 7 n + 1"
  using antihydra_family_centered_orbit[of 7 n] by simp

lemma antihydra_family_excess_step:
  assumes "8 \<le> H"
  shows "antihydra_family_step H - 8 = (3*(H-8)) div 2 + 4"
  using assms unfolding antihydra_family_step_floor by presburger

lemma antihydra_family_bits_length [simp]:
  "length (antihydra_family_bits a n) = n"
  by (induct n arbitrary: a) simp_all

lemma antihydra_family_bits_binary:
  "b \<in> set (antihydra_family_bits a n) \<Longrightarrow> b<2"
  by (induct n arbitrary: a) auto

lemma ledger_word_minprefix_nonpositive:
  "ledger_word_minprefix bs \<le> 0"
  by (induct bs) (simp_all add: min_def)

theorem ledger_word_minprefix_exact_guard:
  "0 \<le> initial + ledger_word_minprefix bs \<longleftrightarrow>
    antihydra_ledger_prefixes_safe initial bs"
proof (induct bs arbitrary: initial)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  let ?d = "2-3*int b"
  let ?m = "ledger_word_minprefix bs"
  have mnonpos: "?m\<le>0" by (rule ledger_word_minprefix_nonpositive)
  have tail:
    "0 \<le> initial+?d+?m \<longleftrightarrow>
      antihydra_ledger_prefixes_safe (initial+?d) bs"
    using Cons.hyps[of "initial+?d"] by (simp add: algebra_simps)
  have minimum:
    "min (min 0 ?d) (?d+?m) = min 0 (?d+?m)"
    using mnonpos by (simp add: min_def; linarith)
  show ?case
    using tail minimum
    by (simp add: min_def; linarith)
qed

lemma antihydra_family_bits_append:
  "antihydra_family_bits a (m+n) =
    antihydra_family_bits a m @
      antihydra_family_bits (antihydra_family_orbit a m) n"
proof (induct m arbitrary: a)
  case 0
  then show ?case by simp
next
  case (Suc m)
  then show ?case by simp
qed

lemma antihydra_family_orbit_add:
  "antihydra_family_orbit a (m+n) =
    antihydra_family_orbit (antihydra_family_orbit a m) n"
  by (induct m arbitrary: a) simp_all

theorem antihydra_startup_total_coordinates:
  "map (antihydra_family_orbit 8) [0,1,2,3] = [8,12,18,27]"
  "antihydra_family_orbit 8 0 - 8 = 0"
  "antihydra_family_orbit 8 (Suc n) - 8 =
    (3*(antihydra_family_orbit 8 n - 8)) div 2 + 4"
  "antihydra_family_orbit 8 n - 1 = mahler_orbit 7 n"
proof -
  have advance: "antihydra_family_orbit 8 (Suc k) =
    antihydra_family_step (antihydra_family_orbit 8 k)" for k
    using antihydra_family_orbit_add[of 8 k 1] by simp
  have first: "antihydra_family_orbit 8 1 = 12"
    using advance[of 0] by (simp add: antihydra_family_step_def)
  have two: "(2::nat) = Suc 1" and three: "(3::nat) = Suc 2" by simp_all
  have second_suc: "antihydra_family_orbit 8 (Suc 1) = 18"
    unfolding advance[of 1] first by (simp add: antihydra_family_step_def)
  have second: "antihydra_family_orbit 8 2 = 18"
    unfolding two by (rule second_suc)
  have third_suc: "antihydra_family_orbit 8 (Suc 2) = 27"
    unfolding advance[of 2] second by (simp add: antihydra_family_step_def)
  have third: "antihydra_family_orbit 8 3 = 27"
    unfolding three by (rule third_suc)
  show "map (antihydra_family_orbit 8) [0,1,2,3] = [8,12,18,27]"
    using first second third by simp
  show "antihydra_family_orbit 8 0 - 8 = 0" by simp
  have lower: "8 \<le> antihydra_family_orbit H k" if "8 \<le> H" for k H
    using that
  proof (induction k arbitrary: H)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    have "H \<le> antihydra_family_step H" unfolding antihydra_family_step_def by simp
    from Suc.prems this have "8 \<le> antihydra_family_step H" by (rule le_trans)
    then show ?case using Suc.IH by simp
  qed
  show "antihydra_family_orbit 8 (Suc n) - 8 =
      (3*(antihydra_family_orbit 8 n - 8)) div 2 + 4"
    unfolding advance[of n] by (rule antihydra_family_excess_step) (rule lower, simp)
  show "antihydra_family_orbit 8 n - 1 = mahler_orbit 7 n"
    by (simp add: antihydra_source_eight_centered_orbit)
qed

lemma antihydra_family_balance_Suc:
  "antihydra_family_balance H initial (Suc n) =
    antihydra_family_balance (antihydra_family_step H)
      (initial + (2 - 3 * int (H mod 2))) n"
  by (simp add: antihydra_family_balance_def algebra_simps)

theorem antihydra_family_centered_balance:
  "antihydra_family_balance (D+1) initial n = initial + ledger_at D n"
proof -
  have split: "ledger_at D (Suc k) = ledger_at D 1 + ledger_at (mahler_D_step D) k" for k D
  proof (induction k)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    have shifted: "mahler_orbit D (Suc k) = mahler_orbit (mahler_D_step D) k"
      by (rule mahler_orbit_shift)
    show ?case
      by (simp only: ledger_at.simps(2)[of D "Suc k"]
          ledger_at.simps(2)[of "mahler_D_step D" k] shifted Suc.IH add.assoc)
  qed
  have step: "antihydra_family_step (D+1) = mahler_D_step D + 1" for D
    using centered_return_commutes[of D]
      antihydra_family_step_is_total_skew[of "D+1"] by simp
  have delta: "2 - 3 * int ((D+1) mod 2) = ledger_at D 1" for D
    by (cases D rule: nat_mod_two_cases; simp add: mod_Suc algebra_simps)
  show ?thesis
  proof (induction n arbitrary: D initial)
    case 0
    then show ?case by (simp add: antihydra_family_balance_def)
  next
    case (Suc n)
    have advance: "ledger_at D (Suc n) = ledger_at D 1 + ledger_at (mahler_D_step D) n"
      by (rule split)
    show ?case
      using Suc.IH[where D="mahler_D_step D" and initial="initial + ledger_at D 1"]
      by (simp only: antihydra_family_balance_Suc step delta advance add.assoc)
  qed
qed

lemma skew_word_A [simp]: "sk_A (skew_word bs) = 3^length bs"
  by (induct bs) (simp_all add: skew_identity_def skew_atom_def skew_then_def)

lemma skew_word_D [simp]: "sk_D (skew_word bs) = 2^length bs"
  by (induct bs) (simp_all add: skew_identity_def skew_atom_def skew_then_def)

lemma family_skew_selectors [simp]:
  "sk_A (skew_then x y) = sk_A y*sk_A x"
  "sk_D (skew_then x y) = sk_D y*sk_D x"
  "sk_J (skew_then x y) = sk_A y*sk_J x+sk_J y*sk_D x"
  "sk_A (skew_atom b) = 3"
  "sk_D (skew_atom b) = 2"
  "sk_J (skew_atom b) = -int b"
  by (simp_all add: skew_then_def skew_atom_def)

theorem antihydra_arithmetic_block_skew_application:
  "sk_D (antihydra_arithmetic_block a n) *
      int (antihydra_family_orbit a n) =
    skew_numerator (antihydra_arithmetic_block a n) (int a)"
proof (induct n arbitrary: a)
  case 0
  then show ?case
    by (simp add: antihydra_arithmetic_block_def skew_identity_def
        skew_numerator_def)
next
  case (Suc n)
  let ?b = "a mod 2"
  let ?next = "antihydra_family_step a"
  have binary: "?b<2" by simp
  have first: "2*int ?next = 3*int a-int ?b"
    by (rule antihydra_family_step_skew_equation)
  have IH:
    "sk_D (antihydra_arithmetic_block ?next n) *
        int (antihydra_family_orbit ?next n) =
      skew_numerator (antihydra_arithmetic_block ?next n) (int ?next)"
    by (rule Suc.hyps)
  have IH_expanded:
    "2^n * int (antihydra_family_orbit ?next n) =
      sk_J (antihydra_arithmetic_block ?next n) + 3^n * int ?next"
    using IH
    by (simp add: antihydra_arithmetic_block_def skew_numerator_def
        algebra_simps)
  have block_step:
    "antihydra_arithmetic_block a (Suc n) =
      skew_then (skew_atom ?b) (antihydra_arithmetic_block ?next n)"
    by (simp add: antihydra_arithmetic_block_def)
  have orbit_step:
    "antihydra_family_orbit a (Suc n) =
      antihydra_family_orbit ?next n"
    by simp
  have Arest: "sk_A (antihydra_arithmetic_block ?next n) = 3^n"
    by (simp add: antihydra_arithmetic_block_def)
  have Drest: "sk_D (antihydra_arithmetic_block ?next n) = 2^n"
    by (simp add: antihydra_arithmetic_block_def)
  have reduced:
    "sk_D (antihydra_arithmetic_block ?next n) * 2 *
        int (antihydra_family_orbit ?next n) =
      sk_A (antihydra_arithmetic_block ?next n) * 3 * int a +
        (sk_A (antihydra_arithmetic_block ?next n) * -int ?b +
          sk_J (antihydra_arithmetic_block ?next n) * 2)"
  proof -
    have "sk_D (antihydra_arithmetic_block ?next n) * 2 *
        int (antihydra_family_orbit ?next n) =
      2 * (2^n * int (antihydra_family_orbit ?next n))"
      using Drest by (simp add: algebra_simps)
    also have "... = 2 *
        (sk_J (antihydra_arithmetic_block ?next n) + 3^n * int ?next)"
      using IH_expanded by simp
    also have "... = 2*sk_J (antihydra_arithmetic_block ?next n) +
        3^n * (2*int ?next)"
      by (simp add: algebra_simps)
    also have "... = 2*sk_J (antihydra_arithmetic_block ?next n) +
        3^n * (3*int a-int ?b)"
      using first by simp
    also have "... =
      sk_A (antihydra_arithmetic_block ?next n) * 3 * int a +
        (sk_A (antihydra_arithmetic_block ?next n) * -int ?b +
          sk_J (antihydra_arithmetic_block ?next n) * 2)"
      using Arest by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  show ?case
    unfolding block_step orbit_step skew_numerator_def
    apply (simp only: family_skew_selectors)
    by (rule reduced)
qed

theorem antihydra_arithmetic_block_composition:
  "antihydra_arithmetic_block a (m+n) =
    skew_then (antihydra_arithmetic_block a m)
      (antihydra_arithmetic_block (antihydra_family_orbit a m) n)"
  unfolding antihydra_arithmetic_block_def
  using antihydra_family_bits_append[of a m n] skew_word_append by simp

theorem antihydra_arithmetic_block_ledger_projection:
  "sk_delta (antihydra_arithmetic_block a n) =
      antihydra_family_balance a 0 n"
  "sk_minprefix (antihydra_arithmetic_block a n) =
      antihydra_family_minimum a 0 n"
  unfolding antihydra_arithmetic_block_def antihydra_family_balance_def
    antihydra_family_minimum_def
  using skew_word_induces_ledger_geometry[of "antihydra_family_bits a n"]
  by simp_all

theorem antihydra_block_safe_exactly_all_prefixes:
  "antihydra_block_safe a initial n \<longleftrightarrow>
    antihydra_ledger_prefixes_safe initial (antihydra_family_bits a n)"
  unfolding antihydra_block_safe_def antihydra_family_minimum_def
  by (rule ledger_word_minprefix_exact_guard)

lemma antihydra_block_safe_Suc:
  "antihydra_block_safe H initial (Suc n) \<longleftrightarrow>
    0 \<le> initial \<and> antihydra_block_safe (antihydra_family_step H)
      (initial + (2 - 3 * int (H mod 2))) n"
  by (simp add: antihydra_block_safe_exactly_all_prefixes)

theorem antihydra_block_safe_iff_balances:
  "antihydra_block_safe H initial n \<longleftrightarrow>
    (\<forall>j\<le>n. 0 \<le> antihydra_family_balance H initial j)"
proof (induction n arbitrary: H initial)
  case 0
  then show ?case
    by (simp add: antihydra_block_safe_exactly_all_prefixes antihydra_family_balance_def)
next
  case (Suc n)
  show ?case
    by (simp only: antihydra_block_safe_Suc Suc.IH
        less_Suc_eq_le[symmetric] All_less_Suc2
        antihydra_family_balance_Suc;
        simp add: antihydra_family_balance_def)
qed

theorem antihydra_first_failed_step:
  assumes before: "antihydra_block_safe H initial n"
    and failed: "\<not> antihydra_block_safe H initial (Suc n)"
  shows "antihydra_family_balance H initial n = 0"
    and "odd (antihydra_family_orbit H n)"
proof -
  let ?state = "antihydra_family_orbit H n"
  let ?balance = "antihydra_family_balance H initial"
  have safe: "0 \<le> ?balance n"
    using before unfolding antihydra_block_safe_iff_balances by simp
  have unsafe: "?balance (Suc n) < 0"
    using before failed unfolding antihydra_block_safe_iff_balances
    by (auto simp: le_Suc_eq)
  have append: "ledger_word_delta (bs @ [bit]) = ledger_word_delta bs + (2-3*int bit)"
    for bs bit by (induct bs) (simp_all add: algebra_simps)
  have bits: "antihydra_family_bits H (Suc n) =
      antihydra_family_bits H n @ [?state mod 2]"
    using antihydra_family_bits_append[of H n 1] by simp
  have update: "?balance (Suc n) = ?balance n + (2 - 3 * int (?state mod 2))"
    unfolding antihydra_family_balance_def bits append by (simp add: algebra_simps)
  from safe unsafe update show "odd ?state" by (cases "even ?state") auto
  from safe unsafe update this show "?balance n = 0"
    by (simp add: odd_iff_mod_2_eq_one; linarith)
qed

theorem antihydra_family_primary_independent_of_ledger:
  "fst (antihydra_family_orbit a n, antihydra_family_balance a initial n) =
    antihydra_family_orbit a n"
  by simp

theorem antihydra_guarded_before_failure_agrees:
  assumes safe: "antihydra_block_safe a initial n"
  shows "antihydra_guarded_block_apply a initial n =
    Some (antihydra_family_orbit a n,
      antihydra_family_balance a initial n)"
  using safe by (simp add: antihydra_guarded_block_apply_def)

theorem antihydra_first_failed_block_refuses:
  assumes unsafe: "\<not> antihydra_block_safe a initial n"
  shows "antihydra_guarded_block_apply a initial n = None"
  using unsafe by (simp add: antihydra_guarded_block_apply_def)

corollary antihydra_source_eight_guarded_prefix:
  assumes "antihydra_block_safe 8 0 n"
  shows "antihydra_guarded_block_apply 8 0 n =
    Some (mahler_orbit 7 n+1, antihydra_family_balance 8 0 n)"
  using antihydra_guarded_before_failure_agrees[OF assms]
    antihydra_source_eight_centered_orbit[of n] by simp

text \<open>The guarded option above isolates the precise arithmetic boundary:
safe prefixes agree with the total family iteration, while the first unsafe
block is refused.  It does not identify cylinder roof counts with a literal
six-state TM run, and it does not prove that every source-eight prefix is safe.\<close>

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms antihydra_family_step_is_total_skew
      antihydra_family_step_skew_equation antihydra_family_centered_orbit
      antihydra_family_step_floor antihydra_family_excess_step
      antihydra_startup_total_coordinates antihydra_family_centered_balance
      antihydra_source_eight_centered_orbit
      antihydra_family_bits_length antihydra_family_bits_binary
      ledger_word_minprefix_nonpositive ledger_word_minprefix_exact_guard
      antihydra_family_bits_append antihydra_family_orbit_add
      skew_word_A skew_word_D antihydra_arithmetic_block_skew_application
      antihydra_arithmetic_block_composition
      antihydra_arithmetic_block_ledger_projection
      antihydra_block_safe_exactly_all_prefixes antihydra_block_safe_iff_balances
      antihydra_first_failed_step
      antihydra_family_primary_independent_of_ledger
      antihydra_guarded_before_failure_agrees antihydra_first_failed_block_refuses
      antihydra_source_eight_guarded_prefix}) then ()
    else error "Antihydra family iteration proof depends on an oracle";
\<close>

end
