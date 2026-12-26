theory Double_Reverse_Rail_Prefix_Driver
  imports Double_Reverse_Rail_Growing_Windows.Double_Reverse_Rail_Growing_Windows
begin

text \<open>The source driver is the actual oriented physical prefix, rather
than an independently supplied phase table. The only periodicity premise
below is the return of that prefix at the end of one period.\<close>

definition rail_151_prefix where
  "rail_151_prefix n = take 150 (if even n then rail_151_row n else rev (rail_151_row n))"

definition rail_151_digit where
  "rail_151_digit n = rail_digit False 151 (rail_151_row n) n"

definition rail_151_prefix_action where
  "rail_151_prefix_action n prefix =
    (if even n then
      if n mod 4 = 2 then 1 # take (150-1) (aperture_row prefix 0 True)
      else aperture_row prefix (5 * threshold5_digit (rail_151_digit n)) True
    else aperture_row prefix 0 False)"

lemma rail_151_prefix_physical_step:
  "rail_151_prefix (Suc n) = rail_151_prefix_action n (rail_151_prefix n)"
proof -
  have step: "rail_151_row (Suc n) = reflected_physical_word 2 (rail_151_row n)"
    by (simp only: add_Suc_right funpow.simps comp_apply)
  have dec: "reflected_decimal (rail_151_row n)"
    by (rule seed196_physical_decimal)
  have fit: "150 < length (rail_151_row n)" using rail_151_room[of n] by arith
  have next_fit: "150 \<le> length (reflected_physical_word 2 (rail_151_row n))"
    using rail_151_room[of "Suc n"] by (simp only: step; arith)
  show ?thesis
  proof (cases "even n")
    case False
    have prefix: "take 150 (reflected_physical_word 2 (rail_151_row n)) =
        aperture_row (take 150 (rev (rail_151_row n))) 0 False"
      by (rule rail_left_zero_prefix[OF dec]) (use fit next_fit in arith)+
    show ?thesis using prefix False
      by (simp add: rail_151_prefix_def rail_151_prefix_action_def step)
  next
    case True
    note width = rail_151_width[OF True]
    show ?thesis
    proof (cases "n mod 4 = 2")
      case growing: True
      have growth: "length (reflected_physical_word 2 (rail_151_row n)) =
          Suc (length (rail_151_row n))"
        using width growing by (simp only: step if_True)
      have prefix: "take 150 (rev (reflected_physical_word 2 (rail_151_row n))) =
          1 # take (150-1) (aperture_row (take 150 (rail_151_row n)) 0 True)"
        by (rule rail_growing_prefix[OF dec _ _ growth]) (use fit in arith)+
      show ?thesis using prefix True growing
        by (simp add: rail_151_prefix_def rail_151_prefix_action_def step)
    next
      case stable_phase: False
      have stable: "length (reflected_physical_word 2 (rail_151_row n)) =
          length (rail_151_row n)"
        using width stable_phase by (simp only: step if_False)
      have prefix: "take 150 (rev (reflected_physical_word 2 (rail_151_row n))) =
          aperture_row (take 150 (rail_151_row n))
            (5 * threshold5_digit (rail_151_row n ! 150)) True"
        by (rule rail_right_prefix_feedback[OF dec fit stable])
      show ?thesis using prefix True stable_phase
        by (simp add: rail_151_prefix_def rail_151_prefix_action_def rail_151_digit_def
          rail_digit_def step)
    qed
  qed
qed

lemma rail_151_digit_period:
  "rail_151_digit (n+384) = rail_151_digit n"
  using seed196_cut151_period384[of n]
  by (simp only: rail_151_digit_def add.assoc)

lemma rail_151_prefix_action_period:
  "rail_151_prefix_action (n+384) prefix = rail_151_prefix_action n prefix"
  by (simp add: rail_151_prefix_action_def rail_151_digit_period)

lemma rail_151_prefix_period:
  assumes returned: "rail_151_prefix 384 = rail_151_prefix 0"
  shows "rail_151_prefix (n+384) = rail_151_prefix n"
proof (induction n)
  case 0
  then show ?case using returned by simp
next
  case (Suc n)
  have next_index: "Suc n + 384 = Suc (n+384)" by simp
  show ?case
    by (simp only: next_index rail_151_prefix_physical_step rail_151_prefix_action_period Suc.IH)
qed

lemma rail_151_prefix_mod:
  assumes returned: "rail_151_prefix 384 = rail_151_prefix 0"
  shows "rail_151_prefix (n mod 384) = rail_151_prefix n"
proof -
  have shifts: "rail_151_prefix (a + 384*k) = rail_151_prefix a" for a k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have "a + 384 * Suc k = (a + 384*k) + 384" by (simp add: algebra_simps)
    then show ?case using rail_151_prefix_period[OF returned, of "a+384*k"] Suc.IH by simp
  qed
  have decomposition: "n mod 384 + 384 * (n div 384) = n"
    using mod_mult_div_eq[of n 384] by (simp add: add.commute mult.commute)
  show ?thesis using shifts[of "n mod 384" "n div 384"] by (simp only: decomposition)
qed

corollary rail_151_source_driver:
  assumes returned: "rail_151_prefix 384 = rail_151_prefix 0"
  shows "rail_151_prefix (Suc p mod 384) =
    (if even p then
      if p mod 4 = 2 then 1 # take (150-1) (aperture_row (rail_151_prefix p) 0 True)
      else aperture_row (rail_151_prefix p) (5 * threshold5_digit (rail_151_digit p)) True
     else aperture_row (rail_151_prefix p) 0 False)"
  by (simp only: rail_151_prefix_mod[OF returned] rail_151_prefix_physical_step
      rail_151_prefix_action_def)

ML \<open>
  val checked = @{thms rail_151_prefix_physical_step rail_151_digit_period
    rail_151_prefix_action_period rail_151_prefix_period rail_151_prefix_mod rail_151_source_driver};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical prefix driver";
\<close>

end
