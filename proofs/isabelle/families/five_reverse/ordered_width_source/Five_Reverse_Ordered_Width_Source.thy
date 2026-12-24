theory Five_Reverse_Ordered_Width_Source
  imports Five_Reverse_Physical_Prefix_Width.Five_Reverse_Physical_Prefix_Width
    Five_Reverse_Prefix_Guard_Check.Five_Reverse_Prefix_Guard
    Five_Reverse.Five_Reverse_Window_Consumer
begin

text \<open>Two ordered border actions retain both inlet choices and both
width effects.  The action itself does not issue either inlet from a physical
source; that source alignment is stated separately.\<close>

definition five_ordered_two_inlets ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    ((nat \<times> nat) \<times> (nat \<times> nat)) option" where
  "five_ordered_two_inlets head tail first second =
    (case five_reverse_guarded_border_action head tail first of
      None \<Rightarrow> None
    | Some ((middle_head, middle_tail), first_growth) \<Rightarrow>
        map_option (\<lambda>((final_head, final_tail), second_growth).
          ((final_head, final_tail), (first_growth, second_growth)))
          (five_reverse_guarded_border_action middle_head middle_tail second))"

lemma five_ordered_312_first_inlet:
  assumes "first < 5"
  shows "five_reverse_guarded_border_action 312 255 first = Some ((276, 65), 1)"
proof -
  have cases: "first = 0 \<or> first = 1 \<or> first = 2 \<or> first = 3 \<or> first = 4"
    using assms by arith
  show ?thesis using cases
    by (elim disjE; simp add: five_reverse_guarded_border_action_def
        decimal_reverse_block3_def Let_def)
qed

lemma five_ordered_276_second_inlet:
  assumes "second < 5"
  shows "five_reverse_guarded_border_action 276 65 second = Some ((280, 360), 1)"
proof -
  have cases: "second = 0 \<or> second = 1 \<or> second = 2 \<or> second = 3 \<or> second = 4"
    using assms by arith
  show ?thesis using cases
    by (elim disjE; simp add: five_reverse_guarded_border_action_def
        decimal_reverse_block3_def Let_def)
qed

theorem five_ordered_312_two_inlets:
  assumes "first < 5" "second < 5"
  shows "five_ordered_two_inlets 312 255 first second =
    Some ((280, 360), (1, 1))"
  unfolding five_ordered_two_inlets_def
  by (simp only: five_ordered_312_first_inlet[OF assms(1)]
      five_ordered_276_second_inlet[OF assms(2)] option.case map_option_case prod.case)

theorem five_ordered_312_physical_source:
  "five_reverse_step 31200255 = 276001065 \<and>
   five_reverse_step 276001065 = 2800503360 \<and>
   decimal_digit_count 31200255 = 8 \<and>
   decimal_digit_count 276001065 = 9 \<and>
   decimal_digit_count 2800503360 = 10 \<and>
   (31200255::nat) div 10^5 = 312 \<and> (31200255::nat) mod 1000 = 255 \<and>
   (2800503360::nat) div 10^6 = 2800 \<and> (2800503360::nat) mod 1000 = 360 \<and>
   (31200255::nat) mod 10 = 5 \<and> (2800503360::nat) mod 10 = 0 \<and>
   ((2800503360::nat) div 10) mod 10 = 6 \<and>
   (2580003::nat) mod 45 = 18 \<and> (31200255::nat) mod 45 = 0 \<and>
   (276001065::nat) mod 45 = 0 \<and> (2800503360::nat) mod 45 = 0 \<and>
   (8::nat) - 0 - 3 - 1 = 4 \<and> (10::nat) - 1 - 3 - 1 = 5"
  using five_prefix_physical_continuation_example
  by (simp add: decimal_digit_count.simps)

text \<open>The source fact checks one finite physical pair.  The universally
quantified inlet law is a conditional border composition, not a proof that an
arbitrary physical source issues either inlet or that these rows repeat.  The
general width-4 source-menu and runtime checker refinement remain obligations.\<close>

ML \<open>
  val checked = @{thms five_ordered_312_first_inlet five_ordered_276_second_inlet
    five_ordered_312_two_inlets five_ordered_312_physical_source};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Untrusted ordered source-width proof";
\<close>

end
