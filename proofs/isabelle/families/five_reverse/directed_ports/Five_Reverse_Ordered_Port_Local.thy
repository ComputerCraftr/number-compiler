theory Five_Reverse_Ordered_Port_Local
  imports Five_Reverse.Five_Reverse_Point_Receiving
begin

text \<open>These are local four-channel facts for the existing physical
five-reverse stencil. A finite source owner and its two exterior seams must
still issue the corresponding ordered trace.\<close>

definition five_directed_ports :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat" where
  "five_directed_ports a b c =
    (b div 2, five_stage_digit a b div 2,
      b mod 2, five_stage_digit b c mod 2)"

lemma five_directed_output_from_ports:
  "five_point_stencil a b c =
    (let (c1,c2,r1,r2) = five_directed_ports a b c in 5*r2+c2)"
  by (simp add: five_directed_ports_def five_point_stencil_stage_join Let_def)

lemma five_stage_digit_bound:
  assumes "a < 10" "b < 10"
  shows "five_stage_digit a b < 10"
  using assms by (simp add: five_stage_digit_def; presburger)

lemma five_stage_digit_complement:
  assumes "a < 10" "b < 10"
  shows "five_stage_digit (9-a) (9-b) = 9 - five_stage_digit a b"
  using assms by (simp add: five_stage_digit_def; presburger)

lemma five_directed_carry_complement:
  assumes "a < 10" "b < 10" "c < 10"
  shows "five_directed_ports (9-a) (9-b) (9-c) =
    (let (c1,c2,r1,r2) = five_directed_ports a b c in
      (4-c1,4-c2,1-r1,1-r2))"
  using assms five_stage_digit_bound[OF assms(1,2)]
    five_stage_digit_bound[OF assms(2,3)]
    five_stage_digit_complement[OF assms(1,2)]
    five_stage_digit_complement[OF assms(2,3)]
  by (simp add: five_directed_ports_def Let_def; presburger)

ML \<open>
  val checked = @{thms five_directed_output_from_ports five_stage_digit_bound
    five_stage_digit_complement five_directed_carry_complement};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Five-reverse directed ports depend on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped five-reverse port proof" else ();
\<close>
end
