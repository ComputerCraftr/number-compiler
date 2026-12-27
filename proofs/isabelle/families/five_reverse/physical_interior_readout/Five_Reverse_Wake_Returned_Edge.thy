theory Five_Reverse_Wake_Returned_Edge
  imports Five_Reverse_Ordered_Wake
begin

text \<open>The returned units edge is a finite source fact.  It does not
identify the opposite face or establish a return of the whole word.\<close>

lemma five_wake_first_two_return_phase:
  assumes "p < 6"
  shows "take 2 (five_wake_edge p) = take 2 (five_wake_edge 0) \<longleftrightarrow> p = 0"
  using five_wake_phase_cases[OF assms]
  by (elim disjE; simp_all add: five_wake_edge_def five_wake_word_def five_wake_A_def five_wake_L_def)

theorem five_wake_returned_source_edge:
  fixes w suffix :: "nat list" and k T q :: nat
  assumes dec: "reflected_decimal w"
    and source: "w = five_wake_issued 0 k T @ suffix"
    and time: "6*q \<le> T"
  shows "take (length (five_wake_edge 0)) ((five_point_two_word ^^ (6*q)) w) =
      take (length (five_wake_edge 0)) w"
    "\<exists>tail. (five_point_two_word ^^ (6*q)) w =
      five_wake_issued 0 (k+q) (T-6*q) @ tail"
proof -
  have phase: "(0::nat) < 6" by simp
  have result: "\<exists>tail. (five_point_two_word ^^ (6*q)) w =
      five_wake_issued 0 (k+q) (T-6*q) @ tail"
    using five_wake_issued_horizon[OF phase dec source time] by simp
  then obtain tail where returned: "(five_point_two_word ^^ (6*q)) w =
      five_wake_issued 0 (k+q) (T-6*q) @ tail" by (rule exE)
  have initial_edge: "take (length (five_wake_edge 0)) w = five_wake_edge 0"
    using source by (simp add: five_wake_issued_def)
  have returned_edge: "take (length (five_wake_edge 0)) ((five_point_two_word ^^ (6*q)) w) =
      five_wake_edge 0"
    using returned by (simp add: five_wake_issued_def)
  show "take (length (five_wake_edge 0)) ((five_point_two_word ^^ (6*q)) w) =
      take (length (five_wake_edge 0)) w"
    using initial_edge returned_edge by simp
  show "\<exists>tail. (five_point_two_word ^^ (6*q)) w =
      five_wake_issued 0 (k+q) (T-6*q) @ tail"
    by (rule result)
qed

ML \<open>
  val checked = @{thms five_wake_first_two_return_phase five_wake_returned_source_edge};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted returned wake edge";
\<close>

end
