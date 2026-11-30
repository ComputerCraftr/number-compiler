theory Comma_Source_Guarded_Join
  imports Comma_Source_Clock_Partition.Comma_Source_Class_Guards
begin

unbundle bit_operations_syntax

text \<open>Ordered source actions intersect the left support with the pullback
of the receiving phase. A terminal is absorbing; the first terminal's elapsed
number of completed decades is retained separately from the terminal label.\<close>

fun comma_guard_lift_stop :: "nat \<Rightarrow> comma_guarded_decade \<Rightarrow> comma_guarded_decade" where
  "comma_guard_lift_stop n (Comma_Guarded_Stop elapsed terminal) =
    Comma_Guarded_Stop (n+elapsed) terminal"
| "comma_guard_lift_stop n (Comma_Guarded_Live target) = Comma_Guarded_Live target"
| "comma_guard_lift_stop n Comma_Guarded_Invalid = Comma_Guarded_Invalid"

definition comma_guarded_receiver ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> comma_guarded_decade) list \<Rightarrow>
    (nat \<times> comma_guarded_decade) list"
where
  "comma_guarded_receiver n incoming right =
    filter (\<lambda>(guard,_). guard\<noteq>0)
      (map (\<lambda>(guard,result).
        (incoming AND comma_rotate_phase n guard,comma_guard_lift_stop n result)) right)"

definition comma_guarded_decade_join ::
  "nat \<Rightarrow> (nat \<times> comma_guarded_decade) list \<Rightarrow>
    (nat \<Rightarrow> (nat \<times> comma_guarded_decade) list) \<Rightarrow>
    (nat \<times> comma_guarded_decade) list"
where
  "comma_guarded_decade_join n left right =
    concat (map (\<lambda>(guard,result). case result of
      Comma_Guarded_Live child \<Rightarrow> comma_guarded_receiver n guard (right child)
    | _ \<Rightarrow> [(guard,result)]) left)"

lemma comma_guard_rotate_phase_bit:
  assumes "phase < 924"
  shows "bit (comma_rotate_phase n bits) phase = bit bits ((phase+n) mod 924)"
  using comma_rotate_phase_member[OF assms, of n bits] assms
  by (simp add: comma_phase_member_def)

lemma comma_guarded_receiver_point:
  assumes phase: "phase < 924"
  shows "(\<exists>g. (g,result) \<in> set (comma_guarded_receiver n incoming right) \<and> bit g phase) =
    (bit incoming phase \<and> (\<exists>g out. (g,out) \<in> set right \<and>
      bit g ((phase+n) mod 924) \<and> result=comma_guard_lift_stop n out))"
proof
  assume "\<exists>g. (g,result) \<in> set (comma_guarded_receiver n incoming right) \<and> bit g phase"
  then obtain g out where member: "(g,out) \<in> set right"
    and active: "bit (incoming AND comma_rotate_phase n g) phase"
    and result: "result = comma_guard_lift_stop n out"
    by (auto simp: comma_guarded_receiver_def split: prod.splits)
  have left: "bit incoming phase" and right: "bit g ((phase+n) mod 924)"
    using active phase by (simp_all add: bit_and_iff comma_guard_rotate_phase_bit)
  show "bit incoming phase \<and> (\<exists>g out. (g,out) \<in> set right \<and>
      bit g ((phase+n) mod 924) \<and> result=comma_guard_lift_stop n out)"
    using left right member result by blast
next
  assume "bit incoming phase \<and> (\<exists>g out. (g,out) \<in> set right \<and>
      bit g ((phase+n) mod 924) \<and> result=comma_guard_lift_stop n out)"
  then obtain g out where member: "(g,out) \<in> set right" and left: "bit incoming phase"
    and right: "bit g ((phase+n) mod 924)" and result: "result=comma_guard_lift_stop n out" by blast
  have active: "bit (incoming AND comma_rotate_phase n g) phase"
    using left right phase by (simp add: bit_and_iff comma_guard_rotate_phase_bit)
  have nonzero: "incoming AND comma_rotate_phase n g \<noteq> 0"
  proof
    assume "incoming AND comma_rotate_phase n g = 0"
    with active show False by (simp add: bit_iff_odd)
  qed
  have "(incoming AND comma_rotate_phase n g,result) \<in> set (comma_guarded_receiver n incoming right)"
    using member result nonzero by (auto simp: comma_guarded_receiver_def)
  then show "\<exists>g. (g,result) \<in> set (comma_guarded_receiver n incoming right) \<and> bit g phase"
    using active by blast
qed

lemma comma_guarded_join_point:
  assumes phase: "phase < 924"
  shows "(\<exists>g. (g,result) \<in> set (comma_guarded_decade_join n left right) \<and> bit g phase) =
    ((\<exists>g child. (g,Comma_Guarded_Live child) \<in> set left \<and> bit g phase \<and>
         (\<exists>h out. (h,out) \<in> set (right child) \<and> bit h ((phase+n) mod 924) \<and>
           result=comma_guard_lift_stop n out)) \<or>
      (\<exists>g. (g,result) \<in> set left \<and> bit g phase \<and>
        (case result of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True)))"
proof
  assume "\<exists>g. (g,result) \<in> set (comma_guarded_decade_join n left right) \<and> bit g phase"
  then obtain g incoming row_contents where member: "(incoming,row_contents) \<in> set left"
    and active: "bit g phase" and selected: "(g,result) \<in> set
      (case row_contents of Comma_Guarded_Live child \<Rightarrow> comma_guarded_receiver n incoming (right child)
        | _ \<Rightarrow> [(incoming,row_contents)])"
    by (auto simp: comma_guarded_decade_join_def split: prod.splits)
  show "(\<exists>g child. (g,Comma_Guarded_Live child) \<in> set left \<and> bit g phase \<and>
         (\<exists>h out. (h,out) \<in> set (right child) \<and> bit h ((phase+n) mod 924) \<and>
           result=comma_guard_lift_stop n out)) \<or>
      (\<exists>g. (g,result) \<in> set left \<and> bit g phase \<and>
        (case result of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True))"
  proof (cases row_contents)
    case (Comma_Guarded_Live child)
    have "bit incoming phase \<and> (\<exists>h out. (h,out) \<in> set (right child) \<and>
      bit h ((phase+n) mod 924) \<and> result=comma_guard_lift_stop n out)"
      using selected active comma_guarded_receiver_point[OF phase, of result n incoming "right child"]
        Comma_Guarded_Live by auto
    with member Comma_Guarded_Live show ?thesis by blast
  qed (use selected active member in auto)
next
  assume source: "(\<exists>g child. (g,Comma_Guarded_Live child) \<in> set left \<and> bit g phase \<and>
         (\<exists>h out. (h,out) \<in> set (right child) \<and> bit h ((phase+n) mod 924) \<and>
           result=comma_guard_lift_stop n out)) \<or>
      (\<exists>g. (g,result) \<in> set left \<and> bit g phase \<and>
        (case result of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True))"
  from source show "\<exists>g. (g,result) \<in> set (comma_guarded_decade_join n left right) \<and> bit g phase"
  proof (elim disjE)
    assume "\<exists>g child. (g,Comma_Guarded_Live child) \<in> set left \<and> bit g phase \<and>
      (\<exists>h out. (h,out) \<in> set (right child) \<and> bit h ((phase+n) mod 924) \<and>
        result=comma_guard_lift_stop n out)"
    then obtain incoming child where member: "(incoming,Comma_Guarded_Live child) \<in> set left"
      and active: "bit incoming phase" and rhs: "\<exists>h out. (h,out) \<in> set (right child) \<and>
        bit h ((phase+n) mod 924) \<and> result=comma_guard_lift_stop n out" by blast
    obtain g where row: "(g,result) \<in> set (comma_guarded_receiver n incoming (right child))"
      and selected: "bit g phase"
      using comma_guarded_receiver_point[OF phase, of result n incoming "right child"] active rhs by blast
    let ?branch = "\<lambda>(guard,answer). case answer of
      Comma_Guarded_Live c \<Rightarrow> comma_guarded_receiver n guard (right c)
      | _ \<Rightarrow> [(guard,answer)]"
    have image: "?branch (incoming,Comma_Guarded_Live child) \<in> ?branch ` set left"
      by (rule imageI[OF member])
    have listed: "comma_guarded_receiver n incoming (right child) \<in> set (map ?branch left)"
      using image by simp
    have "(g,result) \<in> set (comma_guarded_decade_join n left right)"
      unfolding comma_guarded_decade_join_def set_concat by (rule UN_I[where B=set, OF listed row])
    with selected show ?thesis by blast
  next
    assume "\<exists>g. (g,result) \<in> set left \<and> bit g phase \<and>
      (case result of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True)"
    then obtain g where member: "(g,result) \<in> set left" and active: "bit g phase"
      and stop: "case result of Comma_Guarded_Live _ \<Rightarrow> False | _ \<Rightarrow> True" by blast
    let ?branch = "\<lambda>(guard,answer). case answer of
      Comma_Guarded_Live c \<Rightarrow> comma_guarded_receiver n guard (right c)
      | _ \<Rightarrow> [(guard,answer)]"
    have image: "?branch (g,result) \<in> ?branch ` set left"
      by (rule imageI[OF member])
    have listed: "?branch (g,result) \<in> set (map ?branch left)" using image by simp
    have local_row: "(g,result) \<in> set (?branch (g,result))"
      using stop by (cases result) auto
    have "(g,result) \<in> set (comma_guarded_decade_join n left right)"
      unfolding comma_guarded_decade_join_def set_concat by (rule UN_I[where B=set, OF listed local_row])
    with active show ?thesis by blast
  qed
qed


ML \<open>
  val checked = @{thms comma_guard_rotate_phase_bit comma_guarded_receiver_point comma_guarded_join_point};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source ordered guarded join" Comma_Proof_Dependency_Audit.symbolic_release_paths checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in ordered join";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped ordered join" else ();
\<close>
end
