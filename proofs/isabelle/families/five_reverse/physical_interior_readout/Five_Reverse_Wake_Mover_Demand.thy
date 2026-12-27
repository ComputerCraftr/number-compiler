theory Five_Reverse_Wake_Mover_Demand
  imports Five_Reverse_Wake_Mover_Source
begin

text \<open>The physical source need only cover the demanded pair index.
For a later index, the already checked cyclic channel theorem compares it
to the preceding six-pair phase; induction reduces that phase to its unique
representative below six. The independent high cone is still demanded.\<close>

theorem five_wake_supplied_demand_channels:
  fixes w suffix :: "nat list" and k h m horizon d :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @ concat (replicate m five_wake_clear_supplier) @ suffix"
    and funded: "horizon \<le> m" and size: "4 \<le> d"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*horizon) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
    and active: "i < horizon"
  shows "five_wake_tick_channels ((five_point_two_word ^^ i) w) =
    five_wake_tick_channels ((five_point_two_word ^^ (i mod 6)) w)"
  using active
proof (induction i rule: less_induct)
  case (less i)
  show ?case
  proof (cases "i < 6")
    case True
    then show ?thesis by simp
  next
    case False
    have smaller: "i-6 < i" and prior_active: "i-6 < horizon" using False less.prems by arith+
    have index: "i-6+6 = i" using False by arith
    have coverage: "i-6+6 \<le> m" using index funded less.prems by arith
    have head: "five_high_physical_face w x = G x"
      if "0 \<le> x" "x < int (d+2*((i-6)+6))" for x :: int
    proof -
      have ibound: "int i < int horizon" using less.prems by simp
      have limit: "x < int (d+2*horizon)" using that(2) index ibound
        by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
      show ?thesis by (rule initial[OF that(1) limit])
    qed
    note physical = five_wake_supplied_cyclic_width_channels
      [where w=w and suffix=suffix and k=k and h=h and m=m and n="i-6" and d=d and G=G,
        OF dec canonical clear source coverage size exterior head returns]
    have phase: "(i-6) mod 6 = i mod 6"
      using arg_cong[OF index, where f="\<lambda>n. n mod 6"] by simp
    note earlier = less.IH[OF smaller prior_active]
    show ?thesis using physical earlier phase index by simp
  qed
qed

text \<open>After six physical pairs, only the part of the original demand
that remains is charged against the still-issued supplier. This is an
arithmetic aperture, not a source-replenishment assumption.\<close>

corollary five_wake_supplied_remaining_after_six:
  fixes w suffix :: "nat list" and k h m horizon :: nat
  assumes dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @ concat (replicate m five_wake_clear_supplier) @ suffix"
    and funded: "horizon \<le> m" and six: "6 \<le> horizon"
  shows "horizon-6 \<le> m-6"
    "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (k+1) h @ concat (replicate (m-6) five_wake_clear_supplier) @ tail"
proof -
  show "horizon-6 \<le> m-6" using funded by arith
  have enough: "6 \<le> m" using funded six by arith
  have zero: "(0::nat) < 6" by simp
  show "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (k+1) h @ concat (replicate (m-6) five_wake_clear_supplier) @ tail"
    using five_wake_supplied_physical_horizon[OF zero dec clear source enough] by simp
qed

ML \<open>
  val checked = @{thms five_wake_supplied_demand_channels five_wake_supplied_remaining_after_six};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted mover demand aperture";
\<close>
end
