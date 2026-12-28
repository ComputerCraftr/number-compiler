theory Five_Reverse_Wake_Mover_No_Closed_Source
  imports Five_Reverse_Physical_Interior_Readout.Five_Reverse_Wake_Mover_Six_Pair
begin

text \<open>Each checked packet is cut from the retained physical suffix.
An arbitrary finite chain can carry a supplier count, but a closed pair of
that count and the same finite residual is not a positive-time return. A new
source acquisition is a separate authority and is not excluded here.\<close>

theorem five_wake_retained_source_no_positive_return:
  fixes w suffix :: "nat list" and q :: "nat \<Rightarrow> nat list"
    and count a b :: "nat \<Rightarrow> nat" and p k h n :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (count 0) five_wake_clear_supplier) @ q 0 @ suffix"
    and packets: "\<And>i. i < n \<Longrightarrow>
      five_wake_mover_packet (count i) (q i) (count (Suc i)) (q (Suc i)) (a i) (b i)"
  shows "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
        concat (replicate (count n) five_wake_clear_supplier) @ q n @ tail"
    "count 0 \<le> count n \<Longrightarrow> length (q n) + 2*n \<le> length (q 0)"
    "\<lbrakk>count 0 \<le> count n; q n = q 0\<rbrakk> \<Longrightarrow> n = 0"
proof -
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
        concat (replicate (count n) five_wake_clear_supplier) @ q n @ tail"
    by (rule five_wake_mover_packet_horizon
      [where w=w and suffix=suffix and q=q and count=count and a=a and b=b
        and p=p and k=k and h=h and n=n, OF phase dec clear source packets])
  have potential: "4*count n + length (q n) + 2*n \<le> 4*count 0 + length (q 0)"
    by (rule five_wake_mover_packet_horizon_potential
      [where n=n and q=q and count=count and a=a and b=b]) (rule packets)
  show "count 0 \<le> count n \<Longrightarrow> length (q n) + 2*n \<le> length (q 0)"
    using potential by arith
  show "\<lbrakk>count 0 \<le> count n; q n = q 0\<rbrakk> \<Longrightarrow> n = 0"
  proof -
    assume ordered: "count 0 \<le> count n" and same: "q n = q 0"
    have length_same: "length (q n) = length (q 0)" using same by simp
    show "n = 0" using potential ordered length_same by arith
  qed
qed

ML \<open>
  val checked = @{thms five_wake_retained_source_no_positive_return};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted retained wake source obstruction";
\<close>
end
