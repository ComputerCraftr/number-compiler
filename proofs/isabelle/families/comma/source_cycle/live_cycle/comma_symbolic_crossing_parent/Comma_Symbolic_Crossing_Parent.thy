theory Comma_Symbolic_Crossing_Parent
  imports Comma_Symbolic_Round_Unique.Comma_Symbolic_Round_Unique
    Comma_Decimal_Root_Pure.Comma_Decimal_Root_Pure
begin

text \<open>The last edge of a normalized crossing is the actual 9-to-1
source edge, independently of any bound on the number of rounds.\<close>

theorem comma_symbolic_crossing_parent:
  assumes exponent: "5 \<le> p" and admitted: "comma_round_admitted source"
    and delta: "comma_round_delta source = 0"
    and receipt: "comma_symbolic_round_receipt p source =
      (elapsed,terminal,Comma_Round_Cross terminal)"
  shows "0 < elapsed \<and>
    comma_parent (comma_chart_value p terminal) < 10 ^ (Suc p) \<and>
    comma_child (comma_parent (comma_chart_value p terminal)) (comma_chart_value p terminal)"
  using admitted delta receipt exponent
proof (induction p source arbitrary: elapsed terminal rule: comma_symbolic_round_receipt.induct[case_names round])
  case (round p source)
  obtain target move where packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,move)"
    by (cases "comma_decisive_endpoint_packet (p mod 924) source") auto
  have target: "target = comma_decisive_sector_target (p mod 924) source"
    using packet by (simp add: comma_decisive_endpoint_packet_def Let_def)
  have target_admitted: "comma_round_admitted target"
    using comma_decisive_packet_target_admitted[OF round.prems(1), of "p mod 924"] packet by simp
  have target_delta: "comma_round_delta target = 0"
    using comma_decisive_sector_target_delta[of "p mod 924" source] target round.prems(2) by simp
  obtain f d h where near: "target = Comma_Near f d h"
    using comma_decisive_sector_target_near[OF round.prems(1), of "p mod 924"] target by blast
  have d: "d = 0" using target_delta near by simp
  show ?case
  proof (cases move)
    case (Comma_Next successor)
    have next_packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,Comma_Next successor)"
      using packet Comma_Next by simp
    have finite: "comma_finite_step (p mod 924) target = Comma_Next successor"
      using next_packet by (auto simp: comma_decisive_endpoint_packet_def Let_def comma_fast_step_correct)
    have successor_admitted: "comma_round_admitted successor"
      by (rule comma_round_next_admitted[OF target_admitted finite])
    show ?thesis
    proof (cases "comma_round_crossing target successor")
      case True
      have eq: "elapsed = Suc (comma_symbolic_sector_duration p source)" "terminal = successor"
        using round.prems packet Comma_Next True
        by (subst (asm) comma_symbolic_round_receipt.simps; auto simp: Let_def)+
      have f: "f = 9" using True near by (cases successor) (auto simp: comma_round_crossing_def)
      have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
        using target_admitted near by simp_all
      have sector: "comma_sector f (p+d) (comma_chart_value p target)"
        using comma_near_chart_checked_sector[OF bounds(1,2) round.prems(4) bounds(3,4), of d] near by simp
      have below: "comma_chart_value p target < 10 ^ (Suc p)"
        using sector f d by (simp add: comma_sector_def power_Suc)
      have path: "comma_literal_path 1 (comma_chart_value p target) (comma_chart_value p successor)"
        using comma_symbolic_decisive_next_physical(3)[OF round.prems(1) round.prems(4) next_packet] .
      have edge: "comma_child (comma_chart_value p target) (comma_chart_value p successor)"
        using path by (auto elim: comma_literal_path.cases)
      have parent: "comma_parent (comma_chart_value p successor) = comma_chart_value p target"
        by (rule comma_child_parent[OF edge])
      show ?thesis using eq below edge parent by simp
    next
      case False
      have successor_delta: "comma_round_delta successor = 0"
        using comma_round_next_delta[OF target_admitted finite] False target_delta by simp
      obtain n last result where tail:
        "comma_symbolic_round_receipt p successor = (n,last,result)"
        by (cases "comma_symbolic_round_receipt p successor") (auto split: prod.splits)
      have tail_cross: "comma_symbolic_round_receipt p successor = (n,terminal,Comma_Round_Cross terminal)"
        using round.prems packet Comma_Next False tail
        by (subst (asm) comma_symbolic_round_receipt.simps; auto simp: Let_def)
      have elapsed: "elapsed = Suc (comma_symbolic_sector_duration p source) + n"
        using round.prems packet Comma_Next False tail
        by (subst (asm) comma_symbolic_round_receipt.simps; auto simp: Let_def)
      have tail_result: "0 < n \<and>
          comma_parent (comma_chart_value p terminal) < 10 ^ Suc p \<and>
          comma_child (comma_parent (comma_chart_value p terminal)) (comma_chart_value p terminal)"
        using round.IH round.prems packet Comma_Next False successor_admitted successor_delta tail_cross
        by (auto simp: Let_def)
      show ?thesis using elapsed tail_result by simp
    qed
  qed (use round.prems packet in \<open>subst (asm) comma_symbolic_round_receipt.simps; auto simp: Let_def\<close>)+
qed

ML \<open>
  val checked = @{thms comma_symbolic_crossing_parent};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Symbolic crossing parent"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
