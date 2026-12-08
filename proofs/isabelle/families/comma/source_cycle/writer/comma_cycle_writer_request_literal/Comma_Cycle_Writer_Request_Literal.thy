theory Comma_Cycle_Writer_Request_Literal
  imports Comma_Cycle_Writer_Requests.Comma_Cycle_Writer_Requests
    Comma_Symbolic_N2_First_Round.Comma_Symbolic_N2_Phase11_Round
begin

text \<open>The first checked cycle point has two certified Cross receipts and
one terminal round, so its complete round request list can be materialized
without a candidate replay. These concrete equations are a pilot for a
batched issuer; they do not claim the whole cycle is serialized.\<close>

lemma comma_n2_literal_request_controls:
  "comma_decisive_endpoint_round 10 (Comma_Near 1 0 1) = Comma_Round_Cross (Comma_Entry 1 1 19)"
  "comma_decisive_endpoint_round 11 (Comma_Entry 1 0 19) = Comma_Round_Cross (Comma_Entry 1 1 70)"
proof -
  note first = comma_symbolic_round_receipt_control[of 10 "comma_finite_initial (Comma_N,2,10)"]
  show "comma_decisive_endpoint_round 10 (Comma_Near 1 0 1) = Comma_Round_Cross (Comma_Entry 1 1 19)"
    using first comma_symbolic_n2_first_crossing by (simp add: comma_finite_initial_def)
  note second = comma_symbolic_round_receipt_control[of 11 "Comma_Entry 1 0 19"]
  show "comma_decisive_endpoint_round 11 (Comma_Entry 1 0 19) = Comma_Round_Cross (Comma_Entry 1 1 70)"
    using second comma_symbolic_n2_phase11_round_from_1 by simp
qed



ML_file "cycle_control_issuer.ML"
ML_file "request_literal.ML"
local_setup \<open>Comma_Cycle_Request_Literal.publish "Comma_Cycle_Writer_Request_Literal"
  @{term "10::nat"} @{term "Comma_Near 1 0 1"} @{term "2::nat"}
  @{thms comma_n2_literal_request_controls} "comma_n2_issued_literal_round_requests"\<close>


lemma comma_n2_literal_round_requests:
  "comma_point_round_requests 10 (Comma_Near 1 0 1) 2 =
    [(10,Comma_Near 1 0 1),(11,Comma_Entry 1 0 19),(12,Comma_Entry 1 0 70)]"
  by (rule comma_n2_issued_literal_round_requests)

ML \<open>
  val checked = @{thms comma_n2_literal_request_controls comma_n2_literal_round_requests
    comma_n2_issued_literal_round_requests};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Literal N2 writer requests"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
