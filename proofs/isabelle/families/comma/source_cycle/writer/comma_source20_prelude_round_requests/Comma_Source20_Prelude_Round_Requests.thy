theory Comma_Source20_Prelude_Round_Requests
  imports Comma_Cycle_Writer_Request_Literal.Comma_Cycle_Writer_Request_Literal
    Comma_Source20_Symbolic_Packets.Comma_Source20_Symbolic_Rounds
begin

text \<open>These six requests come from the existing checked source20 round
receipts. The first five round controls Cross to the next decade; the final
round terminates at Fork 2. The crossing count selects a finite projection of
those receipts and is not a search budget or independent semantic authority.\<close>

lemmas comma_source20_prelude_round_certificates =
  comma_source20_round_receipts(1) comma_source20_round_receipts(10)
  comma_source20_round_receipts(19) comma_source20_round_receipts(28)
  comma_source20_round_receipts(37) comma_source20_round_receipts(46)

lemma comma_source20_prelude_round_controls:
  "comma_decisive_endpoint_round 5 (Comma_Entry 1 0 3) = Comma_Round_Cross (Comma_Entry 1 1 68)"
  "comma_decisive_endpoint_round 6 (Comma_Entry 1 0 68) = Comma_Round_Cross (Comma_Entry 1 1 79)"
  "comma_decisive_endpoint_round 7 (Comma_Entry 1 0 79) = Comma_Round_Cross (Comma_Entry 1 1 90)"
  "comma_decisive_endpoint_round 8 (Comma_Entry 1 0 90) = Comma_Round_Cross (Comma_Entry 1 1 27)"
  "comma_decisive_endpoint_round 9 (Comma_Entry 1 0 27) = Comma_Round_Cross (Comma_Entry 1 1 47)"
  "comma_decisive_endpoint_round 10 (Comma_Entry 1 0 47) = Comma_Round_Fork 2 0"
proof -
  show "comma_decisive_endpoint_round 5 (Comma_Entry 1 0 3) = Comma_Round_Cross (Comma_Entry 1 1 68)"
    using comma_symbolic_round_receipt_control[of 5 "Comma_Entry 1 0 3"]
      comma_source20_round_receipts(1) by simp
  show "comma_decisive_endpoint_round 6 (Comma_Entry 1 0 68) = Comma_Round_Cross (Comma_Entry 1 1 79)"
    using comma_symbolic_round_receipt_control[of 6 "Comma_Entry 1 0 68"]
      comma_source20_round_receipts(10) by simp
  show "comma_decisive_endpoint_round 7 (Comma_Entry 1 0 79) = Comma_Round_Cross (Comma_Entry 1 1 90)"
    using comma_symbolic_round_receipt_control[of 7 "Comma_Entry 1 0 79"]
      comma_source20_round_receipts(19) by simp
  show "comma_decisive_endpoint_round 8 (Comma_Entry 1 0 90) = Comma_Round_Cross (Comma_Entry 1 1 27)"
    using comma_symbolic_round_receipt_control[of 8 "Comma_Entry 1 0 90"]
      comma_source20_round_receipts(28) by simp
  show "comma_decisive_endpoint_round 9 (Comma_Entry 1 0 27) = Comma_Round_Cross (Comma_Entry 1 1 47)"
    using comma_symbolic_round_receipt_control[of 9 "Comma_Entry 1 0 27"]
      comma_source20_round_receipts(37) by simp
  show "comma_decisive_endpoint_round 10 (Comma_Entry 1 0 47) = Comma_Round_Fork 2 0"
    using comma_symbolic_round_receipt_control[of 10 "Comma_Entry 1 0 47"]
      comma_source20_round_receipts(46) by simp
qed

local_setup \<open>Comma_Cycle_Request_Literal.publish "Comma_Source20_Prelude_Round_Requests"
  @{term "5::nat"} @{term "Comma_Entry 1 0 3"} @{term "5::nat"}
  @{thms comma_source20_prelude_round_controls} "comma_source20_issued_prelude_round_requests"\<close>

lemma comma_source20_prelude_round_requests_exact:
  "comma_point_round_requests 5 (Comma_Entry 1 0 3) 5 =
    [(5,Comma_Entry 1 0 3),(6,Comma_Entry 1 0 68),
     (7,Comma_Entry 1 0 79),(8,Comma_Entry 1 0 90),
     (9,Comma_Entry 1 0 27),(10,Comma_Entry 1 0 47)]"
  by (rule comma_source20_issued_prelude_round_requests)

ML \<open>
  val checked = @{thms comma_source20_prelude_round_certificates comma_source20_prelude_round_controls
    comma_source20_issued_prelude_round_requests comma_source20_prelude_round_requests_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 prelude writer requests"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
