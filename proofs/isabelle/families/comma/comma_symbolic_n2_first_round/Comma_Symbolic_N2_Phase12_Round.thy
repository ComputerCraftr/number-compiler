theory Comma_Symbolic_N2_Phase12_Round
  imports Comma_Symbolic_Entry_Receipt_Chain Comma_Symbolic_N2_Phase12_Packets
begin

text \<open>Compose exact source packets in physical order. A crossing and a
Fork have distinct terminal receipts.\<close>

lemma comma_symbolic_n2_phase12_round_from_6:
  "comma_symbolic_round_receipt 12 (Comma_Entry 6 0 7) =
    (17857142856,Comma_Near 6 0 37,Comma_Round_Fork 7 0)"
proof -
  note step = comma_symbolic_entry_receipt_fork [where f=6 and p=12 and delta=0 and offset=7 and elapsed=17857142856 and t=37 and a=7]
  show ?thesis using step comma_symbolic_n2_phase12_sector_6
    by (tactic \<open>Comma_N2_Packet.scope "future" 126 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase12_round_from_5:
  "comma_symbolic_round_receipt 12 (Comma_Entry 5 0 6) =
    (42857142856,Comma_Near 6 0 37,Comma_Round_Fork 7 0)"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=5 and p=12 and delta=0 and offset=6 and elapsed=24999999999 and t=9 and successor="Comma_Entry 6 0 7"]
  show ?thesis using step comma_symbolic_n2_phase12_sector_5 comma_symbolic_n2_phase12_round_from_6
    by (tactic \<open>Comma_N2_Packet.scope "future" 125 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase12_round_from_4:
  "comma_symbolic_round_receipt 12 (Comma_Entry 4 0 73) =
    (61375661374,Comma_Near 6 0 37,Comma_Round_Fork 7 0)"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=4 and p=12 and delta=0 and offset=73 and elapsed=18518518517 and t=9 and successor="Comma_Entry 5 0 6"]
  show ?thesis using step comma_symbolic_n2_phase12_sector_4 comma_symbolic_n2_phase12_round_from_5
    by (tactic \<open>Comma_N2_Packet.scope "future" 124 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase12_round_from_3:
  "comma_symbolic_round_receipt 12 (Comma_Entry 3 0 40) =
    (82208994708,Comma_Near 6 0 37,Comma_Round_Fork 7 0)"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=3 and p=12 and delta=0 and offset=40 and elapsed=20833333333 and t=21 and successor="Comma_Entry 4 0 73"]
  show ?thesis using step comma_symbolic_n2_phase12_sector_3 comma_symbolic_n2_phase12_round_from_4
    by (tactic \<open>Comma_N2_Packet.scope "future" 123 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase12_round_from_2:
  "comma_symbolic_round_receipt 12 (Comma_Entry 2 0 7) =
    (101439763939,Comma_Near 6 0 37,Comma_Round_Fork 7 0)"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=2 and p=12 and delta=0 and offset=7 and elapsed=19230769230 and t=33 and successor="Comma_Entry 3 0 40"]
  show ?thesis using step comma_symbolic_n2_phase12_sector_2 comma_symbolic_n2_phase12_round_from_3
    by (tactic \<open>Comma_N2_Packet.scope "future" 122 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase12_round_from_1:
  "comma_symbolic_round_receipt 12 (Comma_Entry 1 0 70) =
    (123178894375,Comma_Near 6 0 37,Comma_Round_Fork 7 0)"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f="Suc 0" and p=12 and delta=0 and offset=70 and elapsed=21739130435 and t=45 and successor="Comma_Entry 2 0 7"]
  have packet: "comma_source_first_sector (Suc 0) 12 0 70 =
      (21739130435,45,Comma_Next (Comma_Entry 2 0 7))"
    using comma_symbolic_n2_phase12_sector_1 by (simp only: One_nat_def)
  show ?thesis using step packet comma_symbolic_n2_phase12_round_from_2
    by (tactic \<open>Comma_N2_Packet.scope "future" 121 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

ML \<open>
  val checked = @{thms comma_symbolic_n2_phase12_round_from_1 comma_symbolic_n2_phase12_round_from_2 comma_symbolic_n2_phase12_round_from_3 comma_symbolic_n2_phase12_round_from_4 comma_symbolic_n2_phase12_round_from_5 comma_symbolic_n2_phase12_round_from_6};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 ordered receipt"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 round";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 round" else ();
\<close>

end
