theory Comma_Symbolic_N2_Phase11_Round
  imports Comma_Symbolic_Entry_Receipt_Chain Comma_Symbolic_N2_Phase11_Packets
begin

text \<open>Compose exact source packets in physical order. A crossing and a
Fork have distinct terminal receipts.\<close>

lemma comma_symbolic_n2_phase11_round_from_9:
  "comma_symbolic_round_receipt 11 (Comma_Entry 9 0 22) =
    (1851851854,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_cross [where f=9 and p=11 and delta=0 and offset=22 and elapsed=1851851853 and t=21 and successor="Comma_Entry 1 1 70"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_9
    by (tactic \<open>Comma_N2_Packet.scope "future" 119 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_8:
  "comma_symbolic_round_receipt 11 (Comma_Entry 8 0 43) =
    (3575989785,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=8 and p=11 and delta=0 and offset=43 and elapsed=1724137930 and t=17 and successor="Comma_Entry 9 0 22"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_8 comma_symbolic_n2_phase11_round_from_9
    by (tactic \<open>Comma_N2_Packet.scope "future" 118 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_7:
  "comma_symbolic_round_receipt 11 (Comma_Entry 7 0 41) =
    (5499066708,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=7 and p=11 and delta=0 and offset=41 and elapsed=1923076922 and t=15 and successor="Comma_Entry 8 0 43"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_7 comma_symbolic_n2_phase11_round_from_8
    by (tactic \<open>Comma_N2_Packet.scope "future" 117 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_6:
  "comma_symbolic_round_receipt 11 (Comma_Entry 6 0 42) =
    (7672979751,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=6 and p=11 and delta=0 and offset=42 and elapsed=2173913042 and t=6 and successor="Comma_Entry 7 0 41"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_6 comma_symbolic_n2_phase11_round_from_7
    by (tactic \<open>Comma_N2_Packet.scope "future" 116 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_5:
  "comma_symbolic_round_receipt 11 (Comma_Entry 5 0 41) =
    (10172979751,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=5 and p=11 and delta=0 and offset=41 and elapsed=2499999999 and t=24 and successor="Comma_Entry 6 0 42"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_5 comma_symbolic_n2_phase11_round_from_6
    by (tactic \<open>Comma_N2_Packet.scope "future" 115 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_4:
  "comma_symbolic_round_receipt 11 (Comma_Entry 4 0 72) =
    (12445707023,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=4 and p=11 and delta=0 and offset=72 and elapsed=2272727271 and t=24 and successor="Comma_Entry 5 0 41"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_4 comma_symbolic_n2_phase11_round_from_5
    by (tactic \<open>Comma_N2_Packet.scope "future" 114 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_3:
  "comma_symbolic_round_receipt 11 (Comma_Entry 3 0 72) =
    (14529040356,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=3 and p=11 and delta=0 and offset=72 and elapsed=2083333332 and t=12 and successor="Comma_Entry 4 0 72"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_3 comma_symbolic_n2_phase11_round_from_4
    by (tactic \<open>Comma_N2_Packet.scope "future" 113 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_2:
  "comma_symbolic_round_receipt 11 (Comma_Entry 2 0 15) =
    (16452117279,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f=2 and p=11 and delta=0 and offset=15 and elapsed=1923076922 and t=21 and successor="Comma_Entry 3 0 72"]
  show ?thesis using step comma_symbolic_n2_phase11_sector_2 comma_symbolic_n2_phase11_round_from_3
    by (tactic \<open>Comma_N2_Packet.scope "future" 112 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_phase11_round_from_1:
  "comma_symbolic_round_receipt 11 (Comma_Entry 1 0 19) =
    (18626030324,Comma_Entry 1 1 70,Comma_Round_Cross (Comma_Entry 1 1 70))"
proof -
  note step = comma_symbolic_entry_receipt_continue [where f="Suc 0" and p=11 and delta=0 and offset=19 and elapsed=2173913044 and t=17 and successor="Comma_Entry 2 0 15"]
  have packet: "comma_source_first_sector (Suc 0) 11 0 19 =
      (2173913044,17,Comma_Next (Comma_Entry 2 0 15))"
    using comma_symbolic_n2_phase11_sector_1 by (simp only: One_nat_def)
  show ?thesis using step packet comma_symbolic_n2_phase11_round_from_2
    by (tactic \<open>Comma_N2_Packet.scope "future" 111 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

ML \<open>
  val checked = @{thms comma_symbolic_n2_phase11_round_from_1 comma_symbolic_n2_phase11_round_from_2 comma_symbolic_n2_phase11_round_from_3 comma_symbolic_n2_phase11_round_from_4 comma_symbolic_n2_phase11_round_from_5 comma_symbolic_n2_phase11_round_from_6 comma_symbolic_n2_phase11_round_from_7 comma_symbolic_n2_phase11_round_from_8 comma_symbolic_n2_phase11_round_from_9};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 ordered receipt"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 round";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 round" else ();
\<close>

end
