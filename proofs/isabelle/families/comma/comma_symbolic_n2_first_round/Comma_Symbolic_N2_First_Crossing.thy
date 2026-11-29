theory Comma_Symbolic_N2_First_Crossing
  imports Comma_Symbolic_Entry_Receipt_Chain Comma_Symbolic_N2_First_Round
begin

text \<open>Compose checked first-sector source packets chronologically into the
first N2 decade crossing, including every physical transition.\<close>

lemma comma_symbolic_n2_round_from_9:
  "comma_symbolic_round_receipt 10 (Comma_Entry 9 0 23) =
    (185185186,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_cross
    [where f=9 and p=10 and delta=0 and offset=23 and elapsed=185185185
      and t=62 and successor="Comma_Entry 1 1 19"]
  show ?thesis using step comma_symbolic_n2_sector_9
    by (tactic \<open>Comma_N2_Packet.scope "future" 9 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_round_from_8:
  "comma_symbolic_round_receipt 10 (Comma_Entry 8 0 66) =
    (393518518,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_continue
    [where f=8 and p=10 and delta=0 and offset=66 and elapsed=208333331
      and t=26 and successor="Comma_Entry 9 0 23"]
  show ?thesis using step comma_symbolic_n2_sector_8 comma_symbolic_n2_round_from_9
    by (tactic \<open>Comma_N2_Packet.scope "future" 8 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_round_from_7:
  "comma_symbolic_round_receipt 10 (Comma_Entry 7 0 34) =
    (585826211,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_continue
    [where f=7 and p=10 and delta=0 and offset=34 and elapsed=192307692
      and t=22 and successor="Comma_Entry 8 0 66"]
  show ?thesis using step comma_symbolic_n2_sector_7 comma_symbolic_n2_round_from_8
    by (tactic \<open>Comma_N2_Packet.scope "future" 7 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_round_from_6:
  "comma_symbolic_round_receipt 10 (Comma_Entry 6 0 85) =
    (764397639,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_continue
    [where f=6 and p=10 and delta=0 and offset=85 and elapsed=178571427
      and t=43 and successor="Comma_Entry 7 0 34"]
  show ?thesis using step comma_symbolic_n2_sector_6 comma_symbolic_n2_round_from_7
    by (tactic \<open>Comma_N2_Packet.scope "future" 6 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_round_from_5:
  "comma_symbolic_round_receipt 10 (Comma_Entry 5 0 4) =
    (907254783,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_continue
    [where f=5 and p=10 and delta=0 and offset=4 and elapsed=142857143
      and t=11 and successor="Comma_Entry 6 0 85"]
  show ?thesis using step comma_symbolic_n2_sector_5 comma_symbolic_n2_round_from_6
    by (tactic \<open>Comma_N2_Packet.scope "future" 5 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_round_from_4:
  "comma_symbolic_round_receipt 10 (Comma_Entry 4 0 13) =
    (1092439968,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_continue
    [where f=4 and p=10 and delta=0 and offset=13 and elapsed=185185184
      and t=91 and successor="Comma_Entry 5 0 4"]
  show ?thesis using step comma_symbolic_n2_sector_4 comma_symbolic_n2_round_from_5
    by (tactic \<open>Comma_N2_Packet.scope "future" 4 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_round_from_3:
  "comma_symbolic_round_receipt 10 (Comma_Entry 3 0 16) =
    (1300773300,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_continue
    [where f=3 and p=10 and delta=0 and offset=16 and elapsed=208333331
      and t=81 and successor="Comma_Entry 4 0 13"]
  show ?thesis using step comma_symbolic_n2_sector_3 comma_symbolic_n2_round_from_4
    by (tactic \<open>Comma_N2_Packet.scope "future" 3 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

lemma comma_symbolic_n2_round_from_2:
  "comma_symbolic_round_receipt 10 (Comma_Entry 2 0 91) =
    (1493080992,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note step = comma_symbolic_entry_receipt_continue
    [where f=2 and p=10 and delta=0 and offset=91 and elapsed=192307691
      and t=17 and successor="Comma_Entry 3 0 16"]
  show ?thesis using step comma_symbolic_n2_first_sector comma_symbolic_n2_round_from_3
    by (tactic \<open>Comma_N2_Packet.scope "future" 2 (simp_tac
      (@{context} |> Simplifier.add_simps (@{thms comma_round_crossing_def} @ facts)) 1)\<close>)
qed

theorem comma_symbolic_n2_first_crossing:
  "comma_symbolic_round_receipt 10 (comma_finite_initial (Comma_N,2,10)) =
    (1493080993,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
proof -
  note inlet = comma_symbolic_north_receipt[where a=2 and p=10]
  show ?thesis using inlet comma_symbolic_n2_round_from_2 by simp
qed

ML \<open>
  val checked = @{thms comma_symbolic_n2_round_from_9 comma_symbolic_n2_round_from_8
    comma_symbolic_n2_round_from_7 comma_symbolic_n2_round_from_6 comma_symbolic_n2_round_from_5
    comma_symbolic_n2_round_from_4 comma_symbolic_n2_round_from_3 comma_symbolic_n2_round_from_2
    comma_symbolic_n2_first_crossing};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 ordered crossing"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 crossing";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 crossing" else ();
\<close>

end
