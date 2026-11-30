theory Comma_Symbolic_Entry_Receipt_Chain
  imports Comma_Source_Action_Writer_Bridge.Comma_Source_Action_Writer_Bridge
begin

text \<open>Compose an already checked source-sector receipt into the actual
symbolic round. The physical transition from its decisive Near target is
counted once. A non-crossing successor continues with its own source receipt;
a crossing stops before the next decade. No occurrence list or Future class is
used in this composition.\<close>

lemma comma_symbolic_entry_receipt_continue:
  fixes f p delta offset elapsed t :: nat and successor :: comma_finite_position
  assumes lower: "1 \<le> f" and upper: "f \<le> 9"
    and exponent: "5 \<le> p" and offset: "offset \<le> 98"
    and packet: "comma_source_first_sector f p delta offset =
      (elapsed,t,Comma_Next successor)"
    and continues: "\<not> comma_round_crossing (Comma_Near f delta t) successor"
  shows "comma_symbolic_round_receipt p (Comma_Entry f delta offset) =
    (case comma_symbolic_round_receipt p successor of (tail,terminal,result) \<Rightarrow>
      (Suc elapsed + tail,terminal,result))"
proof -
  have zero: "0 \<le> elapsed" by simp
  have selected: "comma_decisive_endpoint_packet (p mod 924) (Comma_Entry f delta offset) =
      (Comma_Near f delta t,Comma_Next successor)"
    by (rule comma_symbolic_decisive_entry_packet(1)
      [OF lower upper exponent offset packet zero])
  have duration: "comma_symbolic_sector_duration p (Comma_Entry f delta offset) = elapsed"
    using packet by simp
  have admitted: "comma_round_admitted (Comma_Entry f delta offset)"
    using lower upper offset by simp
  show ?thesis
    by (subst comma_symbolic_round_receipt.simps)
      (simp only: admitted selected duration continues if_True if_False Let_def
        prod.case comma_finite_move.case)
qed

lemma comma_symbolic_entry_receipt_cross:
  fixes f p delta offset elapsed t :: nat and successor :: comma_finite_position
  assumes lower: "1 \<le> f" and upper: "f \<le> 9"
    and exponent: "5 \<le> p" and offset: "offset \<le> 98"
    and packet: "comma_source_first_sector f p delta offset =
      (elapsed,t,Comma_Next successor)"
    and crossing: "comma_round_crossing (Comma_Near f delta t) successor"
  shows "comma_symbolic_round_receipt p (Comma_Entry f delta offset) =
    (Suc elapsed,successor,Comma_Round_Cross successor)"
proof -
  have zero: "0 \<le> elapsed" by simp
  have selected: "comma_decisive_endpoint_packet (p mod 924) (Comma_Entry f delta offset) =
      (Comma_Near f delta t,Comma_Next successor)"
    by (rule comma_symbolic_decisive_entry_packet(1)
      [OF lower upper exponent offset packet zero])
  have duration: "comma_symbolic_sector_duration p (Comma_Entry f delta offset) = elapsed"
    using packet by simp
  have admitted: "comma_round_admitted (Comma_Entry f delta offset)"
    using lower upper offset by simp
  show ?thesis
    by (subst comma_symbolic_round_receipt.simps)
      (simp only: admitted selected duration crossing if_True if_False Let_def
        prod.case comma_finite_move.case)
qed


lemma comma_symbolic_entry_receipt_fork:
  fixes f p delta offset elapsed t a :: nat
  assumes lower: "1 \<le> f" and upper: "f \<le> 9"
    and exponent: "5 \<le> p" and offset: "offset \<le> 98"
    and packet: "comma_source_first_sector f p delta offset =
      (elapsed,t,Comma_Fork a delta)"
  shows "comma_symbolic_round_receipt p (Comma_Entry f delta offset) =
    (elapsed,Comma_Near f delta t,Comma_Round_Fork a delta)"
proof -
  have zero: "0 \<le> elapsed" by simp
  have selected: "comma_decisive_endpoint_packet (p mod 924) (Comma_Entry f delta offset) =
      (Comma_Near f delta t,Comma_Fork a delta)"
    by (rule comma_symbolic_decisive_entry_packet(1)
      [OF lower upper exponent offset packet zero])
  have duration: "comma_symbolic_sector_duration p (Comma_Entry f delta offset) = elapsed"
    using packet by simp
  have admitted: "comma_round_admitted (Comma_Entry f delta offset)"
    using lower upper offset by simp
  show ?thesis
    by (subst comma_symbolic_round_receipt.simps)
      (simp only: admitted selected duration if_True if_False Let_def
        prod.case comma_finite_move.case)
qed

lemma comma_symbolic_north_receipt:
  fixes a p :: nat
  assumes lower: "2 \<le> a" and upper: "a \<le> 9" and exponent: "5 \<le> p"
  shows "comma_symbolic_round_receipt p (comma_finite_initial (Comma_N,a,p mod 924)) =
    (case comma_symbolic_round_receipt p (Comma_Entry a 0 (89+a)) of
      (tail,terminal,result) \<Rightarrow> (Suc tail,terminal,result))"
proof -
  let ?near = "Comma_Near (a-1) 0 1"
  let ?entry = "Comma_Entry a 0 (89+a)"
  have admitted: "comma_round_admitted ?near" using lower upper by (simp; arith)
  have next_step: "comma_finite_step (p mod 924) ?near = Comma_Next ?entry"
    using comma_symbolic_north_entry(1)[OF lower upper exponent] .
  have closed: "comma_near_closed_germ (a-1) 1 = (0,1)"
    using lower upper by (simp add: comma_near_closed_germ_def Let_def; arith)
  have selected: "comma_decisive_endpoint_packet (p mod 924) ?near = (?near,Comma_Next ?entry)"
    using next_step closed
    by (simp add: comma_decisive_endpoint_packet_def comma_fast_step_correct Let_def)
  have duration: "comma_symbolic_sector_duration p ?near = 0" using closed by simp
  have not_cross: "\<not> comma_round_crossing ?near ?entry"
    using lower upper by (simp add: comma_round_crossing_def; arith)
  have receipt: "comma_symbolic_round_receipt p ?near =
    (case comma_symbolic_round_receipt p ?entry of (tail,terminal,result) \<Rightarrow>
      (Suc tail,terminal,result))"
    by (subst comma_symbolic_round_receipt.simps)
      (simp only: admitted selected duration not_cross if_True if_False Let_def
        prod.case comma_finite_move.case add_Suc add_0)
  show ?thesis using receipt lower by (simp add: comma_finite_initial_def)
qed

ML \<open>
  val checked = @{thms comma_symbolic_entry_receipt_continue comma_symbolic_entry_receipt_cross
    comma_symbolic_entry_receipt_fork comma_symbolic_north_receipt};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Entry receipt composition"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in Entry receipts";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped Entry receipt proof" else ();
\<close>

end
