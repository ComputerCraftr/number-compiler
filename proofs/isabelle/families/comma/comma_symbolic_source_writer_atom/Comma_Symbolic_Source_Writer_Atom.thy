theory Comma_Symbolic_Source_Writer_Atom
  imports Comma_Symbolic_Source_Terminal_Physical.Comma_Symbolic_Source_Terminal_Physical
    Comma_Source_Action_Writer_Bridge.Comma_Source_Round_Writer
begin

text \<open>These are facts about the existing source writer, not a second
writer. A live source atom rebases the physical chart shift into its actual
exponent; a terminal writer is sticky under the existing dyadic composition.\<close>

theorem comma_source_writer_live_atom_exact:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and live: "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924) = Comma_Guarded_Live cid"
  obtains y elapsed where
    "y \<le> 90" "comma_offset_orbit y = cid"
    "comma_writer_advance comma_source_round_writer (p,Comma_Entry 1 0 x,None) =
      (Suc p,Comma_Entry 1 0 y,None)"
    "comma_writer_duration comma_source_round_writer (p,Comma_Entry 1 0 x,None) = elapsed"
    "\<And>j. j \<le> elapsed \<Longrightarrow>
      comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point comma_source_round_writer (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (elapsed-j)
        (comma_writer_point comma_source_round_writer (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (Suc p) (Comma_Entry 1 0 y))"
proof -
  obtain elapsed y where y: "y \<le> 90" and orbit: "comma_offset_orbit y = cid"
    and receipt: "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) =
      (elapsed,Comma_Entry 1 1 y,Comma_Round_Cross (Comma_Entry 1 1 y))"
    and path: "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (Suc p) (Comma_Entry 1 0 y))"
    using comma_source_atom_live_physical[OF offset exponent live] by blast
  have admitted: "comma_source_writer_admitted (p,Comma_Entry 1 0 x,None)"
    using offset exponent by (simp add: comma_source_writer_admitted_def)
  have advance: "comma_writer_advance comma_source_round_writer (p,Comma_Entry 1 0 x,None) =
      (Suc p,Comma_Entry 1 0 y,None)"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      option.case receipt prod.case comma_round_result.case comma_round_delta.simps
      comma_source_continuation_base.simps Suc_eq_plus1)
  have duration: "comma_writer_duration comma_source_round_writer (p,Comma_Entry 1 0 x,None) = elapsed"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case receipt fst_conv)
  have cut: "comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point comma_source_round_writer (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (elapsed-j)
        (comma_writer_point comma_source_round_writer (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (Suc p) (Comma_Entry 1 0 y))" if bound: "j \<le> elapsed" for j
  proof -
    have bound': "j \<le> comma_writer_duration comma_source_round_writer (p,Comma_Entry 1 0 x,None)"
      using bound by (simp only: duration)
    note cuts = comma_symbolic_writer_checked_cut[OF comma_source_round_writer_sound admitted bound']
    show ?thesis using cuts
      by (simp only: comma_source_writer_value_def prod.case duration advance)
  qed
  show thesis by (rule that[OF y orbit advance duration cut])
qed

lemma comma_source_round_writer_stopped:
  "comma_writer_advance comma_source_round_writer (p,pos,Some outcome) = (p,pos,Some outcome)"
  "comma_writer_duration comma_source_round_writer (p,pos,Some outcome) = 0"
  "comma_writer_point comma_source_round_writer (p,pos,Some outcome) j = comma_chart_value p pos"
  by (simp_all add: comma_source_round_writer_def)

theorem comma_source_dyadic_writer_stopped:
  "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,pos,Some outcome) =
      (p,pos,Some outcome) \<and>
    comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,pos,Some outcome) = 0 \<and>
    comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,pos,Some outcome) j =
      comma_chart_value p pos"
proof (induction k arbitrary: j)
  case 0
  then show ?case by (simp_all add: comma_source_round_writer_stopped)
next
  case (Suc k)
  note zero = Suc.IH[of 0]
  show ?case using Suc.IH zero
    by (simp_all add: comma_symbolic_writer_then_def Let_def)
qed

ML \<open>
  val checked = @{thms comma_source_writer_live_atom_exact comma_source_round_writer_stopped
    comma_source_dyadic_writer_stopped};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source writer atom"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in source writer atom";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped source writer atom proof" else ();
\<close>

end
