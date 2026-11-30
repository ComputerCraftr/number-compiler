theory Comma_Source20_Prelude_Recipe
  imports Comma_Source20_Round_Programs.Comma_Source20_Round_Programs
    Comma_Compact_Round_Recipe.Comma_Compact_Round_Recipe
begin

text \<open>Export the six exact checked prelude round recipes in their source
order. The output is one child artifact, not a complete runtime release.\<close>

ML \<open>
  structure Comma_Source20_Prelude_Recipe =
  struct
    val requests = @{thm comma_source20_issued_prelude_round_requests}
    val descriptors = @{thms comma_source20_auto_round_descriptors}
    val programs = @{thms comma_source20_auto_round_programs}
    val expected = @{term "comma_point_round_requests 5 (Comma_Entry 1 0 3) 5"}
    val records = Comma_Proof_Profile.semantic_scope "Comma_Source20_Prelude_Recipe"
      "writer" NONE NONE "prelude-recipe-bytes"
      (fn _ => Comma_Compact_Round_Recipe.prepare @{context} expected requests descriptors programs)
    val rows = #rows records
    val _ = Export.export @{theory} (Path.explode_binding0 "comma-source20-prelude-recipes-v1.json")
      [XML.Text (#payload records)]
    val _ = writeln ("Source20 prelude recipe bytes=" ^ Int.toString (size (#payload records)) ^
      " sha256=" ^ #sha256 records)
  end
\<close>

ML \<open>
  val checked = @{thms comma_source20_prelude_round_certificates comma_source20_prelude_round_controls
    comma_source20_issued_prelude_round_requests comma_source20_auto_round_descriptors
    comma_source20_auto_round_programs comma_source20_round_program_terminal};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 prelude recipe bytes"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
