theory Clang_Source_Files
  imports Pure
  keywords "clang_source_file" :: thy_load
begin

text \<open>This load command makes the exact source bytes a theory dependency.
It is not a C++ parser, compiler certificate, or proof that an AST denotes the
source. That frontend and its provenance remain an explicit trust boundary.\<close>

ML \<open>
  fun check_clang_source (read_file, expected) thy =
    let
      val {lines, pos, ...} = (read_file thy : Token.file);
      val actual = Message_Digest.rep (SHA256.digest (cat_lines lines));
    in
      if actual = expected then thy
      else error ("Clang source changed after elaboration" ^ Position.here pos)
    end;

  val _ =
    Outer_Syntax.command \<^command_keyword>\<open>clang_source_file\<close>
      "check the source input of a Clang proposal"
      (Resources.parse_file -- Parse.string >> (Toplevel.theory o check_clang_source));
\<close>

end
