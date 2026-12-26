(* Token-preserving whitespace classification; input names are issued by the caller. *)
val root =
  (case OS.Process.getEnv "NC_ISABELLE_FORMAT_BATCH" of
    SOME path => path
  | NONE => error "missing Isabelle format batch");
val keywords = Thy_Header.get_keywords (Theory.get_pure ());
fun path name = Path.explode (root ^ "/" ^ name);
fun record tag value = tag ^ Int.toString (size value) ^ ":" ^ value;
fun chars c s = String.implode (replicate (size s) c);
fun outer text =
  let
    val ts = Token.explode keywords Position.start text;
    val _ = if exists Token.is_error ts then error "invalid Isabelle token" else ();
    (* source_of elides literal delimiters. Slice the original symbols at lexer offsets. *)
    val symbols = Vector.fromList (Symbol.explode text);
    fun index pos = the (Position.offset_of pos) - 1;
    fun raw tok =
      let val (a, b) = Token.range_of [tok]
      in String.concat (map (fn i => Vector.sub (symbols, i)) (index a upto (index b - 1))) end;
    val _ = if String.concat (map raw ts) = text then ()
      else error "Isabelle token source did not round-trip";
    fun key tok = record (Token.str_of_kind (Token.kind_of tok) ^ ":") (raw tok);
    fun span s =
      (case filter_out Token.is_space (Command_Span.content s) of
        [] => ""
      | body => record "span" (String.concat (map key body)));
    val mask = String.concat (map (fn tok => chars (if Token.is_space tok then #"S" else #"P")
      (raw tok)) ts);
  in (mask, String.concat (map span (Outer_Syntax.parse_spans (K "") ts))) end;
fun ml_kind kind =
  (case kind of
    ML_Lex.Keyword => "keyword" | ML_Lex.Ident => "ident" | ML_Lex.Long_Ident => "long-ident"
  | ML_Lex.Type_Var => "type-var" | ML_Lex.Word => "word" | ML_Lex.Int => "int"
  | ML_Lex.Real => "real" | ML_Lex.Char => "char" | ML_Lex.String _ => "string"
  | ML_Lex.Space => "space" | ML_Lex.Comment _ => "comment"
  | ML_Lex.Error _ => error "invalid ML token" | ML_Lex.EOF => error "unexpected ML EOF");
fun ml text =
  let
    val ts = ML_Lex.tokenize_no_range text;
    val _ = List.app (fn tok => ignore (ml_kind (ML_Lex.kind_of tok))) ts;
    val _ = if String.concat (map ML_Lex.content_of ts) = text then ()
      else error "ML token source did not round-trip";
    fun space tok = (case ML_Lex.kind_of tok of ML_Lex.Space => true | _ => false);
    fun key tok = record (ml_kind (ML_Lex.kind_of tok) ^ ":") (ML_Lex.content_of tok);
    val mask = String.concat (map (fn tok => chars (if space tok then #"S" else #"P")
      (ML_Lex.content_of tok)) ts);
  in (mask, String.concat (map key (filter_out space ts))) end;
fun check item =
  (case space_explode " " item of
    [name, mode] =>
      let
        val text = File.read (path (name ^ ".input"));
        val (mask, key) = if mode = "outer" then outer text else if mode = "ml" then ml text
          else error "unknown Isabelle format language";
        val _ = File.write (path (name ^ ".mask")) mask;
        val _ = File.write (path (name ^ ".key")) key;
      in () end
  | _ => error "invalid Isabelle format job");
val _ = List.app check (File.read_lines (path "jobs"));
