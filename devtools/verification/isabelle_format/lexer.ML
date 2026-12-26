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
    val items = ML_Lex.read_text {check_strings = false} (text, Position.start);
    val symbols = Vector.fromList (Symbol.explode text);
    val count = Vector.length symbols;
    fun index pos = the (Position.offset_of pos) - 1;
    fun raw (a, b) =
      let val lo = index a and hi = Int.min (count, index b)
      in if lo >= hi then "" else String.concat (map (fn i => Vector.sub (symbols, i)) (lo upto (hi-1))) end;
    fun piece item =
      (case item of
        Antiquote.Text tok =>
          let val kind = ML_Lex.kind_of tok
          in (ml_kind kind, (case kind of ML_Lex.Space => true | _ => false), raw (ML_Lex.range_of tok)) end
      | Antiquote.Control {range, ...} => ("control", false, raw range)
      | Antiquote.Antiq {range, ...} => ("antiquote", false, raw range));
    val parts = filter_out (fn (_, _, source) => source = "") (map piece items);
    val _ = if String.concat (map #3 parts) = text then ()
      else error "ML token and antiquotation source did not round-trip";
    val mask = String.concat (map (fn (_, space, source) => chars (if space then #"S" else #"P") source) parts);
    val key = String.concat (map (fn (tag, _, source) => record (tag ^ ":") source)
      (filter_out (fn (_, space, _) => space) parts));
  in (mask, key) end;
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
