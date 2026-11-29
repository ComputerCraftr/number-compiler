(* Encode the checked graph columns. This structure neither exports nor admits a graph. *)
structure Comma_Rankfree_Graph_Encoding =
struct
  structure Proof_Utils = Comma_CRT_MDD_Proof_Utils
  val natT = @{typ nat}
  val max_bytes = 2 * 1024 * 1024
  val radices = [3,4,7,11]

  fun bounded bound label item =
    let val n = Proof_Utils.dest_nat label natT item
    in if 0 <= n andalso n < bound then n
      else error (label ^ " is out of bounds") end

  fun definition_rhs ctxt constant theorem =
    let
      val checked = Proof_Utils.ensure_closed_context ctxt "Future graph definition" theorem
      val proposition = Thm.prop_of checked
      val (left,right) = (case try Logic.dest_equals proposition of
          SOME pair => pair
        | NONE => HOLogic.dest_eq (HOLogic.dest_Trueprop proposition))
      val _ = if left aconv constant then () else error "Wrong Future graph definition"
    in right end

  (* Resolve the balanced append tree against exact chunk definitions.
     Each selected chunk must appear once and in source order. *)
  fun literal_table ctxt table chunks table_def chunks_def =
    let
      val expression = definition_rhs ctxt table table_def
      val chunk_terms = HOLogic.dest_list (definition_rhs ctxt chunks chunks_def)
      fun selected term =
        (case strip_comb term of
          (Const (name,_),[left,right]) =>
            if name = @{const_name append} then selected left @ selected right
            else if name = @{const_name nth} andalso left aconv chunks then
              [bounded (length chunk_terms) "Future graph chunk index" right]
            else error "Unexpected Future graph table selection"
        | _ => error "Unexpected Future graph table expression")
      val _ = if not (null chunk_terms) andalso selected expression = (0 upto (length chunk_terms - 1))
        then () else error "Future graph table changed chunk ordering"
    in maps HOLogic.dest_list chunk_terms end

  fun array parts = "[" ^ space_implode "," parts ^ "]"
  fun ints items = array (map Int.toString items)
  fun bool true = "true"
    | bool false = "false"

  fun node class_count (index,item) =
    (case strip_comb item of
      (Const (name,_),[label]) =>
        if name = @{const_name Comma_CRT_MDD_Leaf}
        then ints [bounded class_count "Future MDD class" label]
        else error "Unexpected Future MDD leaf"
    | (Const (name,_),[axis,item_children]) =>
        if name = @{const_name Comma_CRT_MDD_Branch} then
          let
            val dimension = bounded (length radices) "Future MDD axis" axis
            val children = map (bounded index "Future MDD child") (HOLogic.dest_list item_children)
            val _ = if length children = nth radices dimension then ()
              else error "Future MDD branch has the wrong arity"
          in array [Int.toString dimension,ints children] end
        else error "Unexpected Future MDD branch"
    | _ => error "Malformed Future MDD node")

  fun row class_count (terminal,children) =
    (case (strip_comb terminal,HOLogic.dest_list children) of
      ((Const (name,_),[]),[]) =>
        if name = @{const_name Comma_Terminal_Landmine}
        then ("[\"landmine\",null]","[null,null]")
        else error "Unexpected Future Landmine control"
    | ((Const (name,_),[digit]),[north,zero]) =>
        if name = @{const_name Comma_Terminal_Fork} then
          let
            val coefficient = bounded 10 "Future Fork digit" digit
            val _ = if coefficient >= 2 then () else error "Future Fork digit is too small"
          in ("[\"fork\"," ^ Int.toString coefficient ^ "]",
            ints (map (bounded class_count "Future slot class") [north,zero])) end
        else error "Unexpected Future Fork control"
    | _ => error "Future graph control disagrees with its ordered row")

  fun render {nodes,roots,controls,children,live} =
    let
      val classes = length controls
      val _ = if 0 < classes andalso classes <= 14784 andalso length children = classes then ()
        else error "Future graph columns differ in size or exceed the bound"
      val _ = if 0 < length nodes andalso length nodes <= 65536 andalso length roots = 16 then ()
        else error "Future source MDD has an invalid extent"
      val live_classes = map (bounded classes "Future live class") live
      val _ = if length (distinct (op =) live_classes) = length live_classes then ()
        else error "Future live class is duplicated"
      val live_set = fold Intset.insert live_classes Intset.empty
      val rows = map (row classes) (controls ~~ children)
      val payload = "{\"authority\":\"untrusted-source-derived-candidate\"," ^
        "\"controls\":" ^ array (map fst rows) ^ "," ^
        "\"format\":\"comma-semantic-future-graph-v4\"," ^
        "\"live_classes\":" ^ array (map (bool o Intset.member live_set) (0 upto (classes - 1))) ^ "," ^
        "\"ordered_children\":" ^ array (map snd rows) ^ "," ^
        "\"source_nodes\":" ^ array (map_index (node classes) nodes) ^ "," ^
        "\"source_radices\":" ^ ints radices ^ "," ^
        "\"source_roots\":" ^ ints (map (bounded (length nodes) "Future source root") roots) ^ "," ^
        "\"state_universe\":\"kind=N,Z; a=2..9; residue=0..923; nested-order\"}\n"
      val _ = if size payload <= max_bytes then () else error "Future graph exceeds its byte bound"
    in payload end
end
