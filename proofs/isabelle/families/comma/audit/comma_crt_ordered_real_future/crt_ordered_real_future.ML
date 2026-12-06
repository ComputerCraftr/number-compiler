(* Real-data receiver regression for equal current outputs with distinct
   ordered future classes. The payload is injected as already-decoded typed
   Items by Comma_CRT_Real_Head_Inputs; this file performs no XML or file IO. *)
structure Comma_CRT_Ordered_Real_Future =
struct
  open Comma_CRT_Proposals
  structure Compare = Comma_CRT_Summary_Compare
  structure Ports = Comma_CRT_Ordered_Future_Ports

  type head = {source: value, summary: int, selector: int}
  datatype child_shape = Terminal_Leaf | Ordered_Slots of int * int
  type scenario = {phase: int, masks: int list, class_id: int,
    north: int, zero: int}

  fun object_fields (Object fields) = fields
    | object_fields _ = error "Real future fixture needs the typed source proposal"

  fun list_field name fields =
    (case field name fields of Items values => values
      | _ => error ("Real future proposal field is not a list: " ^ name))

  fun head side digit rows =
    let
      fun decode (Items [String actual_side,Number actual_digit,source,
          Number summary,Number selector]) =
            if actual_side = side andalso actual_digit = digit
            then SOME ({source=source,summary=summary,selector=selector}: head)
            else NONE
        | decode _ = error "Real future head row is malformed"
    in
      (case map_filter decode rows of [result] => result
        | _ => error "Real future head is absent or duplicated")
    end

  fun require_head label actual expected =
    if actual = expected then () else error ("Real future head mismatch: " ^ label)

  fun class_row classes index =
    if 0 <= index andalso index < length classes then nth classes index
    else error "Real future class reference is outside the class table"

  fun require_kind graph root expected =
    if #kind (get graph root) = expected then ()
    else error ("Real future reader has the wrong output type at " ^ Int.toString root)

  fun phase_masks phase = map (fn domain =>
    IntInf.toInt (IntInf.<< (1,Word.fromInt (phase mod domain)))) domains

  fun class_fields classes index =
    (case class_row classes index of
      Items [Number height,Number terminal,Number _,Items children] =>
        (height,terminal,children)
    | _ => error "Real future class row is malformed")

  fun child_shape children =
    (case children of
      [Items [String "none"]] => Terminal_Leaf
    | [Items [String "N",Number north],Items [String "Z",Number zero]] =>
        Ordered_Slots (north,zero)
    | _ => error "Real future class has malformed ordered children")

  fun require_class classes index expected_height expected_terminal expected_children =
    let
      val (height,terminal,children) = class_fields classes index
      val observed_children = child_shape children
    in
      if height = expected_height andalso terminal = expected_terminal andalso
          observed_children = expected_children then ()
      else error ("Real future class row differs at " ^ Int.toString index)
    end

  fun is_source_chart source side digit =
    (case (side,source) of
      ("N",Items [String "near",Number f,Number 0,Number 1]) => f = digit-1
    | ("Z",Items [String "entry",Number f,Number 0,Number 0]) => f = digit
    | _ => false)

  fun readout reserve ctxt graph masks root label =
    let
      val literal = materialize ctxt 1 [Items [String "residue",Number label]]
      val actual: Compare.reader = {arena=graph,id=root,receiving=false}
      val expected: Compare.reader = {arena=literal,id=0,receiving=false}
    in Compare.compare_counted reserve ctxt masks I actual expected end

  fun summary_readout reserve ctxt graph masks root height terminal =
    let
      val literal = materialize ctxt 1
        [Items [String "summary",Number height,Number terminal]]
      val actual: Compare.reader = {arena=graph,id=root,receiving=false}
      val expected: Compare.reader = {arena=literal,id=0,receiving=false}
    in Compare.compare_counted reserve ctxt masks I actual expected end

  fun reject label transition =
    (case Exn.capture transition () of
      Exn.Exn (ERROR _) => ()
    | _ => error ("Real future fixture accepted " ^ label))

  fun run ctxt proposal =
    let
      val fields = object_fields proposal
      val heads = list_field "readers" fields
      val declarations = list_field "nodes" fields
      val classes = list_field "classes" fields
      val _ = (case field "schema" fields of
          String "comma-crt-boundary-future-proposal-v1" => ()
        | _ => error "Real future proposal schema differs")
      val _ = (case field "domains" fields of
          Items [Number 4,Number 3,Number 7,Number 11] => ()
        | _ => error "Real future proposal clock domains differ")
      val (graph,_) = materialize_in false ctxt 10000 declarations

      val n3 = head "N" 3 heads
      val n5 = head "N" 5 heads
      val z5 = head "Z" 5 heads
      val _ = if is_source_chart (#source n3) "N" 3 then ()
        else error "Real future N3 source chart differs"
      val _ = require_head "N3 summary/selector roots" (#summary n3,#selector n3) (875,1540)
      val _ = if is_source_chart (#source n5) "N" 5 then ()
        else error "Real future N5 source chart differs"
      val _ = require_head "N5 summary/selector roots" (#summary n5,#selector n5) (2312,2821)
      val _ = if is_source_chart (#source z5) "Z" 5 then ()
        else error "Real future Z5 source chart differs"
      val _ = require_head "Z5 summary/selector roots" (#summary z5,#selector z5) (7138,7621)
      val _ = List.app (fn (root,kind) => require_kind graph root kind)
        [(875,Summary),(1540,Selector),(2312,Summary),(2821,Selector),
         (7138,Summary),(7621,Selector)]

      val _ = require_class classes 39 0 5 (Ordered_Slots (798,4355))
      val _ = require_class classes 8 0 5 (Ordered_Slots (0,3645))
      val _ = require_class classes 798 1 0 Terminal_Leaf
      val _ = require_class classes 4355 3 7 (Ordered_Slots (5718,0))
      val _ = require_class classes 0 0 0 Terminal_Leaf
      val _ = require_class classes 3645 3 0 Terminal_Leaf

      val scenarios: scenario list =
        [{phase=10,masks=[4,2,8,1024],class_id=39,north=798,zero=4355},
         {phase=25,masks=[2,2,16,8],class_id=8,north=0,zero=3645}]
      val comparisons = Unsynchronized.ref 0
      fun reserve () =
        if !comparisons < 100000 then comparisons := !comparisons + 1
        else error "Real future fixture exceeded its checked comparison budget"
      val issue_ports = Ports.make ctxt graph reserve

      fun positive ({phase,masks,class_id,north,zero}: scenario) =
        let
          val _ = if masks = phase_masks phase then ()
            else error "Real future singleton guard does not match its phase"
          val _ = Comma_CRT_Guarded_Cofactor.guard masks
          val summary = summary_readout reserve ctxt graph masks (#summary n3) 0 5
          val selector = readout reserve ctxt graph masks (#selector n3) class_id
          val slots = issue_ports masks 0 (#selector n5,north) (#selector z5,zero)
          val _ = writeln ("Real ordered future phase=" ^ Int.toString phase ^
            " output=(0,Fork5) class=" ^ Int.toString class_id ^
            " slots=(N:" ^ Int.toString north ^ ",Z:" ^ Int.toString zero ^ ")")
        in [#proof summary,#proof selector,#1 (#north slots),#1 (#zero slots)] end

      val proofs = maps positive scenarios
      val _ = reject "the phase-10 class alias"
        (fn () => readout reserve ctxt graph [4,2,8,1024] (#selector n3) 8)
      val _ = reject "the phase-25 class alias"
        (fn () => readout reserve ctxt graph [2,2,16,8] (#selector n3) 39)
      val _ = reject "the phase-10 swapped N/Z slots"
        (fn () => issue_ports [4,2,8,1024] 0 (#selector n5,4355) (#selector z5,798))
      val _ = reject "the phase-25 swapped N/Z slots"
        (fn () => issue_ports [2,2,16,8] 0 (#selector n5,3645) (#selector z5,0))
      (* The crossed source has its own exact singleton clock. Its children
         are selected at the successor clock, not at the requesting clock. *)
      val n7 = head "N" 7 heads
      val z7 = head "Z" 7 heads
      val _ = if is_source_chart (#source n7) "N" 7 andalso
          is_source_chart (#source z7) "Z" 7 then ()
        else error "Crossed N3 future has foreign N7/Z7 source charts"
      val _ = List.app (fn root => require_kind graph root Selector)
        [#selector n7,#selector z7]
      val cross_masks = phase_masks 57
      val _ = if cross_masks = [2,1,2,4] andalso
          Ports.rotate 1 cross_masks = phase_masks 58 then ()
        else error "Crossed N3 singleton or successor clock differs"
      val before_cross = !comparisons
      val parent57 = readout reserve ctxt graph cross_masks (#selector n3) 1905
      val children58 = issue_ports cross_masks 1 (#selector n7,1571) (#selector z7,798)
      val _ = reject "the phase-57 swapped shifted N7/Z7 slots"
        (fn () => issue_ports cross_masks 1 (#selector n7,798) (#selector z7,1571))
      val _ = writeln ("Real ordered future crossed N3 phase=57 class=1905 " ^
        "successor_phase=58 slots=(N:1571,Z:798) comparisons=" ^
        Int.toString (!comparisons - before_cross))
      val bind_clock = Thm.forall_intr
        (Thm.cterm_of ctxt Comma_CRT_Ordered_Future_Ports.clock)
      val crossed = [#proof parent57,#1 (#north children58),#1 (#zero children58)]
    in (map bind_clock proofs,map bind_clock crossed) end
end
