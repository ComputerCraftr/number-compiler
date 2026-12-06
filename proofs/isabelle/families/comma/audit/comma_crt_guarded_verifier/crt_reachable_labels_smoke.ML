(* Load after the proposal, cofactor, and range structures. *)
local
  open Comma_CRT_Proposals
  val declarations = [Items [String "stop",Number 0],Items [String "cross",Number 2],
    Items [String "branch",Number 0,Items
      [Items [Number 3,Number 0],Items [Number 12,Number 1]]],
    Items [String "residue",Number 1]]
  val graph = materialize @{context} 4 declarations
  val range = Comma_CRT_Reachable_Labels.make @{context} graph
  val result = range 2
  val _ = if length (#labels result) = 2 andalso
      exists (fn t => t aconv @{term "Comma_Summary_Stop Comma_Terminal_Landmine"}) (#labels result) andalso
      exists (fn t => t aconv @{term "Comma_Summary_Cross 2"}) (#labels result) andalso
      null (Thm_Deps.all_oracles [#theorem result]) then ()
    else error "CRT range lost a Stop/Cross label or used an oracle"
  val _ = (case Exn.capture (fn () =>
      range 3) () of
      Exn.Exn _ => () | Exn.Res _ => error "Selector node admitted as Control")
  val _ = (case Exn.capture (fn () =>
      Comma_CRT_Reachable_Labels.make_bounded @{context} graph 1 2) () of
      Exn.Exn (ERROR _) => () | _ => error "CRT range exceeded its explicit node budget")
in end
