(* Load after crt_entry_guard.ML in a proof context. The mixed lane contains
   two physical selector residues and must not issue a constant theorem. *)
local
  val masks = [5,7,127,2047]
  val powers = Comma_CRT_Entry_Guard.prepare @{context}
  val _ = Comma_CRT_Entry_Guard.issue @{context} powers 220 2 masks 100
  val _ = Comma_CRT_Entry_Guard.issue @{context} powers 460 22 [10,4,127,1] 160
  val _ = Comma_CRT_Entry_Guard.issue @{context} powers 140 6 [10,4,127,1] 40
  fun refuses action = (case Exn.capture action () of
      Exn.Exn _ => () | Exn.Res _ => error "Entry guard accepted a negative control")
  val _ = refuses (fn () => Comma_CRT_Entry_Guard.issue @{context} powers 220 2 [3,7,127,2047] 100)
  val _ = refuses (fn () => Comma_CRT_Entry_Guard.issue @{context} powers 220 2 [0,7,127,2047] 100)
  val _ = refuses (fn () => Comma_CRT_Entry_Guard.issue @{context} powers 220 1 masks 100)
in end
