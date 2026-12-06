theory Comma_CRT_Arena_Publisher
  imports Comma_CRT_Receipt_Interface.Comma_CRT_Receipt_Interface
begin

text \<open>The publisher checks proposal structure and registers one named reader
arena. Digest checks establish input identity only; source authority, guarded
recurrence and coverage must still be proved for each requested representative.\<close>

ML_file "crt_arena_publisher.ML"

ML \<open>
  fun refuse description action =
    (case Exn.capture action () of Exn.Exn (ERROR _) => ()
      | _ => error ("CRT arena publisher accepted " ^ description));
  val _ = refuse "a non-object proposal" (fn () =>
    Comma_CRT_Arena_Publisher.document Comma_CRT_Proposals.Control
      (XML.Elem (("int",[]),[XML.Text "0"])));
  val first: Comma_CRT_Arena_Publisher.source_receipt =
    {offset=6,guards=[[1,1,1,1]],representative = @{thm TrueI},proofs=[@{thm TrueI}],used=1};
  val wrong: Comma_CRT_Arena_Publisher.recurrence_receipt =
    {offset=35,guards=[[1,1,1,1]],proofs=[@{thm TrueI}],used=1};
  val _ = refuse "a different representative" (fn () =>
    Comma_CRT_Arena_Publisher.combine first wrong);
\<close>

end
