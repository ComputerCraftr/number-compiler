theory Comma_Source20_Symbolic_Rounds
  imports Comma_Source20_Symbolic_Packets
begin

text \<open>Compose checked packets in reverse sector order. A decade crossing
is counted once; the final Fork ends at its Near chart.\<close>

local_setup \<open>
  fn lthy =>
  let
    val ctxt = lthy
    fun num n = Int.toString n
    fun entry (f,d,x) = "Comma_Entry " ^ num f ^ " " ^ num d ^ " " ^ num x
    fun cnat n = Thm.cterm_of ctxt (HOLogic.mk_number HOLogic.natT n)
    fun cv str = Thm.cterm_of ctxt (Syntax.read_term ctxt str)
    fun instantiated theorem f p x e t successor =
      Drule.infer_instantiate ctxt
        (map (fn (name,value) => ((name,0),value))
          [("f",cnat f),("p",cnat p),("delta",cnat 0),("offset",cnat x),
           ("elapsed",cnat e),("t",cnat t)] @
          (case successor of NONE => [] | SOME value => [(("successor",0),cv value)])) theorem
    val packets = @{thms comma_source20_scalar_packets}
    val rows = Comma_Source20_Packets.rows
    fun one ((p,f,x,e,_,_,t,_,_,_,_,_,next),packet)
        (previous,done) =
      let
        val (weight,terminal,outcome,rule_th,tail) =
          (case next of
             NONE => (e,"Comma_Near 1 0 " ^ num t,"Comma_Round_Fork 2 0",
               Drule.infer_instantiate ctxt [(("a",0),cnat 2)]
                 (instantiated @{thm comma_symbolic_entry_receipt_fork} f p x e t NONE), [])
           | SOME (sf,sd,sx) =>
               if sd = 1 then
                 (e+1,entry (sf,sd,sx),"Comma_Round_Cross (" ^ entry (sf,sd,sx) ^ ")",
                  instantiated @{thm comma_symbolic_entry_receipt_cross} f p x e t
                    (SOME (entry (sf,sd,sx))), [])
               else
                 (case previous of
                    SOME (pp,w,term,out,th) =>
                      if pp = p then (e+1+w,term,out,
                        instantiated @{thm comma_symbolic_entry_receipt_continue} f p x e t
                          (SOME (entry (sf,sd,sx))), [th])
                      else error "source20 phase mismatch"
                  | NONE => error "missing source20 round tail"))
        val prop = Syntax.read_prop ctxt ("comma_symbolic_round_receipt " ^ num p ^
          " (Comma_Entry " ^ num f ^ " 0 " ^ num x ^ ") = (" ^ num weight ^ "," ^
          terminal ^ "," ^ outcome ^ ")")
        (* Normalize the entire rule and packet together: simp normalizes the
           goal's 1 to Suc 0 before a conditional rewrite is matched. *)
        val normalize = Simplifier.rewrite_rule (put_simpset HOL_basic_ss ctxt) @{thms One_nat_def}
        val normalized_rule = normalize rule_th
        val normalized_packet = normalize packet
        val step =
          (Goal.prove ctxt [] [] (Thm.concl_of normalized_rule) (fn {context,...} =>
            resolve_tac context [normalized_rule] 1 THEN
            ALLGOALS (FIRST' [resolve_tac context [normalized_packet],
              simp_tac (context |> Simplifier.add_simps
                @{thms comma_round_crossing_def One_nat_def})]))
           handle ERROR message => error ("Source20 packet mismatch at phase " ^ num p ^
             ", sector " ^ num f ^ ":\nselected packet: " ^
             Thm.string_of_thm ctxt normalized_packet ^ "\nreceipt rule: " ^
             Thm.string_of_thm ctxt normalized_rule ^ "\n" ^ message))
        (* Reduce only the proved conclusion with the already checked suffix;
           then resolve it directly against the requested concrete equality. *)
        val reduced = Simplifier.simplify
          (ctxt |> Simplifier.add_simps (@{thms One_nat_def} @ map normalize tail)) step
        val th =
          (Goal.prove ctxt [] [] prop (fn {context,...} =>
            resolve_tac context [reduced] 1 ORELSE
              (simp_tac (put_simpset HOL_basic_ss context |>
                Simplifier.add_simps @{thms One_nat_def}) 1 THEN
               resolve_tac context [reduced] 1))
           handle ERROR message => error ("Source20 receipt conclusion mismatch at phase " ^ num p ^
             ", sector " ^ num f ^ ":\nproved step: " ^ Thm.string_of_thm ctxt reduced ^
             "\nrequested: " ^ Syntax.string_of_term ctxt prop ^ "\n" ^ message))
      in (SOME (p,weight,terminal,outcome,th), th :: done) end
    val (_,results) = fold_rev one (rows ~~ packets) (NONE,[])
    val (_,lthy') = Local_Theory.note
      ((Binding.name "comma_source20_round_receipts", []), results) lthy
  in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_source20_round_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source20 symbolic round receipts" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source20 symbolic round receipts" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
