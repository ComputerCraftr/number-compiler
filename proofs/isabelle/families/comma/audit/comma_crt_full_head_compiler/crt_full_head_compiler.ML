(* Fold one actual selector against independently checked source output,
   full-row and shifted-port receipts. All callbacks retain their owner. *)
structure Comma_CRT_Full_Head_Compiler =
struct
  open Comma_CRT_Proposals
  structure Compare = Comma_CRT_Summary_Compare

  type checked_row = {key: int, height: int, terminal: int, children: int list, label: thm, slots: thm}
  type checked_ports = {north: thm, zero: thm}

  fun make ctxt graph rows receiving output kind digit root limit
      (get_row: int -> checked_row)
      (get_output: int list -> int -> int -> thm)
      (get_ports: int list -> int -> int -> int -> int -> checked_ports) =
    let
      val clock = Compare.clock
      val part = @{term "comma_crt_guarded_row_receipt ::
        nat comma_future_labeled_class_row list \<Rightarrow>
        (comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
          (nat \<times> comma_decade_terminal) option) \<Rightarrow>
        comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> bool"} $ rows
      fun property selected =
        lambda clock (part $ selected $ receiving $ output $ kind $ nat digit $ clock)
      fun instantiate bindings theorem = Drule.infer_instantiate ctxt
        (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
      fun closed fact =
        if Thm.nprems_of fact = 0 andalso null (Thm.hyps_of fact) andalso
            null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
        then () else error "Full head requires closed checked class receipts"
      fun leaf box key (node: node) =
        let
          val {key=row_key,height,terminal,children,label,slots} = get_row key
          val _ = if row_key = key then () else error "Full head class owner returned foreign key"
          val _ = (closed label; closed slots)
          val selected = Thm.term_of (#read node)
          val base = [("rows",rows),("selector",selected),("receiving",receiving),
            ("output",output),("kind",kind),("digit",nat digit),("c",clock),
            ("cid",nat key),("height",nat height)]
          val output_fact = get_output box height terminal
          val _ = if Thm.nprems_of output_fact = 1 then ()
            else error "Full head output receipt needs exactly its source guard"
          val (rule,ports) = (case (children,terminal) of
              ([],0) =>
                (instantiate base @{thm comma_crt_guarded_row_landmine},NONE)
            | ([north,zero],a) =>
                if a < 2 orelse a > 9 then error "Full head fork digit outside boundary"
                else
                  let
                    val (inputs,theorem) = if height = 0 then
                        (filter (fn (name,_) => name <> "height") base,
                          @{thm comma_crt_guarded_row_immediate_fork})
                      else (base,@{thm comma_crt_guarded_row_fork})
                    val raw = instantiate
                      (inputs @ [("a",nat a),("n",nat north),("z",nat zero)]) theorem
                    val cast_only = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
                      @{thms of_nat_0 of_nat_1 of_nat_numeral}
                    val exact = Conv.fconv_rule
                      (Conv.prems_conv (Thm.nprems_of raw) (Simplifier.rewrite cast_only)) raw
                    val shifted = @{term comma_crt_shifted_clock} $
                      HOLogic.mk_number @{typ int} height $ clock
                    val _ = if height = 0 orelse
                        exists (Term.exists_subterm (fn term => term aconv shifted)) (Thm.prems_of exact)
                      then () else error ("Full head leaf " ^ Int.toString key ^
                        " lacks the exact normalized shifted clock for height " ^ Int.toString height)
                  in (exact,SOME (get_ports box height a north zero)) end
            | _ => error "Full head label and ordered slots disagree")
        in Compare.prove_here ctxt box (property selected) (fn {context,prems} =>
          let
            val source_output = output_fact OF prems
            fun step label tactic state =
              (case Seq.pull (tactic state) of
                SOME (first,rest) => Seq.cons first rest
              | NONE => error ("Full head leaf " ^ Int.toString key ^ " failed " ^ label ^ ": " ^
                  Syntax.string_of_term context (Thm.term_of (Thm.cprem_of state 1))))
            val common = step "receipt introduction" (resolve_tac context [rule] 1) THEN
              step "exact selected class" (SOLVED' (simp_tac context) 1) THEN
              step "source output" (resolve_tac context [source_output] 1) THEN
              step "checked row label" (resolve_tac context [label] 1)
          in
            (case ports of
              NONE => common THEN step "checked empty ports" (resolve_tac context [slots] 1)
            | SOME {north,zero} =>
                common THEN step "ordered north port" (resolve_tac context [north OF prems] 1) THEN
                  step "ordered zero port" (resolve_tac context [zero OF prems] 1) THEN
                  step "checked ordered slots" (resolve_tac context [slots] 1))
          end) end
      val fold = Comma_CRT_Guarded_Row_Fold.make ctxt graph limit property leaf
    in fn box => fold box root end
end
