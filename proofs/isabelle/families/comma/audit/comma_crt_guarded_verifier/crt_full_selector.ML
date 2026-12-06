(* Authenticate one local power selector on its actual ordered CRT decision.
   The supported arithmetic orders sum to a bounded local catalogue. *)
structure Comma_CRT_Full_Selector =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Compare = Comma_CRT_Summary_Compare
  structure Entry_Guard = Comma_CRT_Entry_Guard
  val full = [15,7,127,2047]

  fun issue ctxt prepared graph displacement order root =
    let
      val leaves = Unsynchronized.ref 0
      val selected = @{term comma_crt_entry_selector} $ nat displacement $
        (@{term comma_crt_clock_record} $ Compare.clock) $ nat 0
      val selector_some = @{term "Some :: nat \<Rightarrow> nat option"}
      fun property (node: node) = lambda Compare.clock (HOLogic.mk_eq
        (Thm.term_of (#read node) $ Compare.clock,selector_some $ selected))
      fun check masks id =
        let
          val current = get graph id
          val _ = if #kind current = Selector then () else error "Foreign CRT selector response"
          val statement = property current
        in case #shape current of
            Literal residue =>
              let
                val _ = leaves := !leaves + 1
                val number = snd (HOLogic.dest_number residue)
                val scalar = Entry_Guard.issue ctxt prepared displacement order masks number
              in Compare.prove_here ctxt masks statement (fn {context,prems} =>
                simp_tac (put_simpset HOL_basic_ss context |>
                  Simplifier.add_simps [scalar OF prems]) 1) end
          | Decision (axis,children) =>
              let
                val lane = nth masks axis
                fun branch (mask,child) =
                  let val common = Compare.overlap mask lane in
                    if common = 0 then NONE
                    else
                      let
                        val region = Compare.select masks axis common
                        val subproof = check region child
                        val edge = Cofactor.selected_edge ctxt graph region id child
                        val proof = Compare.prove_here ctxt region statement
                          (fn {context,prems} =>
                            let val scalar = put_simpset HOL_basic_ss context |>
                                Simplifier.add_simps [edge OF prems]
                            in SOLVED' (simp_tac scalar THEN'
                              (TRY o resolve_tac context [subproof OF prems])) 1 end)
                      in SOME (common,proof) end
                  end
                val checked = map_filter branch children
              in (case checked of
                  [(only,proof)] => if only = lane then proof
                    else error "Local selector misses part of its clock"
                | [] => error "Local selector has an empty cofactor"
                | _ => Cofactor.join ctxt masks axis checked statement) end
        end
      val proof = check full root
    in {proof=proof,leaves= !leaves} end
  fun catalogue ctxt prepared graph (bindings: Comma_CRT_Source_Charts.local_result Termtab.table) =
    let
      val orders = Entry_Guard.issued_orders prepared
      fun include_binding (_, {action,selector,...}: Comma_CRT_Source_Charts.local_result) owner =
        (case (action,selector) of
          (Comma_CRT_Source_Charts.Entry_Action (displacement,_),SOME read) =>
            (case Inttab.lookup owner displacement of
              NONE => Inttab.update_new (displacement,read) owner
            | SOME prior =>
                if Thm.term_of (#read prior) aconv Thm.term_of (#read read) then owner
                else error "Source bindings disagree on a local displacement selector")
        | (Comma_CRT_Source_Charts.Entry_Action _,NONE) => error "Source Entry lacks a selector"
        | _ => owner)
      val source = fold include_binding (Termtab.dest bindings) Inttab.empty
      val _ = if Inttab.keys source = sort int_ord (map fst orders) then ()
        else error "Source graph omitted a certified local displacement"
      fun prove (modulus,order) =
        let val root = the (Inttab.lookup source modulus)
        in issue ctxt prepared graph modulus order (#id root) end
    in map prove orders end

end
