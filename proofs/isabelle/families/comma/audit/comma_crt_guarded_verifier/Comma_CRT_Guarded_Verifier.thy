theory Comma_CRT_Guarded_Verifier
  imports Comma_CRT_Summary_View
begin

ML_file "crt_proposal.ML"
ML_file "crt_guarded_cofactor.ML"
ML_file "crt_reader_coverage.ML"
ML_file "crt_summary_compare.ML"
ML_file "crt_source_chart_check.ML"
ML_file "crt_entry_guard.ML"
ML_file "crt_entry_guard_smoke.ML"
ML_file "crt_full_selector.ML"
ML_file "crt_source_read.ML"
ML_file "crt_source_partition.ML"
ML_file "crt_boundary_head_adapter.ML"
ML_file "crt_source_read_smoke.ML"
local_setup \<open>prove_crt_source_boundary\<close>
ML_file "crt_reachable_labels.ML"
ML_file "crt_reachable_labels_smoke.ML"
ML_file "crt_cofactor_hints.ML"
ML_file "crt_proposal_smoke.ML"

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val input = XML.parse
      ("<array><array><string>residue</string><int>11</int></array>" ^
       "<array><string>residue</string><int>13</int></array>" ^
       "<array><string>branch</string><int>0</int><array>" ^
       "<array><int>3</int><int>0</int></array>" ^
       "<array><int>12</int><int>1</int></array></array></array></array>")
    val Items data = decode input
    val graph = materialize @{context} 3 data
    val read = Thm.term_of (#read (get graph 2))
    fun checked c expected =
      let
        val equation = HOLogic.mk_Trueprop (HOLogic.mk_eq (read $ c, expected))
      in
        Goal.prove @{context} [] [] equation
          (fn {context,...} =>
            simp_tac (context |> Simplifier.add_simps
              @{thms comma_crt_choose.simps comma_crt_axis_def}) 1)
      end
    val traces = [checked @{term "(1,0,0,0) :: comma_summary_clock"} @{term "Some (11::nat)"},
      checked @{term "(3,0,0,0) :: comma_summary_clock"} @{term "Some (13::nat)"}]
    fun rejected left right =
      let
        val mutated = take 2 data @
          [Items [String "branch", Number 0,
            Items [Items [Number left,Number 0], Items [Number right,Number 1]]]]
      in
        (case Exn.capture (materialize @{context} 3) mutated of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT proposal accepted an invalid clock partition")
      end
    val _ = rejected 7 12
    val _ = rejected 1 12
    val cofactor = Comma_CRT_Guarded_Cofactor.selected_edge @{context} graph [3,7,127,2047] 2 0
    val other = Comma_CRT_Guarded_Cofactor.selected_edge @{context} graph [12,7,127,2047] 2 1
    val shared_edges = Comma_CRT_Guarded_Cofactor.make_edges @{context} graph
    val same_a = #selected shared_edges [1,1,127,2047] 2 0
    val same_b = #selected shared_edges [1,2,127,2047] 2 0
    val same_wrap = #receiving shared_edges [8,1,127,2047] 2 0
    val _ = (case #stats shared_edges () of {issued=1,reused=2} => ()
      | _ => error "CRT edge lane was not shared across boxes and rotation")
    val _ = (case Exn.capture (fn () => #selected shared_edges [1,1,127,2047] 2 1) () of
        Exn.Exn (ERROR _) => () | _ => error "CRT edge accepted another sibling")
    val _ = (case Exn.capture (fn () => #receiving shared_edges [2,1,127,2047] 2 0) () of
        Exn.Exn (ERROR _) => () | _ => error "CRT edge accepted a wrong rotation")
    val wrapped = Comma_CRT_Guarded_Cofactor.receiving_edge @{context} graph [8,7,127,2047] 2 0
    val _ = (case Exn.capture
        (Comma_CRT_Guarded_Cofactor.receiving_edge @{context} graph [4,7,127,2047] 2) 0 of
      Exn.Exn (ERROR _) => () | _ => error "CRT receiving edge accepted a wrong seam")
    val _ = (case Exn.capture
        (Comma_CRT_Guarded_Cofactor.receiving_edge @{context} graph [0,7,127,2047] 2) 0 of
      Exn.Exn (ERROR _) => () | _ => error "CRT receiving edge accepted an empty mask")
    val range = @{term "\<lambda>f :: comma_summary_clock \<Rightarrow> nat option. \<lambda>c.
      f c = Some 11 \<or> f c = Some 13"} $ read |> Envir.beta_norm
    fun in_range masks edge =
      let
        val c = Free ("crt_clock", clockT)
        val guarded = @{term comma_crt_box} $ Comma_CRT_Guarded_Cofactor.guard masks
        val premise = HOLogic.mk_Trueprop (HOLogic.mk_mem (c,guarded))
        val conclusion = HOLogic.mk_Trueprop (Envir.beta_norm (range $ c))
      in
        Goal.prove @{context} ["crt_clock"] [premise] conclusion
          (fn {context,prems} =>
            resolve_tac context @{thms disjI1 disjI2} 1 THEN
            resolve_tac context [edge] 1 THEN resolve_tac context prems 1)
      end
    val joined = Comma_CRT_Guarded_Cofactor.join @{context} [15,7,127,2047] 0
      [(3,in_range [3,7,127,2047] cofactor),(12,in_range [12,7,127,2047] other)] range
    val _ = (case Exn.capture
        (Comma_CRT_Guarded_Cofactor.selected_edge @{context} graph [15,7,127,2047] 2) 0 of
      Exn.Exn (ERROR _) => ()
      | _ => error "CRT cofactor accepted a guard that spans different responses")
    fun summary height label = Items [String "summary",Number height,Number label]
    fun split axis first second = Items [String "branch",Number axis,Items
      [Items [Number (fst first),Number (snd first)],Items [Number (fst second),Number (snd second)]]]
    val compare_arena = materialize ctxt 16
      [summary 1 0,summary 2 0,summary 3 0,summary 0 0,summary 0 2,
        split 1 (1,0) (6,1),split 1 (1,0) (6,2),
        split 1 (2,3) (5,0),split 1 (2,3) (5,1),split 1 (2,4) (5,1),
        split 0 (3,5) (12,6),split 0 (6,7) (9,8),split 0 (6,7) (9,9)]
    fun compare left right = Comma_CRT_Summary_Compare.under_guard ctxt [15,7,127,2047]
      {arena=compare_arena,id=left,receiving=false}
      {arena=compare_arena,id=right,receiving=true}
    val {proof=shifted_join,issued,reused} = compare 10 11
    val _ = if issued <= 6 andalso reused > 0 then ()
      else error "A common receiving proof was issued again under a discharged coordinate"
    val _ = (case Exn.capture (compare 10) 12 of Exn.Exn (ERROR _) => ()
      | _ => error "CRT summary comparison lost the receiving terminal")
    val weaken = Comma_CRT_Guarded_Cofactor.make_weaken ctxt
    val _ = (case Exn.capture
        (fn () => weaken [15,7,127,2047] [3,7,127,2047] range joined) () of
        Exn.Exn _ => ()
      | _ => error "CRT guard inclusion accepted a wider queried box")
    val covered = Comma_CRT_Reader_Coverage.make ctxt compare_arena 16 10
    val _ = (case Thm.prems_of covered of
      [premise] => if Term.head_of (HOLogic.dest_Trueprop premise) aconv
        @{term comma_summary_clock_admitted}
        then () else error "CRT reader coverage lost its admitted clock"
      | _ => error "CRT reader coverage has an unexpected guard")
    val _ = (case Exn.capture (Comma_CRT_Reader_Coverage.make ctxt compare_arena 2) 10 of
      Exn.Exn (ERROR "CRT reader coverage exceeds its node budget") => ()
      | _ => error "CRT reader coverage did not charge its reachable nodes")
    val literal = get compare_arena 0
    val wrong: node = {id=0,kind=Summary,shape= #shape literal,
      read=Thm.cterm_of ctxt @{term "\<lambda>c :: comma_summary_clock.
        None :: (nat \<times> comma_decade_terminal) option"},definition=NONE}
    val missing = Inttab.update (0,wrong) compare_arena
    val _ = (case Exn.capture (Comma_CRT_Reader_Coverage.make ctxt missing 16) 0 of
      Exn.Exn (ERROR _) => ()
      | _ => error "CRT reader coverage certified an absent payload")
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "typed CRT proposals and guarded cofactors" (traces @ [cofactor,other,wrapped,same_a,same_b,same_wrap,joined,shifted_join,covered])
  in
    #2 (Local_Theory.note
      ((Binding.name "comma_crt_guarded_receiving_smoke", []), [wrapped,shifted_join]) lthy)
  end
\<close>

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "guarded receiving comparison" @{thms comma_crt_guarded_receiving_smoke};
\<close>

end
