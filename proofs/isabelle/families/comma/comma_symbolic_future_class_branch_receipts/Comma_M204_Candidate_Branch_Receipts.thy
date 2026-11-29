theory Comma_M204_Candidate_Branch_Receipts
  imports Comma_Symbolic_Future_Class_Node_Receipts.Comma_M204_Candidate_Node_Receipts
begin

text \<open>A small first batch checks concrete branch nodes against the
already published candidate table. Its kernel theorems do not imply whole-table
wellformedness or any physical source correspondence.\<close>

ML \<open>
structure Comma_M204_Branch_Receipts =
struct
  val seeds = Vector.fromList (Comma_Future_M204_Candidate_Data.classes_seeds ())
  fun issue ctxt i =
    let
      val (table, size, lookup) =
        (case !Comma_M204_Table_Lookup.state of
          SOME handle_data => handle_data
        | NONE => error "Published candidate table lookup is unavailable")
      val _ = if table aconv @{term comma_m204_candidate_nodes} then ()
        else error "Candidate lookup handle names a different table"
      val children =
        (case Vector.sub (seeds, i) of
          Comma_CRT_MDD_Arena.Seed_Branch (_, cs) => cs
        | Comma_CRT_MDD_Arena.Seed_Leaf _ => [])
      val indices = distinct (op =) (i :: children)
      val indexed = map (fn n => (n, lookup n RS @{thm meta_eq_to_obj_eq})) indices
      val one_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms One_nat_def}
      val one_variants = map (Simplifier.full_simplify one_context o #2)
        (filter (fn (n, _) => n = 1) indexed)
      val facts = size :: (map #2 indexed @ one_variants)
      val nat = HOLogic.mk_number @{typ nat}
      val goal = HOLogic.mk_Trueprop
        (@{term "comma_crt_mdd_node_ordered :: nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> bool"} $
          @{term "[3,4,7,11] :: nat list"} $ table $ nat i)
      val context = ctxt |> Simplifier.add_simps facts
        |> Simplifier.add_simps @{thms comma_crt_mdd_node_ordered_def}
      val result = Goal.prove ctxt [] [] goal
        (fn _ => Simplifier.asm_full_simp_tac context 1)
      val _ = if Thm.prop_of result aconv goal andalso Thm.nprems_of result = 0
          andalso null (Thm.hyps_of result) andalso null (Thm.tpairs_of result)
        then () else error "Candidate branch receipt has an unexpected proposition"
    in result end
end
\<close>

ML \<open>tracing "M204 candidate branch batch: 16 ordered nodes start"\<close>
local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val receipts = map (Comma_M204_Branch_Receipts.issue ctxt) (4716 upto 4731)
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_m204_candidate_first_branch_batch", []), receipts) lthy
  in lthy' end\<close>
ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 candidate branch batch" @{thms comma_m204_candidate_first_branch_batch};
  val _ = tracing "M204 candidate branch batch: 16 ordered nodes complete";
\<close>

end
