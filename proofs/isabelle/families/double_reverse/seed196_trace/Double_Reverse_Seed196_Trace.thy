theory Double_Reverse_Seed196_Trace
  imports Double_Reverse_Seed196_Trace_Half.Double_Reverse_Seed196_Trace_Half
begin

local_setup \<open>fn lthy =>
 let
   val ctxt = Local_Theory.target_of lthy
   val mid = @{thm rail4_midpoint}
   val state = (case Thm.term_of (Thm.rhs_of mid) of
       Const (@{const_name Some}, _) $ u => u
     | _ => error "Refused midpoint")
   fun trace t = @{thm meta_eq_to_obj_eq} OF
     [Code_Simp.dynamic_conv ctxt (Thm.cterm_of ctxt t)]
   val first = @{thm rail4_first_trace}
   val second = trace (@{term "rail4_trace 96 96"} $ state)
   val joined = @{thm rail4_trace_join} OF
     [first, @{thm meta_eq_to_obj_eq} OF [mid], second]
   val ss = fold Simplifier.add_simp @{thms append.simps rail4_read_def}
     (put_simpset HOL_basic_ss ctxt)
   val fact = Simplifier.full_simplify ss joined
   val (_,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
   val _ = if length (HOLogic.dest_list rhs) = 768 andalso
     null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
     then () else error "Missing checked cut 152 export word"
 in snd (Local_Theory.note ((@{binding seed196_cut152_export_word}, []), [fact]) lthy) end\<close>

ML \<open>
  val checked = @{thms seed196_cut152_export_word};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 196 rail authority";
\<close>
end
