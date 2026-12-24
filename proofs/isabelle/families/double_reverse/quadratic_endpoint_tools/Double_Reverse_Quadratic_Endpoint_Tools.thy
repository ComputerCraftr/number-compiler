theory Double_Reverse_Quadratic_Endpoint_Tools
  imports Double_Reverse_Height_Extension.Double_Reverse_Height_Split_Product
begin

ML \<open>
structure Quadratic_Endpoint =
struct
fun certify target definitions binding lthy =
 let
  val ctxt = Local_Theory.target_of lthy
  val ss = fold Simplifier.add_simp definitions (put_simpset HOL_basic_ss ctxt)
  val expanded = Simplifier.rewrite ss (Thm.cterm_of ctxt target)
  val eq = Thm.transitive expanded (Simplifier.rewrite ctxt (Thm.rhs_of expanded))
  val literal = Thm.term_of (Thm.rhs_of eq)
  fun number (Const (@{const_name uminus}, _) $ t) = ~ (#2 (HOLogic.dest_number t))
    | number t = #2 (HOLogic.dest_number t)
  val n = number literal
  val proof = Height_Determinant.product ctxt (Height_Split_Product.empty ()) n n
  val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
    (HOLogic.mk_binop @{const_name times} (target,target), HOLogic.mk_number @{typ int} (n*n)))
  val result = Goal.prove ctxt [] [] goal (fn {context,...} =>
    simp_tac (fold Simplifier.add_simp (eq :: [proof]) (put_simpset HOL_basic_ss context)) 1)
  val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
    then () else error "Untrusted endpoint square"
 in snd (Local_Theory.note ((binding, []), [result]) lthy) end
end
\<close>


end
