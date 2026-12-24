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
  val rules = if Thm.is_reflexive eq then [proof] else [eq, proof]
  val result = Goal.prove ctxt [] [] goal (fn {context,...} =>
    simp_tac (fold Simplifier.add_simp rules (put_simpset HOL_basic_ss context)) 1)
  val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
    then () else error "Untrusted endpoint square"
 in snd (Local_Theory.note ((binding, []), [result]) lthy) end
end
\<close>
text \<open>Exercise both halves of the shared 16-bit split at its first
nonzero high and low limbs. Check the public theorem independently.\<close>
definition quadratic_split_boundary :: int where "quadratic_split_boundary = 65537"
local_setup \<open>Quadratic_Endpoint.certify @{term quadratic_split_boundary}
  @{thms quadratic_split_boundary_def}
  @{binding quadratic_endpoint_split_square}\<close>

ML \<open>
  val checked = @{thms quadratic_split_boundary_def quadratic_endpoint_split_square};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted split endpoint";
\<close>

end
