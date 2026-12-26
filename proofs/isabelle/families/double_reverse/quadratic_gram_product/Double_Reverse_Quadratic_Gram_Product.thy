theory Double_Reverse_Quadratic_Gram_Product
  imports Double_Reverse_Height_Extension.Double_Reverse_Height_Split_Product
begin

ML \<open>
structure Quadratic_Gram_Product =
struct
fun certify lhs rhs left right binding lthy =
 let
  val ctxt = Local_Theory.target_of lthy
  fun number th =
    let val t = Thm.prop_of th |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> #2
    in case t of Const (@{const_name uminus}, _) $ v => ~ (#2 (HOLogic.dest_number v))
       | v => #2 (HOLogic.dest_number v) end
  val a = number left and b = number right
  val product = Height_Determinant.product ctxt (Height_Split_Product.empty ()) a b
  val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
    (HOLogic.mk_binop @{const_name times} (lhs,rhs), HOLogic.mk_number @{typ int} (a*b)))
  val result = Goal.prove ctxt [] [] goal (fn {context,...} =>
    simp_tac (fold Simplifier.add_simp [left,right,product] (put_simpset HOL_basic_ss context)) 1)
  val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
    then () else error "Untrusted Gram product"
 in snd (Local_Theory.note ((binding, []), [result]) lthy) end
end
\<close>


end
