theory Double_Reverse_Height_Dot
  imports Double_Reverse_Height_Rows.Double_Reverse_Height_Rows
begin

lemma height_dot_sum:
  fixes a b c d x y z w p q r s v :: int
  assumes "a*x=p" "b*y=q" "c*z=r" "d*w=s" "p+q+r+s=v"
  shows "a*x+b*y+c*z+d*w=v"
  by (simp only: assms)

ML \<open>
structure Height_Dot =
struct
fun certify target target_def left right binding lthy =
 let
  val context = Local_Theory.target_of lthy
  fun rhs th = Thm.prop_of th |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> #2
  fun number (Const (@{const_name uminus}, _) $ term) = ~ (#2 (HOLogic.dest_number term))
    | number term = #2 (HOLogic.dest_number term)
  val us = map (number o rhs) left
  val vs = map (number o rhs) right
  val _ = if length us = 4 andalso length vs = 4 then () else error "Expected four dot product coordinates"
  val table = Height_Split_Product.empty ()
  val products = map2 (Height_Determinant.product context table) us vs
  val vals = map2 (curry (op *)) us vs
  val total = fold (curry (op +)) vals 0
  fun integer n = HOLogic.mk_number @{typ int} n
  fun bind name n = (((name, 0), @{typ int}), Thm.cterm_of context (integer n))
  val bindings = map2 bind ["a","b","c","d","x","y","z","w","p","q","r","s","v"]
    (us @ vs @ vals @ [total])
  val step = Thm.instantiate (TVars.empty, Vars.make bindings) @{thm height_dot_sum}
  val partial = fold (fn fact => fn rule => Thm.implies_elim rule fact) products step
  val sumproof = Goal.prove context [] [] (Thm.term_of (Thm.cprem_of partial 1))
    (fn {context,...} => simp_tac context 1)
  val result = Thm.implies_elim partial sumproof
  val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (target, integer total))
  val source = Goal.prove context [] [] goal (fn {context,...} =>
    simp_tac (fold Simplifier.add_simp (target_def :: left @ right @ [result])
      (put_simpset HOL_basic_ss context)) 1)
  val checked = source :: result :: products
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Gram dot product"
 in snd (Local_Theory.note ((binding, []), [source]) lthy) end
end
\<close>

ML \<open>
  val checked = @{thms height_dot_sum};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
