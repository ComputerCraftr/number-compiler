theory Double_Reverse_Height_Rows
  imports Double_Reverse_Height_Extension.Double_Reverse_Height_Split_Product
begin

lemma height_row_sum:
  fixes a b c x y z p q r v :: int
  assumes "a*x=p" "b*y=q" "c*z=r" "p+q+r=v"
  shows "a*x+b*y+c*z=v"
  by (simp only: assms)

ML \<open>
structure Height_Row =
struct
fun certify row f coeffs scales binding lthy =
 let
  val context = Local_Theory.target_of lthy
  fun rhs th = Thm.prop_of th |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> #2
  fun number (Const (@{const_name uminus}, _) $ term) = ~ (#2 (HOLogic.dest_number term))
    | number term = #2 (HOLogic.dest_number term)
  val us = map (number o rhs) coeffs
  val xs = map (number o rhs) scales
  val table = Height_Split_Product.empty ()
  val products = map2 (Height_Determinant.product context table) us xs
  val vals = map2 (curry (op *)) us xs
  val total = fold (curry (op +)) vals 0
  fun integer n = HOLogic.mk_number @{typ int} n
  fun bind name n = (((name, 0), @{typ int}), Thm.cterm_of context (integer n))
  val bindings = map2 bind ["a","b","c","x","y","z","p","q","r","v"] (us @ xs @ vals @ [total])
  val step = Thm.instantiate (TVars.empty, Vars.make bindings) @{thm height_row_sum}
  val partial = fold (fn fact => fn rule => Thm.implies_elim rule fact) products step
  val sumproof = Goal.prove context [] [] (Thm.term_of (Thm.cprem_of partial 1))
    (fn {context,...} => simp_tac context 1)
  val result = Thm.implies_elim partial sumproof
  val target = HOLogic.mk_Trueprop (HOLogic.mk_eq (row, integer total))
  val source = Goal.prove context [] [] target (fn {context,...} =>
    simp_tac (fold Simplifier.add_simp
      (f @ coeffs @ scales @ [result])
      (put_simpset HOL_basic_ss context)) 1)
  val _ = if null (Thm_Deps.all_oracles [result,source]) andalso not (Thm_Deps.has_skip_proof [result,source])
    then () else error "Untrusted transformed row"
 in snd (Local_Theory.note ((binding, []), [source]) lthy) end
end
\<close>

ML \<open>
  val checked = @{thms height_row_sum};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
