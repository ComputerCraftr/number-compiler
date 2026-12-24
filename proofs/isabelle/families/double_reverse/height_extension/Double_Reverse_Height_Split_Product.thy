theory Double_Reverse_Height_Split_Product
  imports Double_Reverse_Height_Split_Check.Double_Reverse_Height_Bound
begin

text \<open>Small-product leaves and checked recursive reconstruction for the
concrete height witnesses. The signed checker below uses this reconstruction for each product.\<close>

lemma height_product_split:
  fixes a b c d base p q s mid x y z :: nat
  assumes "a*c=p" "b*d=q" "(a+b)*(c+d)=s"
    "p+q+mid=s" "a+base*b=x" "c+base*d=y" "p+base*(mid+base*q)=z"
  shows "x*y=z"
proof -
  have cross: "mid=a*d+b*c"
    using assms(1-4) by (simp add: algebra_simps)
  show ?thesis unfolding assms(5)[symmetric] assms(6)[symmetric] assms(7)[symmetric] cross assms(1)[symmetric] assms(2)[symmetric] by (simp add: algebra_simps)
qed

ML \<open>
structure Height_Split_Product =
struct
  (* The table is local to the proof invocation and never carries authority
     across sessions. Each stored entry is an Isabelle theorem. *)
  type table = thm Inttab.table Inttab.table Unsynchronized.ref
  fun empty () : table = Unsynchronized.ref Inttab.empty
  fun remember (table : table) a b theorem =
    table := Inttab.map_default (a, Inttab.empty) (Inttab.update (b, theorem)) (!table)
  fun lookup (table : table) a b = Option.mapPartial (fn row => Inttab.lookup row b) (Inttab.lookup (!table) a)
  fun apply_split rule low high = Thm.implies_elim (Thm.implies_elim rule low) high
  val leaves = Unsynchronized.ref 0
  val splits = Unsynchronized.ref 0
  val swaps = Unsynchronized.ref 0
  fun prove ctxt (table : table) a b =
    (case lookup table a b of
      SOME theorem => theorem
    | NONE =>
      let
        val radix = 65536 : IntInf.int
        fun numeral n = HOLogic.mk_number @{typ nat} n
        fun leaf () =
          let
            val _ = leaves := !leaves + 1
            val proposition = HOLogic.mk_Trueprop
              (HOLogic.mk_eq (HOLogic.mk_binop @{const_name times} (numeral a, numeral b),
                numeral (a*b)))
          in Goal.prove ctxt [] [] proposition (fn {context, ...} => simp_tac context 1) end
        val theorem =
          if a <= 1 orelse b <= 1 orelse (a < radix andalso b < radix) then leaf ()
          else if a > b then
            let
              val _ = swaps := !swaps + 1
              val exchanged = prove ctxt table b a
              val conversion = Conv.arg_conv
                (Conv.arg1_conv (Conv.rewr_conv (mk_meta_eq @{thm mult.commute})))
            in Conv.fconv_rule conversion exchanged end
          else
            let
              val _ = splits := !splits + 1
              val base = IntInf.pow (2, (IntInf.log2 b + 2) div 2)
              val (u,x) = IntInf.divMod (a, base)
              val (v,y) = IntInf.divMod (b, base)
              val low = prove ctxt table x y
              val high = prove ctxt table u v
              val sum = prove ctxt table (x+u) (y+v)
              fun bind name value = (((name, 0), @{typ nat}), Thm.cterm_of ctxt (numeral value))
              val split = Thm.instantiate (TVars.empty, Vars.make
                [bind "a" x, bind "b" u, bind "c" y, bind "d" v, bind "base" base,
                 bind "p" (x*y), bind "q" (u*v), bind "s" ((x+u)*(y+v)),
                 bind "mid" (x*v+u*y), bind "x" a, bind "y" b, bind "z" (a*b)])
                @{thm height_product_split}
              val partial = apply_split split low high
              val norm_inputs = Conv.arg_conv (Conv.arg1_conv (Conv.binop_conv (Simplifier.rewrite ctxt)))
              val normalized = Conv.fconv_rule (Conv.implies_conv norm_inputs Conv.all_conv) partial
              fun solve th = Thm.implies_elim th
                (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
                   (fn {context,...} => simp_tac context 1))
            in funpow 4 solve (Thm.implies_elim normalized sum) end
        val _ = remember table a b theorem
      in theorem end)

end

\<close>

lemma height_nat_int_product:
  fixes a b c :: nat
  assumes "a*b=c"
  shows "(int a)*(int b)=int c"
  by (simp only: assms[symmetric] of_nat_mult)

lemma signed_minor:
  fixes a b c d x y z :: int
  assumes "a*b=x" "c*d=y" "x-y=z"
  shows "a*b-c*d=z"
  by (simp only: assms)

lemma height_det_assembly:
  fixes a b c d e f g h i m0 m1 m2 p q r v :: int
  assumes "e*i-f*h=m0" "d*i-f*g=m1" "d*h-e*g=m2"
    "a*m0=p" "b*m1=q" "c*m2=r" "p-q+r=v"
  shows "a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)=v"
  by (simp only: assms)

ML \<open>
structure Height_Determinant =
struct
fun product context table a b =
  let
    val aa = IntInf.abs a and bb = IntInf.abs b;
    val natproof = Height_Split_Product.prove context table aa bb;
    fun nat n = HOLogic.mk_number @{typ nat} n;
    fun bind name n = (((name, 0), @{typ nat}), Thm.cterm_of context (nat n));
    val lift = Thm.instantiate (TVars.empty, Vars.make
      [bind "a" aa, bind "b" bb, bind "c" (aa*bb)]) @{thm height_nat_int_product};
    val unsigned = Thm.implies_elim lift natproof;
    val intproof = Simplifier.full_simplify
      (fold Simplifier.add_simp @{thms of_nat_numeral of_nat_0 of_nat_1} (put_simpset HOL_basic_ss context)) unsigned;
    fun integer n = HOLogic.mk_number @{typ int} n;
    val target = HOLogic.mk_Trueprop (HOLogic.mk_eq
      (HOLogic.mk_binop @{const_name times} (integer a, integer b), integer (a*b)));
  in Goal.prove context [] [] target
    (fn {context, ...} => simp_tac (fold Simplifier.add_simp (intproof :: @{thms mult_minus_left mult_minus_right minus_minus}) (put_simpset HOL_basic_ss context)) 1) end;
fun certify context defs =
 let
val table = Height_Split_Product.empty ();
val started = Time.now ();
fun rhs theorem = Thm.prop_of theorem |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> #2;
fun number (Const (@{const_name uminus}, _) $ term) = ~ (#2 (HOLogic.dest_number term))
  | number term = #2 (HOLogic.dest_number term);
val u = map (map (number o rhs)) defs;
fun at row col = List.nth (List.nth (u, row), col);
val product = product context table;
fun minor (a,b,c,d) =
  let
    val p = product a b and q = product c d;
    fun integer n = HOLogic.mk_number @{typ int} n;
    fun bind name n = (((name, 0), @{typ int}), Thm.cterm_of context (integer n));
    val rule = Thm.instantiate (TVars.empty, Vars.make
      [bind "a" a,bind "b" b,bind "c" c,bind "d" d,
       bind "x" (a*b),bind "y" (c*d),bind "z" (a*b-c*d)]) @{thm signed_minor};
    val pending = Thm.implies_elim (Thm.implies_elim rule p) q;
    val result = Thm.implies_elim pending
      (Goal.prove context [] [] (Thm.term_of (Thm.cprem_of pending 1))
        (fn {context,...} => simp_tac context 1));
    val _ = writeln ("signed minor at " ^ Time.toString (Time.- (Time.now (), started)));
  in result end;
val minor0 = minor (at 1 1, at 2 2, at 1 2, at 2 1);
val minor1 = minor (at 1 0, at 2 2, at 1 2, at 2 0);
val minor2 = minor (at 1 0, at 2 1, at 1 1, at 2 0);
val m0 = number (rhs minor0);
val m1 = number (rhs minor1);
val m2 = number (rhs minor2);
val a = at 0 0 and b = at 0 1 and c = at 0 2;
val p = a*m0 and q = b*m1 and r = c*m2;
val _ = if p-q+r = 1 orelse p-q+r = ~1 then () else error "witness determinant is not a unit";
val outer0 = product a m0;
val outer1 = product b m1;
val outer2 = product c m2;
fun integer n = HOLogic.mk_number @{typ int} n;
fun bind name n = (((name, 0), @{typ int}), Thm.cterm_of context (integer n));
val assembly = Thm.instantiate (TVars.empty, Vars.make
  [bind "a" a, bind "b" b, bind "c" c,
   bind "d" (at 1 0), bind "e" (at 1 1), bind "f" (at 1 2),
   bind "g" (at 2 0), bind "h" (at 2 1), bind "i" (at 2 2),
   bind "m0" m0, bind "m1" m1, bind "m2" m2,
   bind "p" p, bind "q" q, bind "r" r, bind "v" (p-q+r)]) @{thm height_det_assembly};
val partial = fold (fn fact => fn rule => Thm.implies_elim rule fact)
  [minor0, minor1, minor2, outer0, outer1, outer2] assembly;
val sumproof = Goal.prove context [] [] (Thm.term_of (Thm.cprem_of partial 1))
  (fn {context, ...} => simp_tac context 1);
val determinant = Thm.implies_elim partial sumproof;
val _ = if null (Thm_Deps.all_oracles [determinant]) andalso
  not (Thm_Deps.has_skip_proof [determinant]) then ()
  else error "Untrusted witness determinant";
 in determinant end
end
\<close>

ML \<open>
  val checked = @{thms height_product_split height_nat_int_product signed_minor height_det_assembly};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
