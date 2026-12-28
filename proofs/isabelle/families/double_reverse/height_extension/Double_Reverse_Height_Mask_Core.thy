theory Double_Reverse_Height_Mask_Core
  imports Double_Reverse_Height_Split_Check.Double_Reverse_Height_Determinant
begin

fun height_mask_digits :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "height_mask_digits 0 v = 0"
| "height_mask_digits (Suc n) v = (if 5 \<le> v mod 10 then 1 else 0) + 10 * height_mask_digits n (v div 10)"

lemma mask_append:
  fixes x y z a b c :: nat
  assumes "a < 10" "x*10+a=y" "height_mask_digits n x=b"
    "c = (if a < 5 then 0 else 1)" "c+10*b=z" "Suc n=k"
  shows "height_mask_digits k y=z"
proof -
  have eq: "y div 10=x" "y mod 10=a"
    by (simp_all add: assms(2)[symmetric] assms(1))
  show ?thesis unfolding assms(6)[symmetric] height_mask_digits.simps eq assms(3)
    using assms(4,5) by auto
qed

lemma mask_initial: "height_mask_digits 0 x=0" by simp

lemma mask_truncate:
  assumes "height_mask_digits n v = b"
  shows "height_mask_digits n (v mod 10^n) = b"
proof -
  have "height_mask_digits n (v mod 10^n) = height_mask_digits n v" for v
  proof (induction n arbitrary: v)
    case 0 then show ?case by simp
  next
    case (Suc n)
    have split: "v mod (10*10^n) div 10 = (v div 10) mod 10^n"
      by (simp add: mod_mult2_eq)
    have unit: "v mod (10*10^n) mod 10 = v mod 10" by (rule mod_mod_cancel) simp
    show ?case by (simp only: height_mask_digits.simps power_Suc split unit Suc.IH)
  qed
  then show ?thesis using assms by simp
qed

lemma mask_split:
  "height_mask_digits (n+m) v = height_mask_digits n v +
    10^n * height_mask_digits m (v div 10^n)"
proof (induction n arbitrary: v)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (simp add: div_mult2_eq power_Suc algebra_simps)
qed

lemma mask_join:
  assumes "a < (1000000000::nat)" "x*1000000000+a=y"
    "height_mask_digits 9 a=c" "height_mask_digits n x=b"
    "c+b*1000000000=z" "9+n=k"
  shows "height_mask_digits k y=z"
proof -
  have p: "(10::nat)^9=1000000000" by simp
  have div: "y div 10^9=x" and rem: "y mod 10^9=a"
    by (simp_all add: p assms(2)[symmetric] assms(1))
  have low: "height_mask_digits 9 y=c"
    using mask_truncate[OF refl, of 9 y] rem assms(3) by metis
  show ?thesis by (simp only: assms(6)[symmetric] mask_split[of 9 n] low div[unfolded p] assms(4) p mult.commute[of 1000000000 b] assms(5))
qed

ML \<open>
structure Height_Mask_Check =
struct
fun check_issued ctxt zdef start stop prior =
 let
  fun literal th = #2 (HOLogic.dest_number (#2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of th)))))
  fun num n = HOLogic.mk_number @{typ nat} n
  fun bind (name,n) = (((name,0),@{typ nat}), Thm.cterm_of ctxt (num n))
  fun prove t = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of t 1)) (fn {context,...} => simp_tac context 1)
  fun solve t = Thm.implies_elim t (prove t)
  fun bits 0 _ = 0
    | bits k x = (if x mod 10 >= 5 then 1 else 0) + 10 * bits (k-1) (x div 10)
  fun digit 0 _ = @{thm mask_initial[of 0]}
    | digit k v =
      let
        val (x,a) = IntInf.divMod(v,10)
        val c = if a < 5 then 0 else 1
        val b = bits (k-1) x
        val r = Thm.instantiate (TVars.empty,Vars.make (map bind
          [("a",a),("x",x),("y",v),("n",k-1),("b",b),("c",c),("z",c+10*b),("k",k)])) @{thm mask_append}
        val hi = digit (k-1) x
      in funpow 3 solve (Thm.implies_elim (solve (solve r)) hi) end
  fun loop k v =
    if k = start then
      (case prior of
         NONE => (0,Thm.instantiate (TVars.empty,Vars.make [bind ("x",v)]) @{thm mask_initial})
       | SOME th => (literal th,th))
    else
      let
        val base = 1000000000
        val (x,a) = IntInf.divMod (v,base)
        val (b,high) = loop (k-9) x
        val c = bits 9 a
        val z = c+base*b
        val r = Thm.instantiate (TVars.empty,Vars.make (map bind
          [("a",a),("x",x),("y",v),("n",k-9),("b",b),("c",c),("z",z),("k",k)])) @{thm mask_join}
        val pending = solve (solve r)
        val low = digit 9 a
        val joined = Thm.implies_elim (Thm.implies_elim pending low) high
      in (z,solve (solve joined)) end
  val (_,th) = loop stop (literal zdef div IntInf.pow (10,999-stop))
 in if stop = 999 then @{thm mask_truncate} OF [th] else th end

fun publish_issued kdef zdef source term name lthy =
 let
  val ctxt = Local_Theory.target_of lthy
  val ss = fold Simplifier.add_simp [kdef,zdef,source,@{thm of_nat_numeral}]
    (put_simpset HOL_basic_ss ctxt)
  val result = Simplifier.rewrite ss (Thm.cterm_of ctxt term)
  val _ = HOLogic.dest_number (Thm.term_of (Thm.rhs_of result))
  val fact = result RS @{thm meta_eq_to_obj_eq}
  val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
    then () else error "Untrusted source-issued height mask"
 in snd (Local_Theory.note ((name, []), [fact]) lthy) end

fun check ctxt zdef kdef start stop prior =
 let
  fun literal th = #2 (HOLogic.dest_number (#2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of th)))))
  val th = check_issued ctxt zdef start stop prior
  val _ = if literal th = literal kdef div IntInf.pow (10,999-stop)
    then () else error "Unexpected decimal mask"
 in th end
end
\<close>

ML \<open>
  val checked = @{thms mask_append mask_initial mask_truncate mask_split mask_join};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
