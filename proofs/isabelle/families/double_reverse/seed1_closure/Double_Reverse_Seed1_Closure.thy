theory Double_Reverse_Seed1_Closure
  imports Double_Reverse_Cut_Guards.Double_Reverse_Seed1_Entry
begin



lemma packed_guard_facts:
  assumes "a < 10" "b < 10" "d < 10" "t_pack a b d = t"
  shows "t < 1000" "t_d0 t = a" "t_d1 t = b" "t_d2 t = d"
    "t div 10 = 10*a+b" "t mod 100 = 10*b+d"
  using word_triple_unpack[OF assms(1-3)] by (simp_all only: assms(4))

lemma ng_unpack_step:
  assumes "t < 1000" "t_d0 t = a" "t_d1 t = b" "t_d2 t = d"
    "(2*a + (if c then 1 else 0)) mod 10 = x"
    "(2*b + t_carry a) mod 10 = y" "(2*d + t_carry b) mod 10 = z"
    "t_pack x y z = u"
  shows "t < 1000 \<and> ng_step c t = u"
  by (simp only: ng_step_def assms)

lemma gr_unpack_step:
  assumes "t < 1000" "t_d0 t = a" "t_d1 t = b" "t_d2 t = d"
    "(2*a + t_carry b) mod 10 = x" "(2*b + t_carry d) mod 10 = y"
    "(2*d + (if c then 1 else 0)) mod 10 = z"
    "t_pack x y z = u"
  shows "t < 1000 \<and> gr_step t c = u"
  by (simp only: gr_step_def assms)

lemma left_inlet_fact: "t_d0 p = a \<Longrightarrow> decimal_double_bit a = c \<Longrightarrow>
  decimal_double_bit (t_d0 p) = c" by simp
lemma right_inlet_fact: "t_d2 p = a \<Longrightarrow> decimal_double_bit a = c \<Longrightarrow>
  decimal_double_bit (t_d2 p) = c" by simp

lemma ng_packed_single:
  assumes "decimal_double_bit (t_d0 p) = c"
    "t < 1000 \<and> ng_step c t = u"
  shows "\<forall>x \<in> set [t]. x < 1000 \<and>
    (\<forall>y \<in> set [p]. y < 1000 \<longrightarrow> y mod 100 = x div 10 \<longrightarrow>
       ng_step (decimal_double_bit (t_d0 y)) x \<in> set [u])"
  using assms by simp

lemma gr_packed_single:
  assumes "decimal_double_bit (t_d2 p) = c"
    "t < 1000 \<and> gr_step t c = u"
  shows "\<forall>x \<in> set [t]. x < 1000 \<and>
    (\<forall>y \<in> set [p]. y < 1000 \<longrightarrow> y div 10 = x mod 100 \<longrightarrow>
       gr_step x (decimal_double_bit (t_d2 y)) \<in> set [u])"
  using assms by simp

lemma edge_member:
  "t < (1000::nat) \<and> x = (v::nat) \<Longrightarrow> v \<in> set us \<Longrightarrow> x \<in> set us" by simp

ML_file "guard_generation.ML"
ML_file "guard_rows.ML"
ML_file "guard_chain.ML"

local_setup \<open>fn lthy =>
  let
    val start = Time.now ()
    val (near, far, births, reads) =
      Guard_Generation.from_literal @{thm seed1_tick_2224_literal}
    val _ = writeln ("Guard startup " ^ Time.toString (Time.- (Time.now (),start)))
    fun histogram gs =
      let val buckets = flat gs
          val counts = fold (fn b => Inttab.map_default (length b, 0) (fn n => n+1)) buckets Inttab.empty
          val _ = writeln ("Buckets " ^ commas (map (fn (w,n) => string_of_int w ^ "=" ^ string_of_int n) (Inttab.dest counts)))
      in () end
    val _ = List.app histogram [near,far]
    val (chain, left, right) =
      Guard_Chain.prove (Local_Theory.target_of lthy) near far births reads
    val (_, l1) = Local_Theory.note ((@{binding cut109_chain}, []), [chain]) lthy
    val (_, l2) = Local_Theory.note ((@{binding cut109_near_closes}, []), [left]) l1
    val (_, l3) = Local_Theory.note ((@{binding cut109_far_closes}, []), [right]) l2
  in l3 end
\<close>

ML \<open>
  val checked = @{thms cut109_chain cut109_near_closes cut109_far_closes};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted cut guard closure";
\<close>
end
