theory Mahler_CF_Modular_Temporal
  imports Mahler_CF_Low_Period Mahler_CF_Reciprocal_Native_Head
begin

fun cf_int_matrix_mod :: "int \<Rightarrow> int ordered_matrix2 \<Rightarrow> int ordered_matrix2" where
  "cf_int_matrix_mod m (Ordered_Matrix2 a b c d) =
    Ordered_Matrix2 (a mod m) (b mod m) (c mod m) (d mod m)"

lemma cf_int_matrix_mod_product:
  "cf_int_matrix_mod m (ordered_matrix2_multiply A B) =
    cf_int_matrix_mod m (ordered_matrix2_multiply (cf_int_matrix_mod m A) (cf_int_matrix_mod m B))"
  by (cases A; cases B)
    (simp only: cf_int_matrix_mod.simps ordered_matrix2_multiply.simps
      ordered_matrix2.inject; intro conjI; rule mod_add_cong;
      rule mod_mult_eq[symmetric])

lemma cf_int_matrix_mod_idem:
  "cf_int_matrix_mod m (cf_int_matrix_mod m A) = cf_int_matrix_mod m A"
  by (cases A) simp

lemma cf_int_matrix_mod_power_cong:
  assumes "cf_int_matrix_mod m A = cf_int_matrix_mod m B"
  shows "cf_int_matrix_mod m (ordered_matrix2_power A n) =
    cf_int_matrix_mod m (ordered_matrix2_power B n)"
proof (induction n)
  case 0
  show ?case by simp
next
  case (Suc n)
  have "cf_int_matrix_mod m (ordered_matrix2_multiply
      (ordered_matrix2_power A n) A) =
    cf_int_matrix_mod m (ordered_matrix2_multiply
      (cf_int_matrix_mod m (ordered_matrix2_power A n)) (cf_int_matrix_mod m A))"
    by (rule cf_int_matrix_mod_product)
  also have "... = cf_int_matrix_mod m (ordered_matrix2_multiply
      (cf_int_matrix_mod m (ordered_matrix2_power B n)) (cf_int_matrix_mod m B))"
    using Suc.IH assms by simp
  also have "... = cf_int_matrix_mod m (ordered_matrix2_multiply
      (ordered_matrix2_power B n) B)"
    by (rule cf_int_matrix_mod_product[symmetric])
  finally show ?case by simp
qed

lemma cf_matrix_power_add:
  "ordered_matrix2_power A (j+k) =
    ordered_matrix2_multiply (ordered_matrix2_power A j) (ordered_matrix2_power A k)"
  by (induction k) (simp_all add: ordered_matrix2_multiply_associative)

lemma cf_matrix_power_mult:
  "ordered_matrix2_power A (j*k) = ordered_matrix2_power (ordered_matrix2_power A j) k"
proof (induction k)
  case 0
  show ?case by simp
next
  case (Suc k)
  have split: "j*Suc k = j*k+j" by simp
  show ?case by (simp only: split cf_matrix_power_add Suc.IH ordered_matrix2_power.simps(2))
qed

fun cf_trace :: "int ordered_matrix2 \<Rightarrow> int" where
  "cf_trace (Ordered_Matrix2 a b c d) = a+d"

fun cf_neg_det :: "int ordered_matrix2 \<Rightarrow> int" where
  "cf_neg_det (Ordered_Matrix2 a b c d) = b*c-a*d"

fun cf_linear :: "int \<Rightarrow> int \<Rightarrow> int ordered_matrix2 \<Rightarrow> int ordered_matrix2" where
  "cf_linear x y (Ordered_Matrix2 a b c d) = Ordered_Matrix2 (x*a+y) (x*b) (x*c) (x*d+y)"

lemma cf_linear_step:
  "ordered_matrix2_multiply (cf_linear x y A) A =
    cf_linear (x * cf_trace A + y) (x * cf_neg_det A) A"
proof (cases A)
  case (Ordered_Matrix2 a b c d)
  have aa: "(x*a+y)*a + (x*b)*c = (x*(a+d)+y)*a + x*(b*c-a*d)" by algebra
  have bb: "(x*a+y)*b + (x*b)*d = (x*(a+d)+y)*b" by algebra
  have cc: "(x*c)*a + (x*d+y)*c = (x*(a+d)+y)*c" by algebra
  have dd: "(x*c)*b + (x*d+y)*d = (x*(a+d)+y)*d + x*(b*c-a*d)" by algebra
  show ?thesis by (simp only: Ordered_Matrix2 cf_linear.simps ordered_matrix2_multiply.simps
    cf_trace.simps cf_neg_det.simps aa bb cc dd)
qed

lemma cf_linear_mod_cong:
  assumes "x mod m = u mod m" "y mod m = v mod m"
  shows "cf_int_matrix_mod m (cf_linear x y A) = cf_int_matrix_mod m (cf_linear u v A)"
proof -
  have mul: "(x*z) mod m = (u*z) mod m" for z
    by (rule mod_mult_cong[OF assms(1) refl])
  have add: "(x*z+y) mod m = (u*z+v) mod m" for z
    by (rule mod_add_cong[OF mul assms(2)])
  show ?thesis by (cases A) (simp only: cf_linear.simps cf_int_matrix_mod.simps mul add)
qed

fun cf_mod5_coeffs :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int \<times> int" where
  "cf_mod5_coeffs t d 0 = (0,1)"
| "cf_mod5_coeffs t d (Suc n) = (case cf_mod5_coeffs t d n of (x,y) \<Rightarrow>
    ((x*t+y) mod 5,(x*d) mod 5))"

lemma cf_mod5_coeffs_exact:
  fixes A :: "int ordered_matrix2"
  defines "p \<equiv> \<lambda>n. cf_mod5_coeffs (cf_trace A mod 5) (cf_neg_det A mod 5) n"
  shows "cf_int_matrix_mod 5 (ordered_matrix2_power A n) =
    cf_int_matrix_mod 5 (cf_linear (fst (p n)) (snd (p n)) A)"
proof (induction n)
  case 0
  show ?case by (cases A) (simp add: p_def ordered_matrix2_identity_def)
next
  case (Suc n)
  let ?x = "fst (p n)"
  let ?y = "snd (p n)"
  have x: "(?x*cf_trace A+?y) mod 5 = fst (p (Suc n)) mod 5"
    unfolding p_def
    by (cases "cf_mod5_coeffs (cf_trace A mod 5) (cf_neg_det A mod 5) n")
      (simp; rule mod_add_cong; simp add: mod_mult_right_eq)
  have y: "(?x*cf_neg_det A) mod 5 = snd (p (Suc n)) mod 5"
    unfolding p_def
    by (cases "cf_mod5_coeffs (cf_trace A mod 5) (cf_neg_det A mod 5) n")
      (simp add: mod_mult_right_eq)
  have "cf_int_matrix_mod 5 (ordered_matrix2_multiply (ordered_matrix2_power A n) A) =
      cf_int_matrix_mod 5 (ordered_matrix2_multiply (cf_linear ?x ?y A) A)"
    using cf_int_matrix_mod_product[of 5 "ordered_matrix2_power A n" A]
      cf_int_matrix_mod_product[of 5 "cf_linear ?x ?y A" A] Suc.IH by simp
  also have "... = cf_int_matrix_mod 5 (cf_linear (?x*cf_trace A+?y) (?x*cf_neg_det A) A)"
    by (simp only: cf_linear_step)
  also have "... = cf_int_matrix_mod 5 (cf_linear (fst (p (Suc n))) (snd (p (Suc n))) A)"
    by (rule cf_linear_mod_cong[OF x y])
  finally show ?case by simp
qed
lemma cf_mod5_coeffs_step:
  assumes "cf_mod5_coeffs t d n = (a,b)"
  shows "cf_mod5_coeffs t d (n+1) = ((a*t+b) mod 5,(a*d) mod 5)"
proof -
  have step: "n+1=Suc n" by simp
  show ?thesis by (simp only: step cf_mod5_coeffs.simps(2) assms case_prod_conv)
qed

text \<open>The trace and negative determinant select ten two-coefficient
recurrences. Derive the sixty-step results by repeated kernel inference of
the coefficient equations, reducing the closed arithmetic at each step.\<close>

local_setup \<open>
  fn lthy =>
    let
      val arithmetic = Simplifier.del_simp @{thm cf_mod5_coeffs.simps(2)} lthy
      val numerals = put_simpset HOL_basic_ss lthy
        |> fold Simplifier.add_simp @{thms One_nat_def[symmetric] Suc_1
            Suc_numeral add_One inc.simps}
      fun order trace delta =
        let
          val initial = Syntax.read_prop lthy
            ("cf_mod5_coeffs " ^ string_of_int trace ^ " " ^ string_of_int delta ^ " 0 = (0,1)")
          val base = Goal.prove lthy [] [] initial (fn {context, ...} =>
            simp_tac context 1)
          fun step _ prior =
            Simplifier.full_simplify arithmetic (@{thm cf_mod5_coeffs_step} OF [prior])
        in Simplifier.full_simplify numerals (fold step (1 upto 60) base) end
      val facts = maps (fn trace => [order trace 1, order trace 4]) (0 upto 4)
    in #2 (Local_Theory.note ((Binding.name "cf_mod5_certified_orders", []), facts) lthy) end
\<close>

lemma cf_mod5_trace_table:
  "List.list_all (\<lambda>t. cf_mod5_coeffs t 1 60 = (0,1)
    \<and> cf_mod5_coeffs t 4 60 = (0,1)) [0,1,2,3,4]"
  by (simp add: cf_mod5_certified_orders del: cf_mod5_coeffs.simps(2))

lemma cf_matrix_mod5_order:
  fixes a b c d :: int
  assumes det: "a*d-b*c = 1 \<or> a*d-b*c = -1"
  shows "cf_int_matrix_mod 5 (ordered_matrix2_power (Ordered_Matrix2 a b c d) 60)
    = ordered_matrix2_identity"
proof -
  let ?A = "Ordered_Matrix2 a b c d"
  let ?t = "cf_trace ?A mod 5"
  let ?d = "cf_neg_det ?A mod 5"
  have t: "(a+d) mod 5 \<in> set [0,1,2,3,4]"
    using pos_mod_sign[of 5 "a+d"] pos_mod_bound[of 5 "a+d"] by (simp; arith)
  have revdet: "b*c-a*d=-1 \<or> b*c-a*d=1" using det by linarith
  have allowed: "?d=4 \<or> ?d=1" using revdet by auto
  have member: "?t \<in> set [0,1,2,3,4]" using t by simp
  have known: "cf_mod5_coeffs ?t 1 60 = (0,1) \<and> cf_mod5_coeffs ?t 4 60 = (0,1)"
    by (rule bspec[OF cf_mod5_trace_table[unfolded list_all_iff] member])
  have pair: "cf_mod5_coeffs ?t ?d 60 = (0,1)"
    using known allowed by (elim disjE) simp_all
  have reduced: "cf_int_matrix_mod 5 (ordered_matrix2_power ?A 60) =
    cf_int_matrix_mod 5 (cf_linear
      (fst (cf_mod5_coeffs ?t ?d 60)) (snd (cf_mod5_coeffs ?t ?d 60)) ?A)"
    by (rule cf_mod5_coeffs_exact)
  show ?thesis
    by (simp only: reduced pair fst_conv snd_conv cf_linear.simps;
      simp add: ordered_matrix2_identity_def)
qed

fun cf_unit_jet :: "int \<Rightarrow> int ordered_matrix2 \<Rightarrow> int ordered_matrix2" where
  "cf_unit_jet k (Ordered_Matrix2 a b c d) =
    Ordered_Matrix2 (1+5*k*a) (5*k*b) (5*k*c) (1+5*k*d)"

lemma cf_unit_jet_product:
  "cf_int_matrix_mod 25 (ordered_matrix2_multiply (cf_unit_jet r A) (cf_unit_jet s A)) =
    cf_int_matrix_mod 25 (cf_unit_jet (r+s) A)"
proof (cases A)
  case (Ordered_Matrix2 a b c d)
  have aa: "(1+5*r*a)*(1+5*s*a)+(5*r*b)*(5*s*c) =
      1+5*(r+s)*a + 25*(r*s*(a*a+b*c))" by algebra
  have bb: "(1+5*r*a)*(5*s*b)+(5*r*b)*(1+5*s*d) =
      5*(r+s)*b + 25*(r*s*(a*b+b*d))" by algebra
  have cc: "(5*r*c)*(1+5*s*a)+(1+5*r*d)*(5*s*c) =
      5*(r+s)*c + 25*(r*s*(c*a+d*c))" by algebra
  have dd: "(5*r*c)*(5*s*b)+(1+5*r*d)*(1+5*s*d) =
      1+5*(r+s)*d + 25*(r*s*(c*b+d*d))" by algebra
  show ?thesis
    by (simp only: Ordered_Matrix2 cf_unit_jet.simps ordered_matrix2_multiply.simps
      cf_int_matrix_mod.simps aa bb cc dd mod_mult_self2)
qed

fun cf_matrix_add :: "int ordered_matrix2 \<Rightarrow> int ordered_matrix2 \<Rightarrow> int ordered_matrix2" where
  "cf_matrix_add (Ordered_Matrix2 a b c d) (Ordered_Matrix2 e f g h) =
    Ordered_Matrix2 (a+e) (b+f) (c+g) (d+h)"

lemma cf_modular_product_cong:
  assumes "cf_int_matrix_mod m A = cf_int_matrix_mod m C"
    and "cf_int_matrix_mod m B = cf_int_matrix_mod m D"
  shows "cf_int_matrix_mod m (ordered_matrix2_multiply A B) =
    cf_int_matrix_mod m (ordered_matrix2_multiply C D)"
  using assms by (metis cf_int_matrix_mod_product)

lemma cf_scaled_entry_mod25:
  fixes a x y :: int
  assumes "x mod 5 = y mod 5"
  shows "(a + 5*x) mod 25 = (a + 5*y) mod 25"
proof -
  have "(5*x) mod 25 = (5*y) mod 25"
    using assms mod_mult_mult1[of "5::int" x 5] mod_mult_mult1[of "5::int" y 5] by simp
  then show ?thesis by (rule mod_add_cong[OF refl])
qed

lemma cf_scaled_matrix_mod25:
  assumes "cf_int_matrix_mod 5 X = cf_int_matrix_mod 5 Y"
  shows "cf_int_matrix_mod 25 (cf_matrix_add A (cf_linear 5 0 X)) =
    cf_int_matrix_mod 25 (cf_matrix_add A (cf_linear 5 0 Y))"
  using assms by (cases A; cases X; cases Y)
    (auto intro: cf_scaled_entry_mod25)

lemma cf_context_jet_intertwine:
  assumes "cf_int_matrix_mod 5 (ordered_matrix2_multiply A F) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply G A)"
  shows "cf_int_matrix_mod 25 (ordered_matrix2_multiply A (cf_unit_jet 1 F)) =
    cf_int_matrix_mod 25 (ordered_matrix2_multiply (cf_unit_jet 1 G) A)"
proof -
  have left: "ordered_matrix2_multiply A (cf_unit_jet 1 F) =
      cf_matrix_add A (cf_linear 5 0 (ordered_matrix2_multiply A F))"
    by (cases A; cases F) (simp add: algebra_simps)
  have right: "ordered_matrix2_multiply (cf_unit_jet 1 G) A =
      cf_matrix_add A (cf_linear 5 0 (ordered_matrix2_multiply G A))"
    by (cases A; cases G) (simp add: algebra_simps)
  show ?thesis unfolding left right by (rule cf_scaled_matrix_mod25[OF assms])
qed

lemma cf_mod25_context_jets:
  "cf_int_matrix_mod 25 (ordered_matrix2_multiply (cf_unit_jet 1 E) (cf_unit_jet 1 G)) =
    cf_int_matrix_mod 25 (cf_unit_jet 1 (cf_matrix_add E G))"
proof (cases E; cases G)
  fix a b c d e f g h :: int
  assume E: "E = Ordered_Matrix2 a b c d" and G: "G = Ordered_Matrix2 e f g h"
  have aa: "(1+5*a)*(1+5*e)+(5*b)*(5*g) = 1+5*(a+e)+25*(a*e+b*g)" by algebra
  have bb: "(1+5*a)*(5*f)+(5*b)*(1+5*h) = 5*(b+f)+25*(a*f+b*h)" by algebra
  have cc: "(5*c)*(1+5*e)+(1+5*d)*(5*g) = 5*(c+g)+25*(c*e+d*g)" by algebra
  have dd: "(5*c)*(5*f)+(1+5*d)*(1+5*h) = 1+5*(d+h)+25*(c*f+d*h)" by algebra
  show ?thesis
    by (simp only: E G cf_int_matrix_mod.simps cf_unit_jet.simps cf_matrix_add.simps
        ordered_matrix2_multiply.simps mult_1_right aa bb cc dd mod_mult_self2)
qed

theorem cf_receiving_context_join_mod25:
  assumes "cf_int_matrix_mod 5 (ordered_matrix2_multiply A F) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply G A)"
  defines "M \<equiv> ordered_matrix2_multiply :: int ordered_matrix2 \<Rightarrow> _"
  shows "cf_int_matrix_mod 25 (M (M (cf_unit_jet 1 E) A) (M (cf_unit_jet 1 F) B)) =
    cf_int_matrix_mod 25 (M (cf_unit_jet 1 (cf_matrix_add E G)) (M A B))"
proof -
  let ?R = "cf_int_matrix_mod 25"
  have "?R (M (M (cf_unit_jet 1 E) A) (M (cf_unit_jet 1 F) B)) =
    ?R (M (cf_unit_jet 1 E) (M (M A (cf_unit_jet 1 F)) B))"
    by (simp add: M_def ordered_matrix2_multiply_associative)
  also have "... = ?R (M (cf_unit_jet 1 E) (M (M (cf_unit_jet 1 G) A) B))"
    unfolding M_def by (intro cf_modular_product_cong[OF refl]
      cf_modular_product_cong[OF _ refl] cf_context_jet_intertwine[OF assms(1)])
  also have "... = ?R (M (M (cf_unit_jet 1 E) (cf_unit_jet 1 G)) (M A B))"
    by (simp add: M_def ordered_matrix2_multiply_associative)
  also have "... = ?R (M (cf_unit_jet 1 (cf_matrix_add E G)) (M A B))"
    unfolding M_def by (rule cf_modular_product_cong[OF cf_mod25_context_jets refl])
  finally show ?thesis .
qed

lemma cf_unit_jet_power:
  "cf_int_matrix_mod 25 (ordered_matrix2_power (cf_unit_jet 1 A) n) =
    cf_int_matrix_mod 25 (cf_unit_jet (int n) A)"
proof (induction n)
  case 0
  show ?case by (cases A) (simp add: ordered_matrix2_identity_def)
next
  case (Suc n)
  have "cf_int_matrix_mod 25 (ordered_matrix2_multiply
      (ordered_matrix2_power (cf_unit_jet 1 A) n) (cf_unit_jet 1 A)) =
    cf_int_matrix_mod 25 (ordered_matrix2_multiply
      (cf_int_matrix_mod 25 (ordered_matrix2_power (cf_unit_jet 1 A) n))
      (cf_int_matrix_mod 25 (cf_unit_jet 1 A)))"
    by (rule cf_int_matrix_mod_product)
  also have "... =
    cf_int_matrix_mod 25 (ordered_matrix2_multiply
      (cf_int_matrix_mod 25 (cf_unit_jet (int n) A))
      (cf_int_matrix_mod 25 (cf_unit_jet 1 A)))"
    by (simp only: Suc.IH)
  also have "... =
    cf_int_matrix_mod 25 (ordered_matrix2_multiply (cf_unit_jet (int n) A) (cf_unit_jet 1 A))"
    by (rule cf_int_matrix_mod_product[symmetric])
  also have "... = cf_int_matrix_mod 25 (cf_unit_jet (int n+1) A)"
    by (rule cf_unit_jet_product)
  finally show ?case by (simp add: add.commute)
qed

lemma cf_matrix_mod5_kernel:
  assumes "cf_int_matrix_mod 5 A = ordered_matrix2_identity"
  shows "cf_int_matrix_mod 25 (ordered_matrix2_power A 5) = ordered_matrix2_identity"
proof (cases A)
  case (Ordered_Matrix2 a b c d)
  have residues: "a mod 5=1" "b mod 5=0" "c mod 5=0" "d mod 5=1"
    using assms by (simp_all add: Ordered_Matrix2 ordered_matrix2_identity_def)
  have parts: "a=1+5*(a div 5)" "b=5*(b div 5)" "c=5*(c div 5)" "d=1+5*(d div 5)"
    using div_mult_mod_eq[of a 5] div_mult_mod_eq[of b 5]
      div_mult_mod_eq[of c 5] div_mult_mod_eq[of d 5] residues by linarith+
  let ?B = "Ordered_Matrix2 (a div 5) (b div 5) (c div 5) (d div 5)"
  have exact: "A = cf_unit_jet 1 ?B"
    using parts by (simp add: Ordered_Matrix2)
  have result:
    "cf_int_matrix_mod 25 (cf_unit_jet 5 ?B) = ordered_matrix2_identity"
    by (simp add: ordered_matrix2_identity_def mult.assoc)
  show ?thesis using cf_unit_jet_power[of ?B 5] result
    by (simp only: exact of_nat_numeral)
qed

lemma cf_matrix_mod25_order:
  fixes a b c d :: int
  assumes "a*d-b*c=1 \<or> a*d-b*c = -1"
  shows "cf_int_matrix_mod 25 (ordered_matrix2_power (Ordered_Matrix2 a b c d) 300)
    = ordered_matrix2_identity"
proof -
  let ?A = "Ordered_Matrix2 a b c d"
  have "cf_int_matrix_mod 25 (ordered_matrix2_power (ordered_matrix2_power ?A 60) 5) =
        ordered_matrix2_identity"
    by (rule cf_matrix_mod5_kernel, rule cf_matrix_mod5_order[OF assms])
  then show ?thesis using cf_matrix_power_mult[of ?A 60 5] by simp
qed

text \<open>The fixed cut is a zero-filled decimal coordinate of the independent
power-of-five source. Its stable phase does not license a growing-width
band, a different source, or a physical Antihydra action.\<close>

definition mahler_cf_temporal_row :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "mahler_cf_temporal_row c w n =
    take w (mahler_cf_decimal_digits c (5^n mod 10^c))"

definition mahler_cf_temporal_word :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "mahler_cf_temporal_word c w n h =
    concat (map (mahler_cf_temporal_row c w) [n..<n+h])"

lemma mahler_cf_temporal_word_append:
  "mahler_cf_temporal_word c w n (r+s) =
   mahler_cf_temporal_word c w n r @ mahler_cf_temporal_word c w (n+r) s"
proof -
  have bounds: "n \<le> n+r" by simp
  have ranges: "[n..<n+r+s] = [n..<n+r] @ [n+r..<n+r+s]"
    by (rule upt_add_eq_append[OF bounds])
  show ?thesis
    by (simp only: mahler_cf_temporal_word_def add.assoc[symmetric]
      ranges map_append concat_append)
qed

lemma mahler_cf_temporal_row_period:
  assumes "4 \<le> c" "c \<le> n"
  shows "mahler_cf_temporal_row c w (n+2^(c-2)) = mahler_cf_temporal_row c w n"
proof -
  have n: "c + (n-c) = n" using assms by simp
  have pos: "0 < c" using assms by simp
  have period: "dyadic_unit_phase_period 5 c = 2^(c-2)"
    using assms by (simp add: dyadic_unit_phase_period_def)
  have residue: "(5::nat)^(n+2^(c-2)) mod 10^c = 5^n mod 10^c"
    using mahler_cf_settled_low_return[OF pos, of "n-c"]
    by (simp only: n period)
  show ?thesis by (simp only: mahler_cf_temporal_row_def residue)
qed

lemma mahler_cf_temporal_word_period:
  assumes "4 \<le> c" "c \<le> n"
  shows "mahler_cf_temporal_word c w (n+2^(c-2)) h = mahler_cf_temporal_word c w n h"
proof -
  let ?P = "(2::nat)^(c-2)"
  let ?row = "mahler_cf_temporal_row c w"
  have rows: "map ?row [n+?P..<n+?P+h] = map ?row [n..<n+h]"
  proof (rule nth_equalityI)
    show "length (map ?row [n+?P..<n+?P+h]) = length (map ?row [n..<n+h])"
      by simp
    fix i
    assume "i < length (map ?row [n+?P..<n+?P+h])"
    then have i: "i < h" by simp
    have admitted: "c \<le> n+i" using assms by arith
    show "(map ?row [n+?P..<n+?P+h])!i = (map ?row [n..<n+h])!i"
      using mahler_cf_temporal_row_period[OF assms(1) admitted, of w] i
      by (simp add: nth_map_upt add_ac)
  qed
  show ?thesis by (simp only: mahler_cf_temporal_word_def rows)
qed

lemma mahler_cf_temporal_word_period_multiple:
  assumes "4 \<le> c" "c \<le> n"
  shows "mahler_cf_temporal_word c w (n+k*2^(c-2)) h = mahler_cf_temporal_word c w n h"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  let ?P = "(2::nat)^(c-2)"
  have split: "n+Suc k*?P = (n+k*?P)+?P" by (simp add: add_ac)
  have settled: "c \<le> n+k*?P" using assms by arith
  show ?case
    by (simp only: split mahler_cf_temporal_word_period[OF assms(1) settled] Suc.IH)
qed

lemma mahler_cf_temporal_power:
  assumes "4 \<le> c" "c \<le> n"
  shows "mahler_cf_integer_word (mahler_cf_temporal_word c w n (k*2^(c-2))) =
    ordered_matrix2_power
      (mahler_cf_integer_word (mahler_cf_temporal_word c w n (2^(c-2)))) k"
proof (induction k)
  case 0
  show ?case by (simp add: mahler_cf_temporal_word_def mahler_cf_integer_word_def)
next
  case (Suc k)
  let ?P = "(2::nat)^(c-2)"
  let ?A = "mahler_cf_integer_word (mahler_cf_temporal_word c w n ?P)"
  have split: "Suc k*?P = ?P+k*?P" by simp
  have fold: "ordered_matrix2_multiply ?A (ordered_matrix2_power ?A k) =
    ordered_matrix2_power ?A (Suc k)"
    using cf_matrix_power_add[of ?A 1 k] by simp
  show ?case
    by (simp only: split mahler_cf_temporal_word_append
      mahler_cf_temporal_word_period[OF assms] mahler_cf_integer_word_append Suc.IH fold)
qed

lemma mahler_cf_temporal_period_with_tail:
  assumes bounds: "4 \<le> c" "c \<le> n"
  defines "P \<equiv> (2::nat)^(c-2)"
  shows "cf_int_matrix_mod m (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (k*P+h))) =
    cf_int_matrix_mod m (ordered_matrix2_multiply
      (ordered_matrix2_power (cf_int_matrix_mod m (mahler_cf_integer_word
        (mahler_cf_temporal_word c w n P))) k)
      (cf_int_matrix_mod m (mahler_cf_integer_word (mahler_cf_temporal_word c w n h))))"
proof -
  let ?R = "cf_int_matrix_mod m"
  let ?A = "mahler_cf_integer_word (mahler_cf_temporal_word c w n P)"
  let ?T = "mahler_cf_integer_word (mahler_cf_temporal_word c w n h)"
  let ?M = "ordered_matrix2_multiply"
  let ?power = "ordered_matrix2_power"
  have after: "mahler_cf_temporal_word c w (n+k*P) h =
      mahler_cf_temporal_word c w n h"
    unfolding P_def by (rule mahler_cf_temporal_word_period_multiple[OF bounds])
  have prefix: "mahler_cf_integer_word (mahler_cf_temporal_word c w n (k*P)) = ?power ?A k"
    unfolding P_def by (rule mahler_cf_temporal_power[OF bounds])
  have complete: "mahler_cf_integer_word (mahler_cf_temporal_word c w n (k*P+h)) =
      ?M (?power ?A k) ?T"
    by (simp only: mahler_cf_temporal_word_append after mahler_cf_integer_word_append prefix)
  have power_mod: "?R (?power ?A k) = ?R (?power (?R ?A) k)"
    by (rule cf_int_matrix_mod_power_cong) (rule cf_int_matrix_mod_idem[symmetric])
  have "?R (mahler_cf_integer_word (mahler_cf_temporal_word c w n (k*P+h))) =
      ?R (?M (?R (?power ?A k)) (?R ?T))"
    unfolding complete by (rule cf_int_matrix_mod_product)
  also have "... = ?R (?M (?power (?R ?A) k) (?R ?T))"
    using cf_int_matrix_mod_product[of m "?power (?R ?A) k" "?R ?T"]
    by (simp only: power_mod cf_int_matrix_mod_idem)
  finally show ?thesis .
qed

definition mahler_cf_temporal_identity_span :: "int \<Rightarrow> nat \<Rightarrow> nat" where
  "mahler_cf_temporal_identity_span m c = (if m=5 then 60 else 300)*2^(c-2)"

lemma cf_continuant_mod_order:
  assumes ring: "m=5 \<or> m=25"
  shows "cf_int_matrix_mod m (ordered_matrix2_power (mahler_cf_integer_word ds)
      (if m=5 then 60 else 300)) = ordered_matrix2_identity"
proof -
  obtain a b c d where A: "mahler_cf_integer_word ds = Ordered_Matrix2 a b c d"
    by (cases "mahler_cf_integer_word ds") auto
  have sign: "(-1::int)^j=1 \<or> (-1::int)^j = -1" for j
    by (induction j) auto
  have det: "a*d-b*c=1 \<or> a*d-b*c = -1"
    using mahler_cf_integer_word_determinant[of ds] sign[of "length ds"]
    unfolding A mahler_cf_integer_determinant.simps by simp
  show ?thesis using ring cf_matrix_mod5_order[OF det] cf_matrix_mod25_order[OF det]
    by (auto simp: A)
qed

lemma mahler_cf_temporal_identity:
  assumes bounds: "4 \<le> c" "c \<le> n" and ring: "m=5 \<or> m=25"
  shows "cf_int_matrix_mod m (mahler_cf_integer_word
    (mahler_cf_temporal_word c w n (k*mahler_cf_temporal_identity_span m c))) =
      ordered_matrix2_identity"
proof -
  let ?P = "(2::nat)^(c-2)"
  let ?E = "if m=5 then 60 else 300"
  let ?W = "mahler_cf_temporal_word c w n ?P"
  let ?A = "mahler_cf_integer_word ?W"
  have id: "cf_int_matrix_mod m ordered_matrix2_identity =
      (ordered_matrix2_identity::int ordered_matrix2)"
    using ring by (auto simp: ordered_matrix2_identity_def)
  have period: "k*mahler_cf_temporal_identity_span m c = (?E*k)*?P"
    by (simp add: mahler_cf_temporal_identity_span_def mult_ac)
  have repeat: "mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (k*mahler_cf_temporal_identity_span m c)) =
      ordered_matrix2_power (ordered_matrix2_power ?A ?E) k"
    by (simp only: period mahler_cf_temporal_power[OF bounds] cf_matrix_power_mult)
  have base: "cf_int_matrix_mod m (ordered_matrix2_power ?A ?E) =
    cf_int_matrix_mod m ordered_matrix2_identity"
    by (simp only: cf_continuant_mod_order[OF ring] id)
  have power_id: "ordered_matrix2_power ordered_matrix2_identity k =
      (ordered_matrix2_identity::int ordered_matrix2)"
    by (induction k) simp_all
  show ?thesis
    by (simp only: repeat cf_int_matrix_mod_power_cong[OF base] power_id id)
qed

theorem mahler_cf_fixed_cut_modular_remainder:
  assumes bounds: "4 \<le> c" "c \<le> n" and ring: "m=5 \<or> m=25"
  shows "cf_int_matrix_mod m (mahler_cf_integer_word (mahler_cf_temporal_word c w n h)) =
    cf_int_matrix_mod m (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (h mod mahler_cf_temporal_identity_span m c)))"
proof -
  let ?L = "mahler_cf_temporal_identity_span m c"
  let ?q = "h div ?L"
  let ?r = "h mod ?L"
  let ?P = "(2::nat)^(c-2)"
  let ?E = "if m=5 then 60 else 300"
  have split: "?q*?L+?r=h" using div_mult_mod_eq[of h ?L] by simp
  have phase: "?q*?L=(?q*?E)*?P" by (simp add: mahler_cf_temporal_identity_span_def mult.assoc)
  have after: "mahler_cf_temporal_word c w (n+?q*?L) ?r = mahler_cf_temporal_word c w n ?r"
    by (simp only: phase mahler_cf_temporal_word_period_multiple[OF bounds])
  let ?front = "mahler_cf_integer_word (mahler_cf_temporal_word c w n (?q*?L))"
  let ?tail = "mahler_cf_integer_word (mahler_cf_temporal_word c w n ?r)"
  have exact: "mahler_cf_integer_word (mahler_cf_temporal_word c w n h) =
    ordered_matrix2_multiply ?front ?tail"
    using mahler_cf_temporal_word_append[of c w n "?q*?L" ?r]
    by (simp only: split after mahler_cf_integer_word_append)
  show ?thesis
    by (simp only: exact cf_int_matrix_mod_product[of m ?front ?tail]
      mahler_cf_temporal_identity[OF bounds ring]
      ordered_matrix2_identity_left cf_int_matrix_mod_idem)
qed

lemma mahler_cf_temporal_word_length:
  assumes width: "w \<le> c"
  shows "length (mahler_cf_temporal_word c w n h) = h*w"
proof (induction h)
  case 0
  show ?case by (simp add: mahler_cf_temporal_word_def)
next
  case (Suc h)
  have row: "length (mahler_cf_temporal_row c w (n+h)) = w"
    using width by (simp add: mahler_cf_temporal_row_def mahler_cf_decimal_digits_def)
  have one: "mahler_cf_temporal_word c w (n+h) 1 = mahler_cf_temporal_row c w (n+h)"
    by (simp add: mahler_cf_temporal_word_def upt_rec)
  show ?case
    using mahler_cf_temporal_word_append[of c w n h 1] Suc.IH one row
    by simp
qed

lemma mahler_cf_temporal_phase_reduction:
  assumes bounds: "4 \<le> c" "c \<le> n"
  shows "mahler_cf_temporal_word c w n h =
    mahler_cf_temporal_word c w (c+(n-c) mod 2^(c-2)) h"
proof -
  let ?P = "(2::nat)^(c-2)"
  let ?start = "c+(n-c) mod ?P"
  have settled: "c \<le> ?start" by simp
  have phase: "?start + ((n-c) div ?P)*?P = n"
    using div_mult_mod_eq[of "n-c" ?P] bounds(2) by arith
  show ?thesis
    using mahler_cf_temporal_word_period_multiple[OF bounds(1) settled, of w "(n-c) div ?P" h]
    by (simp only: phase)
qed

theorem mahler_cf_fixed_cut_modular_inverse_suffix:
  assumes bounds: "4 \<le> c" "c \<le> n" and ring: "m=5 \<or> m=25"
    and width: "w \<le> c" and residual: "r \<le> mahler_cf_temporal_identity_span m c"
  shows "cf_int_matrix_mod m (mahler_cf_integer_word (mahler_cf_temporal_word c w n r)) =
    cf_int_matrix_mod m (mahler_cf_integer_adjugate
      ((mahler_cf_temporal_identity_span m c-r)*w)
      (mahler_cf_integer_word
        (mahler_cf_temporal_word c w (n+r) (mahler_cf_temporal_identity_span m c-r))))"
proof -
  let ?L = "mahler_cf_temporal_identity_span m c"
  let ?F = "mahler_cf_integer_word (mahler_cf_temporal_word c w n r)"
  let ?W = "mahler_cf_temporal_word c w (n+r) (?L-r)"
  let ?S = "mahler_cf_integer_word ?W"
  let ?A = "mahler_cf_integer_adjugate ((?L-r)*w) ?S"
  let ?M = "ordered_matrix2_multiply"
  let ?R = "cf_int_matrix_mod m"
  let ?I = "ordered_matrix2_identity::int ordered_matrix2"
  have split: "r+(?L-r)=?L" using residual by simp
  have append: "mahler_cf_temporal_word c w n ?L =
    mahler_cf_temporal_word c w n r @ ?W"
    using mahler_cf_temporal_word_append[of c w n r "?L-r"]
    by (simp only: split)
  have identity: "?R (mahler_cf_integer_word (mahler_cf_temporal_word c w n ?L)) = ?I"
    using mahler_cf_temporal_identity[OF bounds ring, of w 1] by simp
  have joined: "?R (?M ?F ?S) = ?I"
    using identity by (simp only: append mahler_cf_integer_word_append)
  have cancel: "?M ?S ?A = ?I"
    by (subst mahler_cf_reciprocal_adjugate_commutes)
      (rule mahler_cf_integer_adjugate_inverse_left[OF mahler_cf_temporal_word_length[OF width]])
  have "?R ?F = ?R (?M (?M ?F ?S) ?A)"
    by (simp only: ordered_matrix2_multiply_associative cancel ordered_matrix2_identity_right)
  also have "... = ?R (?M (?R (?M ?F ?S)) (?R ?A))"
    by (rule cf_int_matrix_mod_product)
  also have "... = ?R ?A"
    by (simp only: joined ordered_matrix2_identity_left cf_int_matrix_mod_idem)
  finally show ?thesis .
qed

lemma mahler_cf_temporal_offset_reduction:
  assumes bounds: "4 \<le> c" "c \<le> n"
  shows "mahler_cf_temporal_word c w (n+r) h =
    mahler_cf_temporal_word c w (n + r mod 2^(c-2)) h"
proof -
  let ?P = "(2::nat)^(c-2)"
  have split: "(n+r mod ?P) + (r div ?P)*?P = n+r"
    using div_mult_mod_eq[of r ?P] by arith
  have settled: "c \<le> n+r mod ?P" using bounds(2) by simp
  show ?thesis
    using mahler_cf_temporal_word_period_multiple[OF bounds(1) settled, of w "r div ?P" h]
    by (simp only: split)
qed

text \<open>One right multiplication is the bounded loop used by the
consumer. Carries into the requested columns are supplied by the exact
physical decimal residue, including its zero padding.\<close>

lemma mahler_cf_temporal_digit_fold:
  "cf_int_matrix_mod m (ordered_matrix2_multiply (Ordered_Matrix2 a b c d)
       (mahler_cf_integer_digit x)) =
    cf_int_matrix_mod m (Ordered_Matrix2 (a*(int x+1)+b) a (c*(int x+1)+d) c)"
  by (simp add: mahler_cf_integer_digit_def)

lemma mahler_cf_temporal_residue_step:
  "(5::nat) * (5^n mod 10^cut) mod 10^cut = 5^(Suc n) mod 10^cut"
  by (simp add: mod_mult_right_eq)


theorem cf_half_row_mod5:
  assumes bounds: "4 \<le> c" "c \<le> n" "w \<le> c"
  shows "cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_row c w (n + 2^(c-3)))) =
         cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_row c w n))"
proof (cases w)
  case 0
  then show ?thesis by (simp add: mahler_cf_temporal_row_def mahler_cf_integer_word_def ordered_matrix2_identity_def)
next
  case (Suc t)
  let ?s = "c-3"
  let ?j = "n-c"
  let ?k = "c-1"
  let ?x = "(5::nat)^n"
  let ?y = "(5::nat)^(n+2^(c-3))"
  let ?X = "?x mod 10^c"
  let ?Y = "?y mod 10^c"
  have c: "c = ?s+3" and n: "n = ?s+3+?j" and k: "?k = ?s+2" using bounds by arith+
  obtain h where low0: "(5::nat)^(?s+3+?j+2^?s) mod 10^(?s+2) = 5^(?s+3+?j) mod 10^(?s+2)"
    and high0: "((5::nat)^(?s+3+?j+2^?s) div 10^(?s+2)) mod 10 =
      ((5^(?s+3+?j) div 10^(?s+2))+5) mod 10"
    and shift0: "(5::nat)^(?s+3+?j+2^?s) = 5^(?s+3+?j) + 5*10^(?s+2)*(2*h+1)"
    by (rule cf_source_half_fixed_cut)
  have low_raw: "?y mod 10^?k = ?x mod 10^?k"
    using low0 by (simp only: n[symmetric] k[symmetric])
  have high_raw: "(?y div 10^?k) mod 10 = ((?x div 10^?k)+5) mod 10"
    using high0 by (simp only: n[symmetric] k[symmetric])
  have divides: "(10::nat)^?k dvd 10^c" using bounds by (simp add: le_imp_power_dvd)
  have low: "?X mod 10^?k = ?Y mod 10^?k"
    using low_raw mod_mod_cancel[OF divides, of ?x] mod_mod_cancel[OF divides, of ?y] by simp
  have tails: "mahler_cf_decimal_digits ?k ?X = mahler_cf_decimal_digits ?k ?Y"
    by (rule cf_decimal_digits_lower_congruent[OF low])
  have dx: "(?X div 10^?k) mod 10 = (?x div 10^?k) mod 10"
    using cf_decimal_digit_cut[of ?x ?k] bounds by (simp add: mod_less_divisor)
  have dy: "(?Y div 10^?k) mod 10 = (?y div 10^?k) mod 10"
    using cf_decimal_digit_cut[of ?y ?k] bounds by (simp add: mod_less_divisor)
  have relation: "(?Y div 10^?k) mod 10 = (((?X div 10^?k) mod 10)+5) mod 10"
    using high_raw by (simp only: dx dy mod_add_left_eq mod_mod_trivial)
  have sign: "int ((?Y div 10^?k) mod 10) - int ((?X div 10^?k) mod 10) = 5 \<or>
      int ((?Y div 10^?k) mod 10) - int ((?X div 10^?k) mod 10) = -5"
    by (rule cf_half_digit_sign[OF _ relation]) simp
  have cs: "c = Suc ?k" using bounds by arith
  have splitX: "mahler_cf_decimal_digits c ?X =
      ((?X div 10^?k) mod 10) # mahler_cf_decimal_digits ?k ?X"
    using cf_decimal_digits_split[of ?k ?X] by (simp only: cs[symmetric])
  have splitY: "mahler_cf_decimal_digits c ?Y =
      ((?Y div 10^?k) mod 10) # mahler_cf_decimal_digits ?k ?Y"
    using cf_decimal_digits_split[of ?k ?Y] by (simp only: cs[symmetric])
  have words: "cf_half_eq 5 u v q z
      (mahler_cf_word (mahler_cf_temporal_row c w n))
      (mahler_cf_word (mahler_cf_temporal_row c w (n+2^(c-3))))" for u v q z
    using cf_half_common_ordered_word[OF sign, of 5 u v q z "take t (mahler_cf_decimal_digits ?k ?X)"]
    by (simp only: mahler_cf_temporal_row_def Suc splitX splitY take_Suc_Cons tails) simp
  show ?thesis using words[of 1 0 0 0] words[of 0 1 0 0]
      words[of 0 0 1 0] words[of 0 0 0 1]
    by (cases "mahler_cf_word (mahler_cf_temporal_row c w n)";
        cases "mahler_cf_word (mahler_cf_temporal_row c w (n+2^(c-3)))")
      (auto simp: cf_half_eq_def cf_observe.simps mahler_cf_natural_word_to_integer[symmetric]
        mod_eq_dvd_iff dvd_diff_commute)
qed

lemma cf_half_word_mod5:
  assumes bounds: "4 \<le> c" "c \<le> n" "w \<le> c"
  shows "cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_word c w (n + 2^(c-3)) h)) =
    cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_word c w n h))"
  using bounds
proof (induction h arbitrary: n)
  case 0
  then show ?case by (simp add: mahler_cf_temporal_word_def)
next
  case (Suc h)
  have later: "c \<le> n+1" using Suc.prems by simp
  have tail: "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w ((n+1)+2^(c-3)) h)) =
      cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w (n+1) h))"
    by (rule Suc.IH[OF Suc.prems(1) later Suc.prems(3)])
  have row: "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_row c w (n+2^(c-3)))) =
      cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_row c w n))"
    by (rule cf_half_row_mod5[OF Suc.prems])
  have one: "mahler_cf_temporal_word c w n 1 = mahler_cf_temporal_row c w n" for n
    by (simp add: mahler_cf_temporal_word_def)
  have split: "mahler_cf_temporal_word c w n (Suc h) =
      mahler_cf_temporal_row c w n @ mahler_cf_temporal_word c w (n+1) h" for n
    using mahler_cf_temporal_word_append[of c w n 1 h] by (simp only: one) simp
  have left: "mahler_cf_temporal_word c w (n+2^(c-3)) (Suc h) =
      mahler_cf_temporal_row c w (n+2^(c-3)) @
      mahler_cf_temporal_word c w ((n+2^(c-3))+1) h" by (rule split)
  have right: "mahler_cf_temporal_word c w n (Suc h) =
      mahler_cf_temporal_row c w n @ mahler_cf_temporal_word c w (n+1) h" by (rule split)
  have L: "cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (mahler_cf_integer_word (mahler_cf_temporal_row c w (n+2^(c-3))))
      (mahler_cf_integer_word (mahler_cf_temporal_word c w ((n+2^(c-3))+1) h))) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_row c w (n+2^(c-3)))))
      (cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_word c w ((n+2^(c-3))+1) h))))"
    by (rule cf_int_matrix_mod_product)
  have R: "cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (mahler_cf_integer_word (mahler_cf_temporal_row c w n))
      (mahler_cf_integer_word (mahler_cf_temporal_word c w (n+1) h))) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_row c w n)))
      (cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_word c w (n+1) h))))"
    by (rule cf_int_matrix_mod_product)
  have tail': "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w ((n+2^(c-3))+1) h)) =
      cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w (n+1) h))"
    using tail by (simp only: add_ac)
  show ?case
    by (simp only: left right mahler_cf_integer_word_append L R row tail')
qed

lemma cf_half_word_multiple_mod5:
  assumes bounds: "4 \<le> c" "c \<le> n" "w \<le> c"
  shows "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w (n+k*2^(c-3)) h)) =
    cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n h))"
  using bounds
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have admitted: "c \<le> n+k*2^(c-3)" using Suc.prems by simp
  have step: "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w ((n+k*2^(c-3))+2^(c-3)) h)) =
    cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w (n+k*2^(c-3)) h))"
    by (rule cf_half_word_mod5[OF Suc.prems(1) admitted Suc.prems(3)])
  show ?case using step Suc.IH[OF Suc.prems] by (simp add: algebra_simps)
qed

lemma cf_mod5_multiply_cong:
  assumes "cf_int_matrix_mod 5 A = cf_int_matrix_mod 5 C"
    "cf_int_matrix_mod 5 B = cf_int_matrix_mod 5 D"
  shows "cf_int_matrix_mod 5 (ordered_matrix2_multiply A B) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply C D)"
proof -
  have left: "cf_int_matrix_mod 5 (ordered_matrix2_multiply A B) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply (cf_int_matrix_mod 5 A) (cf_int_matrix_mod 5 B))"
    by (rule cf_int_matrix_mod_product)
  have right: "cf_int_matrix_mod 5 (ordered_matrix2_multiply C D) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply (cf_int_matrix_mod 5 C) (cf_int_matrix_mod 5 D))"
    by (rule cf_int_matrix_mod_product)
  show ?thesis by (simp only: left right assms)
qed

lemma cf_half_power_mod5:
  assumes bounds: "4 \<le> c" "c \<le> n" "w \<le> c"
  defines "P \<equiv> (2::nat)^(c-3)"
  shows "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (k*P))) =
    cf_int_matrix_mod 5 (ordered_matrix2_power
      (mahler_cf_integer_word (mahler_cf_temporal_word c w n P)) k)"
proof (induction k)
  case 0
  then show ?case by (simp add: mahler_cf_temporal_word_def mahler_cf_integer_word_def)
next
  case (Suc k)
  let ?A = "mahler_cf_integer_word (mahler_cf_temporal_word c w n P)"
  let ?L = "mahler_cf_integer_word (mahler_cf_temporal_word c w n (k*P))"
  let ?T = "mahler_cf_integer_word (mahler_cf_temporal_word c w (n+k*P) P)"
  have split: "Suc k*P = k*P+P" by simp
  have tail: "cf_int_matrix_mod 5 ?T = cf_int_matrix_mod 5 ?A"
    unfolding P_def by (rule cf_half_word_multiple_mod5[OF bounds])
  have products: "cf_int_matrix_mod 5 (ordered_matrix2_multiply ?L ?T) =
      cf_int_matrix_mod 5 (ordered_matrix2_multiply (ordered_matrix2_power ?A k) ?A)"
    by (rule cf_mod5_multiply_cong[OF Suc.IH tail])
  show ?case
    by (simp only: split mahler_cf_temporal_word_append mahler_cf_integer_word_append
      ordered_matrix2_power.simps products)
qed

theorem cf_half_period_with_tail_mod5:
  assumes bounds: "4 \<le> c" "c \<le> n" "w \<le> c"
  defines "P \<equiv> (2::nat)^(c-3)"
  shows "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (k*P+h))) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (ordered_matrix2_power (mahler_cf_integer_word (mahler_cf_temporal_word c w n P)) k)
      (mahler_cf_integer_word (mahler_cf_temporal_word c w n h)))"
proof -
  have prefix: "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (k*P))) =
    cf_int_matrix_mod 5 (ordered_matrix2_power
      (mahler_cf_integer_word (mahler_cf_temporal_word c w n P)) k)"
    unfolding P_def by (rule cf_half_power_mod5[OF bounds])
  have tail: "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w (n+k*P) h)) =
    cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_word c w n h))"
    unfolding P_def by (rule cf_half_word_multiple_mod5[OF bounds])
  have joined: "cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (mahler_cf_integer_word (mahler_cf_temporal_word c w n (k*P)))
      (mahler_cf_integer_word (mahler_cf_temporal_word c w (n+k*P) h))) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (ordered_matrix2_power (mahler_cf_integer_word (mahler_cf_temporal_word c w n P)) k)
      (mahler_cf_integer_word (mahler_cf_temporal_word c w n h)))"
    by (rule cf_mod5_multiply_cong[OF prefix tail])
  show ?thesis by (simp only: mahler_cf_temporal_word_append mahler_cf_integer_word_append joined)
qed

theorem cf_half_period_runtime_mod5:
  assumes bounds: "4 \<le> c" "c \<le> n" "w \<le> c"
  defines "P \<equiv> (2::nat)^(c-3)"
  shows "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (k*P+h))) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (ordered_matrix2_power (cf_int_matrix_mod 5
        (mahler_cf_integer_word (mahler_cf_temporal_word c w n P))) k)
      (cf_int_matrix_mod 5 (mahler_cf_integer_word (mahler_cf_temporal_word c w n h))))"
proof -
  let ?A = "mahler_cf_integer_word (mahler_cf_temporal_word c w n P)"
  let ?T = "mahler_cf_integer_word (mahler_cf_temporal_word c w n h)"
  have power: "cf_int_matrix_mod 5 (ordered_matrix2_power ?A k) =
      cf_int_matrix_mod 5 (ordered_matrix2_power (cf_int_matrix_mod 5 ?A) k)"
    by (rule cf_int_matrix_mod_power_cong) (rule cf_int_matrix_mod_idem[symmetric])
  have tail: "cf_int_matrix_mod 5 ?T = cf_int_matrix_mod 5 (cf_int_matrix_mod 5 ?T)"
    by (rule cf_int_matrix_mod_idem[symmetric])
  have joined: "cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (ordered_matrix2_power ?A k) ?T) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply
      (ordered_matrix2_power (cf_int_matrix_mod 5 ?A) k) (cf_int_matrix_mod 5 ?T))"
    by (rule cf_mod5_multiply_cong[OF power tail])
  have first: "cf_int_matrix_mod 5 (mahler_cf_integer_word
      (mahler_cf_temporal_word c w n (k*P+h))) =
    cf_int_matrix_mod 5 (ordered_matrix2_multiply (ordered_matrix2_power ?A k) ?T)"
    unfolding P_def by (rule cf_half_period_with_tail_mod5[OF bounds])
  show ?thesis by (simp only: first joined)
qed

ML \<open>
  val cf_temporal_checked = @{thms
    cf_half_row_mod5 cf_half_word_mod5 cf_half_word_multiple_mod5
    cf_half_power_mod5 cf_half_period_with_tail_mod5 cf_half_period_runtime_mod5
    mahler_cf_temporal_period_with_tail
    mahler_cf_temporal_identity mahler_cf_fixed_cut_modular_remainder
    mahler_cf_fixed_cut_modular_inverse_suffix mahler_cf_temporal_offset_reduction
    mahler_cf_temporal_phase_reduction mahler_cf_temporal_digit_fold
    mahler_cf_temporal_residue_step};
  val _ = if null (Thm_Deps.all_oracles cf_temporal_checked) then ()
    else error "unexpected oracle in fixed-cut modular CF";
  val _ = if Thm_Deps.has_skip_proof cf_temporal_checked
    then error "skipped fixed-cut modular CF proof" else ();
\<close>

end
