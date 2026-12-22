theory Double_Reverse_Seed196_Aperture_Check
  imports Double_Reverse_Seed196_Aperture.Double_Reverse_Seed196_Aperture
begin

text \<open>Four-tick aperture equations. The unknown right inlet is retained as
both alternatives. The two interior driver digits determine the admissibility
and final left digit, while their physical binding remains a separate proof.\<close>

definition aperture_carry :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "aperture_carry d inlet = double_reverse_first_pass_cell inlet d"

definition aperture_row :: "nat list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat list" where
  "aperture_row ds inlet right = map (\<lambda>i. aperture_carry (ds ! i)
    (if right then (if Suc i < length ds then ds ! Suc i else inlet)
     else (if i = 0 then inlet else ds ! (i-1)))) [0..<length ds]"

definition aperture_four :: "nat list \<Rightarrow> nat \<times> nat \<times> nat \<times> nat \<Rightarrow> nat \<Rightarrow> nat list \<times> nat list" where
  "aperture_four ds port exterior =
    (let (a,b,c,d) = port;
         h = aperture_row ds (5*a) False;
         y = aperture_row h (5*exterior) True;
         v = aperture_row y (5*c) False;
         z = aperture_row v 0 True
     in ((2*d + threshold5_digit (hd v)) # take (length ds - 1) z, [hd ds, hd h, hd y, hd v]))"

definition aperture_port_admitted :: "nat list \<Rightarrow> nat \<times> nat \<times> nat \<times> nat \<Rightarrow> bool" where
  "aperture_port_admitted ds port \<longleftrightarrow>
    ds \<noteq> [] \<and> (let (a,b,c,d) = port in threshold5_digit (aperture_carry (hd ds) (5*a)) = b)"

lemma aperture_four_length:
  assumes "ds \<noteq> []"
  shows "length (fst (aperture_four ds port exterior)) = length ds"
  using assms by (cases port; simp add: aperture_four_def aperture_row_def Let_def split: prod.splits)

text \<open>The first physical pass uses the immediately preceding source digit
as its incoming carry. This interior-window lemma is independent of any
finite closure certificate and preserves the unknown digit outside the
window as an explicit input.\<close>

lemma aperture_left_pass_physical:
  assumes dec: "reflected_decimal xs" and positive: "0 < base"
    and fit: "base + width \<le> length xs"
  shows "take width (drop base (fst (decimal_block_run 2 xs 0))) =
    aperture_row (take width (drop base xs)) (xs ! (base-1)) False"
proof (rule nth_equalityI)
  show "length (take width (drop base (fst (decimal_block_run 2 xs 0)))) =
    length (aperture_row (take width (drop base xs)) (xs ! (base-1)) False)"
    using fit by (simp add: aperture_row_def reflected_digit_pass_length)
next
  fix i assume i: "i < length (take width (drop base (fst (decimal_block_run 2 xs 0))))"
  have iw: "i < width" using i fit by (simp add: reflected_digit_pass_length)
  have ib: "base+i < length xs" using iw fit by arith
  have nonzero: "base+i \<noteq> 0" using positive by arith
  note digit = decimal_block_run_nth[OF dec ib, of False]
  show "take width (drop base (fst (decimal_block_run 2 xs 0))) ! i =
    aperture_row (take width (drop base xs)) (xs ! (base-1)) False ! i"
    using digit iw fit positive nonzero ib
    by (cases i; simp add: aperture_row_def aperture_carry_def
      double_reverse_first_pass_cell_def threshold5_digit_def t_carry_def
      decimal_double_bit_def nth_take nth_drop reflected_digit_pass_length; auto)
qed

lemma aperture_four_literal_control:
  "aperture_four [5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5,8] (0,0,0,0) 0 =
    ([0,4,5,3,8,9,6,6,9,9,3,5,6,4,9,8,6,7], [5,0,1,2])"
  "aperture_four [5,7,4,6,0,7,2,9,3,7,5,3,0,9,4,4,5,8] (0,0,0,0) 1 =
    ([0,4,5,3,8,9,6,6,9,9,3,5,6,4,9,8,6,6], [5,0,1,2])"
  by code_simp+

lemma aperture_free_inlet_complete:
  assumes "exterior < 2" "P (aperture_four ds port 0)" "P (aperture_four ds port 1)"
  shows "P (aperture_four ds port exterior)"
  using assms by (cases exterior) auto

text \<open>The finite graph contract records both unknown exterior choices at
all 192 driver phases. It only applies to states whose port-admission test
passes. Physical entry and the physical transition are separate obligations.\<close>

definition aperture_graph_closed ::
  "(nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat) \<Rightarrow> (nat \<times> nat list) set \<Rightarrow> bool" where
  "aperture_graph_closed ports graph \<longleftrightarrow>
    (\<forall>(phase,ds) \<in> graph. phase < 192 \<and> aperture_port_admitted ds (ports phase) \<and>
      (\<forall>exterior<2. ((phase+1) mod 192, fst (aperture_four ds (ports phase) exterior)) \<in> graph))"

lemma aperture_graph_step:
  assumes "aperture_graph_closed ports graph" "(phase,ds) \<in> graph" "exterior < 2"
  shows "aperture_port_admitted ds (ports phase)"
    and "((phase+1) mod 192, fst (aperture_four ds (ports phase) exterior)) \<in> graph"
  using assms unfolding aperture_graph_closed_def by auto

fun aperture_graph_run ::
  "(nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat) \<Rightarrow> nat list \<Rightarrow> nat \<times> nat list \<Rightarrow> nat \<times> nat list" where
  "aperture_graph_run ports [] state = state"
| "aperture_graph_run ports (x#xs) (phase,ds) =
    aperture_graph_run ports xs ((phase+1) mod 192, fst (aperture_four ds (ports phase) x))"

lemma aperture_graph_run_closed:
  assumes closed: "aperture_graph_closed ports graph" and start: "state \<in> graph"
    and exterior: "list_all (\<lambda>x. x<2) inputs"
  shows "aperture_graph_run ports inputs state \<in> graph"
  using start exterior
proof (induction inputs arbitrary: state)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain phase ds where state: "state = (phase,ds)" by (cases state) auto
  have successor: "((phase+1) mod 192, fst (aperture_four ds (ports phase) x)) \<in> graph"
    by (rule aperture_graph_step(2)[OF closed]) (use Cons.prems state in auto)
  show ?case using Cons.IH[OF successor] Cons.prems state by simp
qed

text \<open>Only the two leading cells affect the four emitted digits.
The successor still uses the complete aperture and both exterior choices.\<close>

definition aperture_head_word :: "nat list \<Rightarrow> nat \<times> nat \<times> nat \<times> nat \<Rightarrow> nat list" where
  "aperture_head_word ds port =
    (let (a,b,c,d) = port; x = ds!0; h = aperture_carry x (5*a);
      y = aperture_carry h (aperture_carry (ds!1) x)
     in [x,h,y,aperture_carry y (5*c)])"

lemma aperture_head_word_correct:
  assumes size: "1 < length ds"
  shows "snd (aperture_four ds port exterior) = aperture_head_word ds port"
proof -
  obtain a b c d where p: "port = (a,b,c,d)" by (cases port) auto
  let ?h = "aperture_row ds (5*a) False"
  let ?y = "aperture_row ?h (5*exterior) True"
  let ?v = "aperture_row ?y (5*c) False"
  have len: "length (aperture_row xs t r) = length xs" for xs t r
    by (simp add: aperture_row_def)
  have hd0: "hd xs = xs!0" if "1 < length xs" for xs :: "nat list"
    by (rule hd_conv_nth) (use that in auto)
  have row: "aperture_row xs t r ! i = aperture_carry (xs!i)
      (if r then (if Suc i < length xs then xs!Suc i else t)
       else (if i=0 then t else xs!(i-1)))" if "i < length xs" for xs t r i
    unfolding aperture_row_def by (subst nth_map) (use that in simp, subst nth_upt, use that in simp_all)
  have v: "1 < length ?v" and y: "1 < length ?y" and h: "1 < length ?h"
    by (simp_all only: len size)
  have z0: "0 < length ds" using size by arith
  have z1: "0 < length ?h" using h by arith
  have z2: "0 < length ?y" using y by arith
  have first: "Suc 0 < length ?h" using h by simp
  have h0: "?h!0 = aperture_carry (ds!0) (5*a)" using row[OF z0, of "5*a" False] by simp
  have h1: "?h!Suc 0 = aperture_carry (ds!1) (ds!0)" using row[OF size, of "5*a" False] by simp
  have y0: "?y!0 = aperture_carry (?h!0) (?h!Suc 0)" using row[OF z1, of "5*exterior" True] first by simp
  have v0: "?v!0 = aperture_carry (?y!0) (5*c)" using row[OF z2, of "5*c" False] by simp
  show ?thesis
    unfolding p aperture_four_def aperture_head_word_def
    by (simp only: case_prod_conv Let_def snd_conv hd0[OF v] hd0[OF y] hd0[OF h] hd0[OF size] v0 y0 h0 h1)
qed

lemma aperture_head_word_take_two:
  assumes size: "1 < length ds"
  shows "aperture_head_word ds port = aperture_head_word (take 2 ds) port"
proof -
  have first: "take 2 ds ! 0 = ds ! 0" using size by (simp add: nth_take)
  have second: "take 2 ds ! 1 = ds ! 1" using size by (simp add: nth_take)
  show ?thesis by (cases port; simp add: aperture_head_word_def first second split: prod.splits)
qed

lemma aperture_emission_head_factor:
  assumes size: "1 < length ds" and heads: "take 2 ds = take 2 es"
    and other: "1 < length es"
  shows "snd (aperture_four ds port exterior) = snd (aperture_four es port other_exterior)"
  using aperture_head_word_correct[OF size, of port exterior]
    aperture_head_word_correct[OF other, of port other_exterior]
    aperture_head_word_take_two[OF size, of port]
    aperture_head_word_take_two[OF other, of port] heads by simp

ML \<open>
 val checked = @{thms aperture_four_length aperture_left_pass_physical aperture_four_literal_control aperture_free_inlet_complete aperture_graph_run_closed aperture_head_word_correct aperture_head_word_take_two aperture_emission_head_factor};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted aperture check";
\<close>
end
